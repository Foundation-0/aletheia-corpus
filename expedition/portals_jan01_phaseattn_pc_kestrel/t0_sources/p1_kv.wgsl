// PhaseAttn Bare-Metal WebGPU / Vulkan Compute Kernels (WGSL)
// Implements:
//   1. pack_vq4d_key     : Split-Half Pre-RoPE Gauge Unwind -> Carrier Removal -> Water-Filling ->
//                          In-Shared-Memory FWHT-128 -> VQ4D-256 (2.0 bpe, 32 bytes/token) Pack
//   2. score_vq4d_decode : Direct Packed VQ4D-256 VRAM Read (32 B/tok) -> Shared-Memory LUT Unpack ->
//                          Inverse FWHT-128 -> Carrier Restore -> RoPE Rewind -> Q.K Attention Logit
//   3. score_e8_decode   : Direct Packed E8-256 Gosset Lattice Read (16 B/tok) -> E8 LUT Unpack ->
//                          Inverse FWHT-128 -> Carrier Restore -> RoPE Rewind -> Q.K Attention Logit
//   4. score_fp16_base   : Reference Full FP16 KV Cache Read (256 B/tok) -> Q.K Attention Logit

struct Params {
    num_tokens: u32,
    num_heads: u32,
    head_dim: u32,
    pad0: u32,
}

@group(0) @binding(0) var<uniform> params: Params;
@group(0) @binding(1) var<storage, read> inv_freq: array<f32>;        // [64]
@group(0) @binding(2) var<storage, read> rh_signs: array<f32>;        // [128] (+1 or -1)
@group(0) @binding(3) var<storage, read> mu_k: array<f32>;            // [num_heads * 128]
@group(0) @binding(4) var<storage, read> w_k: array<f32>;             // [num_heads * 128]
@group(0) @binding(5) var<storage, read> cb_vq4d: array<vec4<f32>>;   // [256] (4 KB)
@group(0) @binding(6) var<storage, read> cb_e8: array<vec4<f32>>;     // [512] (256 x 2 vec4 = 8 KB)
@group(0) @binding(7) var<storage, read> q_vec: array<f32>;           // [num_heads * 128]

// Raw FP16-packed (as 64 u32 half2s per token) & Packed Lattice Buffers
@group(1) @binding(0) var<storage, read> k_fp16_packed: array<u32>;       // [H * T * 64] (256 B/tok)
@group(1) @binding(1) var<storage, read_write> k_vq4d_packed: array<u32>; // [H * T * 8]  ( 32 B/tok)
@group(1) @binding(2) var<storage, read_write> k_vq4d_rms: array<f32>;    // [H * T]      (  4 B/tok)
@group(1) @binding(3) var<storage, read> k_e8_packed: array<u32>;         // [H * T * 4]  ( 16 B/tok)
@group(1) @binding(4) var<storage, read> k_e8_rms: array<f32>;            // [H * T]      (  4 B/tok)
@group(1) @binding(5) var<storage, read_write> scores_out: array<f32>;    // [H * T]

var<workgroup> sh_vec: array<f32, 128>;
var<workgroup> sh_tmp: array<f32, 128>;
var<workgroup> sh_red: array<f32, 128>;
var<workgroup> sh_bytes: array<u32, 32>;

fn fwht_128(tid: u32) {
    // Double-buffered 7-stage normalized Sylvester FWHT-128 (7 barriers total instead of 14!).
    // Stage 0: stride 1 (sh_vec -> sh_tmp)
    var p = tid ^ 1u;
    sh_tmp[tid] = select(sh_vec[p] - sh_vec[tid], sh_vec[tid] + sh_vec[p], (tid & 1u) == 0u);
    workgroupBarrier();
    // Stage 1: stride 2 (sh_tmp -> sh_vec)
    p = tid ^ 2u;
    sh_vec[tid] = select(sh_tmp[p] - sh_tmp[tid], sh_tmp[tid] + sh_tmp[p], (tid & 2u) == 0u);
    workgroupBarrier();
    // Stage 2: stride 4 (sh_vec -> sh_tmp)
    p = tid ^ 4u;
    sh_tmp[tid] = select(sh_vec[p] - sh_vec[tid], sh_vec[tid] + sh_vec[p], (tid & 4u) == 0u);
    workgroupBarrier();
    // Stage 3: stride 8 (sh_tmp -> sh_vec)
    p = tid ^ 8u;
    sh_vec[tid] = select(sh_tmp[p] - sh_tmp[tid], sh_tmp[tid] + sh_tmp[p], (tid & 8u) == 0u);
    workgroupBarrier();
    // Stage 4: stride 16 (sh_vec -> sh_tmp)
    p = tid ^ 16u;
    sh_tmp[tid] = select(sh_vec[p] - sh_vec[tid], sh_vec[tid] + sh_vec[p], (tid & 16u) == 0u);
    workgroupBarrier();
    // Stage 5: stride 32 (sh_tmp -> sh_vec)
    p = tid ^ 32u;
    sh_vec[tid] = select(sh_tmp[p] - sh_tmp[tid], sh_tmp[tid] + sh_tmp[p], (tid & 32u) == 0u);
    workgroupBarrier();
    // Stage 6: stride 64 (sh_vec -> sh_vec via register read before barrier)
    p = tid ^ 64u;
    let out_v = select(sh_vec[p] - sh_vec[tid], sh_vec[tid] + sh_vec[p], (tid & 64u) == 0u) * 0.0883883476;
    workgroupBarrier();
    sh_vec[tid] = out_v;
    workgroupBarrier();
}

@compute @workgroup_size(128, 1, 1)
fn pack_vq4d_key(
    @builtin(workgroup_id) wg: vec3<u32>,
    @builtin(local_invocation_id) lid: vec3<u32>,
) {
    let tid = lid.x;
    let tok = wg.x;
    let head = wg.y;
    if (tok >= params.num_tokens || head >= params.num_heads) {
        return;
    }
    let ht = head * params.num_tokens + tok;

    // 1. Load FP16-packed key (2 halves per u32 -> 64 u32s per token)
    let pair_word = k_fp16_packed[ht * 64u + (tid >> 1u)];
    let half_pair = unpack2x16float(pair_word);
    let k_val = select(half_pair.x, half_pair.y, (tid & 1u) == 1u);
    sh_vec[tid] = k_val;
    workgroupBarrier();

    // 2. Exact Split-Half Co-Rotating Pre-RoPE Gauge Unwind: z_pre = exp(-i * theta * t) * z_post
    let m = tid & 63u;
    let re = sh_vec[m];
    let im = sh_vec[m + 64u];
    let ang = f32(tok) * inv_freq[m];
    let c = cos(ang);
    let s = sin(ang);
    let k_pre = select(re * c + im * s, im * c - re * s, tid >= 64u);
    workgroupBarrier();

    // 3. Carrier Removal + Water-Filling Weight + Randomized Hadamard Sign Flip
    let h_off = head * 128u + tid;
    let dk_w = (k_pre - mu_k[h_off]) * w_k[h_off];
    sh_vec[tid] = dk_w * rh_signs[tid];
    workgroupBarrier();

    // 4. Exact In-Shared-Memory FWHT-128
    fwht_128(tid);

    // 5. Workgroup RMS Reduction
    let v = sh_vec[tid];
    sh_red[tid] = v * v;
    workgroupBarrier();
    for (var s_red: u32 = 64u; s_red > 0u; s_red = s_red >> 1u) {
        if (tid < s_red) {
            sh_red[tid] = sh_red[tid] + sh_red[tid + s_red];
        }
        workgroupBarrier();
    }
    let rms = max(sqrt(sh_red[0] / 128.0), 1e-6);
    if (tid == 0u) {
        k_vq4d_rms[ht] = rms;
    }
    sh_vec[tid] = v / rms;
    workgroupBarrier();

    // 6. Nearest-Centroid Search across 32 x 4D blocks (threads 0..31 handle 1 block each)
    if (tid < 32u) {
        let base = tid * 4u;
        let x4 = vec4<f32>(sh_vec[base], sh_vec[base + 1u], sh_vec[base + 2u], sh_vec[base + 3u]);
        var best_idx: u32 = 0u;
        var best_score: f32 = -1e30;
        for (var ci: u32 = 0u; ci < 256u; ci = ci + 1u) {
            let c4 = cb_vq4d[ci];
            let sc = 2.0 * dot(x4, c4) - dot(c4, c4);
            if (sc > best_score) {
                best_score = sc;
                best_idx = ci;
            }
        }
        sh_bytes[tid] = best_idx;
    }
    workgroupBarrier();

    // 7. Pack 32 byte indices into 8 compact u32 words (32 bytes/token = EXACT 2.00 bpe!)
    if (tid < 8u) {
        let b = tid * 4u;
        let w = (sh_bytes[b] & 0xFFu)
            | ((sh_bytes[b + 1u] & 0xFFu) << 8u)
            | ((sh_bytes[b + 2u] & 0xFFu) << 16u)
            | ((sh_bytes[b + 3u] & 0xFFu) << 24u);
        k_vq4d_packed[ht * 8u + tid] = w;
    }
}

@compute @workgroup_size(128, 1, 1)
fn score_fp16_base(
    @builtin(workgroup_id) wg: vec3<u32>,
    @builtin(local_invocation_id) lid: vec3<u32>,
) {
    let tid = lid.x;
    let tok = wg.x;
    let head = wg.y;
    if (tok >= params.num_tokens || head >= params.num_heads) {
        return;
    }
    let ht = head * params.num_tokens + tok;
    let pair_word = k_fp16_packed[ht * 64u + (tid >> 1u)];
    let hp = unpack2x16float(pair_word);
    let k_val = select(hp.x, hp.y, (tid & 1u) == 1u);
    let q_val = q_vec[head * 128u + tid];

    sh_red[tid] = q_val * k_val;
    workgroupBarrier();
    for (var s_red: u32 = 64u; s_red > 0u; s_red = s_red >> 1u) {
        if (tid < s_red) {
            sh_red[tid] = sh_red[tid] + sh_red[tid + s_red];
        }
        workgroupBarrier();
    }
    if (tid == 0u) {
        scores_out[ht] = sh_red[0] * 0.0883883476;
    }
}

@compute @workgroup_size(128, 1, 1)
fn score_vq4d_decode(
    @builtin(workgroup_id) wg: vec3<u32>,
    @builtin(local_invocation_id) lid: vec3<u32>,
) {
    // Reads ONLY 32 bytes packed VQ4D-256 + 4 bytes RMS = 36 bytes/token (7.1x VRAM bandwidth cut vs FP16!)
    let tid = lid.x;
    let tok = wg.x;
    let head = wg.y;
    if (tok >= params.num_tokens || head >= params.num_heads) {
        return;
    }
    let ht = head * params.num_tokens + tok;
    let rms = k_vq4d_rms[ht];

    // 1. Coalesced 8-word read & VQ4D-256 LUT unpack
    let blk = tid >> 2u;       // 0..31
    let lane = tid & 3u;       // 0..3
    let word = k_vq4d_packed[ht * 8u + (blk >> 2u)];
    let shift = (blk & 3u) * 8u;
    let c_idx = (word >> shift) & 0xFFu;
    let c4 = cb_vq4d[c_idx];
    let val = select(select(c4.x, c4.y, lane == 1u), select(c4.z, c4.w, lane == 3u), lane >= 2u);
    sh_vec[tid] = val * rms;
    workgroupBarrier();

    // 2. Inverse FWHT-128 (H = H^T) + undo sign flip + undo water-filling + add exact Carrier mu_k
    fwht_128(tid);
    let h_off = head * 128u + tid;
    let k_pre = mu_k[h_off] + (sh_vec[tid] * rh_signs[tid]) / max(w_k[h_off], 1e-4);
    sh_vec[tid] = k_pre;
    workgroupBarrier();

    // 3. Rewind exact Split-Half RoPE + Query Dot Product
    let m = tid & 63u;
    let re = sh_vec[m];
    let im = sh_vec[m + 64u];
    let ang = f32(tok) * inv_freq[m];
    let c = cos(ang);
    let s = sin(ang);
    let k_post = select(re * c - im * s, im * c + re * s, tid >= 64u);

    sh_red[tid] = q_vec[h_off] * k_post;
    workgroupBarrier();
    for (var s_red: u32 = 64u; s_red > 0u; s_red = s_red >> 1u) {
        if (tid < s_red) {
            sh_red[tid] = sh_red[tid] + sh_red[tid + s_red];
        }
        workgroupBarrier();
    }
    if (tid == 0u) {
        scores_out[ht] = sh_red[0] * 0.0883883476;
    }
}

@compute @workgroup_size(128, 1, 1)
fn score_e8_decode(
    @builtin(workgroup_id) wg: vec3<u32>,
    @builtin(local_invocation_id) lid: vec3<u32>,
) {
    // Reads ONLY 16 bytes packed E8-256 Gosset Lattice + 4 bytes RMS = 20 bytes/token (12.8x VRAM cut vs FP16!)
    let tid = lid.x;
    let tok = wg.x;
    let head = wg.y;
    if (tok >= params.num_tokens || head >= params.num_heads) {
        return;
    }
    let ht = head * params.num_tokens + tok;
    let rms = k_e8_rms[ht];

    let blk = tid >> 3u;       // 0..15 (16 x 8D blocks)
    let lane = tid & 7u;       // 0..7
    let word = k_e8_packed[ht * 4u + (blk >> 2u)];
    let shift = (blk & 3u) * 8u;
    let c_idx = (word >> shift) & 0xFFu;
    let half_idx = lane >> 2u; // 0 or 1
    let sub = lane & 3u;       // 0..3
    let c4 = cb_e8[c_idx * 2u + half_idx];
    let val = select(select(c4.x, c4.y, sub == 1u), select(c4.z, c4.w, sub == 3u), sub >= 2u);
    sh_vec[tid] = val * rms;
    workgroupBarrier();

    fwht_128(tid);
    let h_off = head * 128u + tid;
    let k_pre = mu_k[h_off] + (sh_vec[tid] * rh_signs[tid]) / max(w_k[h_off], 1e-4);
    sh_vec[tid] = k_pre;
    workgroupBarrier();

    let m = tid & 63u;
    let re = sh_vec[m];
    let im = sh_vec[m + 64u];
    let ang = f32(tok) * inv_freq[m];
    let c = cos(ang);
    let s = sin(ang);
    let k_post = select(re * c - im * s, im * c + re * s, tid >= 64u);

    sh_red[tid] = q_vec[h_off] * k_post;
    workgroupBarrier();
    for (var s_red: u32 = 64u; s_red > 0u; s_red = s_red >> 1u) {
        if (tid < s_red) {
            sh_red[tid] = sh_red[tid] + sh_red[tid + s_red];
        }
        workgroupBarrier();
    }
    if (tid == 0u) {
        scores_out[ht] = sh_red[0] * 0.0883883476;
    }
}
