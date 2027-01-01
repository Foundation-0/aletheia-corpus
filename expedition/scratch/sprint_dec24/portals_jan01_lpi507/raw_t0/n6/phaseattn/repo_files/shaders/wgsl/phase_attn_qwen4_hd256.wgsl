// PhaseAttn Qwen4-35B-A3B Hybrid Partial-RoPE Compute Kernel (WGSL)
// Exact Qwen4-35B-A3B full-attention geometry: head_dim = 256, rotary_dim = 64 (32 RoPE pairs + 192 NoPE dims)
//   - pack_qwen4_vq4d     : Partial-RoPE unwind [0..64] + NoPE preserve [64..256] -> Carrier removal ->
//                           Double-buffered 8-stage FWHT-256 in shared memory -> VQ4D-256 (64 B/tok, 2.0 bpe)
//   - score_qwen4_fp16    : Reference FP16 read (512 B/tok) -> Q.K logit
//   - score_qwen4_vq4d    : Direct packed VQ4D-256 read (68 B/tok = 7.53x VRAM cut!) -> LUT -> FWHT-256 -> Q.K
//   - score_qwen4_e8      : Direct packed E8-256 read (36 B/tok = 14.22x VRAM cut!) -> E8 LUT -> FWHT-256 -> Q.K

struct Params {
    num_tokens: u32,
    num_heads: u32,
    head_dim: u32,
    rotary_dim: u32,
}

@group(0) @binding(0) var<uniform> params: Params;
@group(0) @binding(1) var<storage, read> inv_freq: array<f32>;        // [32] (rotary_dim / 2)
@group(0) @binding(2) var<storage, read> rh_signs: array<f32>;        // [256]
@group(0) @binding(3) var<storage, read> mu_k: array<f32>;            // [H * 256]
@group(0) @binding(4) var<storage, read> w_k: array<f32>;             // [H * 256]
@group(0) @binding(5) var<storage, read> cb_vq4d: array<vec4<f32>>;   // [256]
@group(0) @binding(6) var<storage, read> cb_e8: array<vec4<f32>>;     // [512]
@group(0) @binding(7) var<storage, read> q_vec: array<f32>;           // [H * 256]

@group(1) @binding(0) var<storage, read> k_fp16_packed: array<u32>;       // [H * T * 128] (512 B/tok)
@group(1) @binding(1) var<storage, read_write> k_vq4d_packed: array<u32>; // [H * T * 16]  ( 64 B/tok)
@group(1) @binding(2) var<storage, read_write> k_vq4d_rms: array<f32>;    // [H * T]       (  4 B/tok)
@group(1) @binding(3) var<storage, read> k_e8_packed: array<u32>;         // [H * T * 8]   ( 32 B/tok)
@group(1) @binding(4) var<storage, read> k_e8_rms: array<f32>;            // [H * T]       (  4 B/tok)
@group(1) @binding(5) var<storage, read_write> scores_out: array<f32>;    // [H * T]

var<workgroup> sh_a: array<f32, 256>;
var<workgroup> sh_b: array<f32, 256>;
var<workgroup> sh_red: array<f32, 256>;
var<workgroup> sh_bytes: array<u32, 64>;

fn fwht_256(tid: u32) {
    // Double-buffered 8-stage normalized Sylvester FWHT-256 (8 barriers total, 1/sqrt(256) = 0.0625)
    var p = tid ^ 1u;
    sh_b[tid] = select(sh_a[p] - sh_a[tid], sh_a[tid] + sh_a[p], (tid & 1u) == 0u);
    workgroupBarrier();
    p = tid ^ 2u;
    sh_a[tid] = select(sh_b[p] - sh_b[tid], sh_b[tid] + sh_b[p], (tid & 2u) == 0u);
    workgroupBarrier();
    p = tid ^ 4u;
    sh_b[tid] = select(sh_a[p] - sh_a[tid], sh_a[tid] + sh_a[p], (tid & 4u) == 0u);
    workgroupBarrier();
    p = tid ^ 8u;
    sh_a[tid] = select(sh_b[p] - sh_b[tid], sh_b[tid] + sh_b[p], (tid & 8u) == 0u);
    workgroupBarrier();
    p = tid ^ 16u;
    sh_b[tid] = select(sh_a[p] - sh_a[tid], sh_a[tid] + sh_a[p], (tid & 16u) == 0u);
    workgroupBarrier();
    p = tid ^ 32u;
    sh_a[tid] = select(sh_b[p] - sh_b[tid], sh_b[tid] + sh_b[p], (tid & 32u) == 0u);
    workgroupBarrier();
    p = tid ^ 64u;
    sh_b[tid] = select(sh_a[p] - sh_a[tid], sh_a[tid] + sh_a[p], (tid & 64u) == 0u);
    workgroupBarrier();
    p = tid ^ 128u;
    sh_a[tid] = select(sh_b[p] - sh_b[tid], sh_b[tid] + sh_b[p], (tid & 128u) == 0u) * 0.0625;
    workgroupBarrier();
}

@compute @workgroup_size(256, 1, 1)
fn pack_qwen4_vq4d(
    @builtin(workgroup_id) wg: vec3<u32>,
    @builtin(local_invocation_id) lid: vec3<u32>,
) {
    let tid = lid.x;
    let tok = wg.x + wg.z * 65535u;
    let head = wg.y;
    if (tok >= params.num_tokens || head >= params.num_heads) {
        return;
    }
    let ht = head * params.num_tokens + tok;

    let pair_word = k_fp16_packed[ht * 128u + (tid >> 1u)];
    let hp = unpack2x16float(pair_word);
    sh_a[tid] = select(hp.x, hp.y, (tid & 1u) == 1u);
    workgroupBarrier();

    // Partial-RoPE unwind strictly on [0..64) (split-half pairs (m, m+32)); preserve NoPE [64..256)!
    var k_pre = sh_a[tid];
    if (tid < 64u) {
        let m = tid & 31u;
        let re = sh_a[m];
        let im = sh_a[m + 32u];
        let ang = f32(tok) * inv_freq[m];
        let c = cos(ang);
        let s = sin(ang);
        k_pre = select(re * c + im * s, im * c - re * s, tid >= 32u);
    }
    workgroupBarrier();

    let h_off = head * 256u + tid;
    sh_a[tid] = (k_pre - mu_k[h_off]) * w_k[h_off] * rh_signs[tid];
    workgroupBarrier();

    fwht_256(tid);

    let v = sh_a[tid];
    sh_red[tid] = v * v;
    workgroupBarrier();
    for (var s_red: u32 = 128u; s_red > 0u; s_red = s_red >> 1u) {
        if (tid < s_red) {
            sh_red[tid] = sh_red[tid] + sh_red[tid + s_red];
        }
        workgroupBarrier();
    }
    let rms = max(sqrt(sh_red[0] / 256.0), 1e-6);
    if (tid == 0u) {
        k_vq4d_rms[ht] = rms;
    }
    sh_a[tid] = v / rms;
    workgroupBarrier();

    if (tid < 64u) {
        let base = tid * 4u;
        let x4 = vec4<f32>(sh_a[base], sh_a[base + 1u], sh_a[base + 2u], sh_a[base + 3u]);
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

    if (tid < 16u) {
        let b = tid * 4u;
        k_vq4d_packed[ht * 16u + tid] = (sh_bytes[b] & 0xFFu)
            | ((sh_bytes[b + 1u] & 0xFFu) << 8u)
            | ((sh_bytes[b + 2u] & 0xFFu) << 16u)
            | ((sh_bytes[b + 3u] & 0xFFu) << 24u);
    }
}

@compute @workgroup_size(256, 1, 1)
fn score_qwen4_fp16(
    @builtin(workgroup_id) wg: vec3<u32>,
    @builtin(local_invocation_id) lid: vec3<u32>,
) {
    let tid = lid.x;
    let tok = wg.x + wg.z * 65535u;
    let head = wg.y;
    if (tok >= params.num_tokens || head >= params.num_heads) {
        return;
    }
    let ht = head * params.num_tokens + tok;
    let hp = unpack2x16float(k_fp16_packed[ht * 128u + (tid >> 1u)]);
    let k_val = select(hp.x, hp.y, (tid & 1u) == 1u);
    sh_red[tid] = q_vec[head * 256u + tid] * k_val;
    workgroupBarrier();
    for (var s_red: u32 = 128u; s_red > 0u; s_red = s_red >> 1u) {
        if (tid < s_red) {
            sh_red[tid] = sh_red[tid] + sh_red[tid + s_red];
        }
        workgroupBarrier();
    }
    if (tid == 0u) {
        scores_out[ht] = sh_red[0] * 0.0625;
    }
}

@compute @workgroup_size(256, 1, 1)
fn score_qwen4_vq4d(
    @builtin(workgroup_id) wg: vec3<u32>,
    @builtin(local_invocation_id) lid: vec3<u32>,
) {
    let tid = lid.x;
    let tok = wg.x + wg.z * 65535u;
    let head = wg.y;
    if (tok >= params.num_tokens || head >= params.num_heads) {
        return;
    }
    let ht = head * params.num_tokens + tok;
    let rms = k_vq4d_rms[ht];

    let blk = tid >> 2u;       // 0..63
    let lane = tid & 3u;
    let word = k_vq4d_packed[ht * 16u + (blk >> 2u)];
    let c_idx = (word >> ((blk & 3u) * 8u)) & 0xFFu;
    let c4 = cb_vq4d[c_idx];
    let val = select(select(c4.x, c4.y, lane == 1u), select(c4.z, c4.w, lane == 3u), lane >= 2u);
    sh_a[tid] = val * rms;
    workgroupBarrier();

    fwht_256(tid);

    let h_off = head * 256u + tid;
    let k_pre = mu_k[h_off] + (sh_a[tid] * rh_signs[tid]) / max(w_k[h_off], 1e-4);
    sh_a[tid] = k_pre;
    workgroupBarrier();

    var k_post = k_pre;
    if (tid < 64u) {
        let m = tid & 31u;
        let re = sh_a[m];
        let im = sh_a[m + 32u];
        let ang = f32(tok) * inv_freq[m];
        let c = cos(ang);
        let s = sin(ang);
        k_post = select(re * c - im * s, im * c + re * s, tid >= 32u);
    }

    sh_red[tid] = q_vec[h_off] * k_post;
    workgroupBarrier();
    for (var s_red: u32 = 128u; s_red > 0u; s_red = s_red >> 1u) {
        if (tid < s_red) {
            sh_red[tid] = sh_red[tid] + sh_red[tid + s_red];
        }
        workgroupBarrier();
    }
    if (tid == 0u) {
        scores_out[ht] = sh_red[0] * 0.0625;
    }
}

@compute @workgroup_size(256, 1, 1)
fn score_qwen4_e8(
    @builtin(workgroup_id) wg: vec3<u32>,
    @builtin(local_invocation_id) lid: vec3<u32>,
) {
    let tid = lid.x;
    let tok = wg.x + wg.z * 65535u;
    let head = wg.y;
    if (tok >= params.num_tokens || head >= params.num_heads) {
        return;
    }
    let ht = head * params.num_tokens + tok;
    let rms = k_e8_rms[ht];

    let blk = tid >> 3u;       // 0..31
    let lane = tid & 7u;
    let word = k_e8_packed[ht * 8u + (blk >> 2u)];
    let c_idx = (word >> ((blk & 3u) * 8u)) & 0xFFu;
    let c4 = cb_e8[c_idx * 2u + (lane >> 2u)];
    let sub = lane & 3u;
    let val = select(select(c4.x, c4.y, sub == 1u), select(c4.z, c4.w, sub == 3u), sub >= 2u);
    sh_a[tid] = val * rms;
    workgroupBarrier();

    fwht_256(tid);

    let h_off = head * 256u + tid;
    let k_pre = mu_k[h_off] + (sh_a[tid] * rh_signs[tid]) / max(w_k[h_off], 1e-4);
    sh_a[tid] = k_pre;
    workgroupBarrier();

    var k_post = k_pre;
    if (tid < 64u) {
        let m = tid & 31u;
        let re = sh_a[m];
        let im = sh_a[m + 32u];
        let ang = f32(tok) * inv_freq[m];
        let c = cos(ang);
        let s = sin(ang);
        k_post = select(re * c - im * s, im * c + re * s, tid >= 32u);
    }

    sh_red[tid] = q_vec[h_off] * k_post;
    workgroupBarrier();
    for (var s_red: u32 = 128u; s_red > 0u; s_red = s_red >> 1u) {
        if (tid < s_red) {
            sh_red[tid] = sh_red[tid] + sh_red[tid + s_red];
        }
        workgroupBarrier();
    }
    if (tid == 0u) {
        scores_out[ht] = sh_red[0] * 0.0625;
    }
}
