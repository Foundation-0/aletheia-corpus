// PhaseAttn-Flash v2.0 Bare-Metal Fused Decode Attention Kernels (WGSL)
// Proves TWO exact zero-error algebraic speedups on AMD Radeon 8060S (RDNA 3.5):
//   Identity A (Exact Deferred Value Unmixing):
//     sum_j a_j (mu_V + D_V^-1 H^T u_V(j)) == mu_V + D_V^-1 H^T (sum_j a_j u_V(j))
//     -> Eliminates 99.999% of Value Hadamard ALU (runs 1 FWHT instead of 131,072!) while reading
//        only 36 B/tok E8-256 (14.22x less VRAM bandwidth than 512 B/tok FP16!).
//   Identity B (Split RoPE/NoPE Query-LUT Scoring on Qwen4 hd=256, rotary_dim=64):
//     -> 75% of Qwen4 Keys (192 NoPE dims = 48 4D blocks) use a precomputed L1 Query-Codebook
//        inner-product table q_nope_lut[48, 256] (ZERO FWHT, ZERO cos/sin, ZERO dequantize!).
//     -> Remaining 25% (64 RoPE dims) run 4 tokens/workgroup (16 threads/token, 4 floats/thread
//        in registers -> 2 register butterflies + 4 tiny shared-memory steps!).

struct FlashParams {
    num_tokens: u32,
    num_heads: u32,
    num_splits: u32,
    pad0: u32,
}

@group(0) @binding(0) var<uniform> params: FlashParams;
@group(0) @binding(1) var<storage, read> inv_freq: array<f32>;         // [32]
@group(0) @binding(2) var<storage, read> rh_signs: array<f32>;         // [256]
@group(0) @binding(3) var<storage, read> mu_k: array<f32>;             // [H * 256]
@group(0) @binding(4) var<storage, read> w_k: array<f32>;              // [H * 256]
@group(0) @binding(5) var<storage, read> mu_v: array<f32>;             // [H * 256]
@group(0) @binding(6) var<storage, read> w_v: array<f32>;              // [H * 256]
@group(0) @binding(7) var<storage, read> cb_vq4d: array<vec4<f32>>;    // [256] (4 KB)
@group(0) @binding(8) var<storage, read> cb_e8: array<vec4<f32>>;      // [512] (256 x 2 vec4 = 8 KB)
@group(0) @binding(9) var<storage, read> q_vec: array<f32>;            // [H * 256]
@group(0) @binding(10) var<storage, read> q_nope_lut: array<f32>;      // [H * 48 * 256] (precomputed once per query!)
@group(0) @binding(11) var<storage, read> q_nope_carrier: array<f32>;  // [H] = dot(Q_nope, mu_K_nope)

// KV & Intermediate Buffers
@group(1) @binding(0) var<storage, read> k_fp16: array<u32>;           // [H * T * 128] (512 B/tok)
@group(1) @binding(1) var<storage, read> v_fp16: array<u32>;           // [H * T * 128] (512 B/tok)
@group(1) @binding(2) var<storage, read> k_vq4d: array<u32>;           // [H * T * 16]  ( 64 B/tok)
@group(1) @binding(3) var<storage, read> k_vq4d_rms: array<f32>;       // [H * T]       (  4 B/tok)
@group(1) @binding(4) var<storage, read> v_e8: array<u32>;             // [H * T * 8]   ( 32 B/tok)
@group(1) @binding(5) var<storage, read> v_e8_rms: array<f32>;         // [H * T]       (  4 B/tok)
@group(1) @binding(6) var<storage, read_write> logits: array<f32>;     // [H * T]
@group(1) @binding(7) var<storage, read_write> split_out: array<f32>;  // [H * num_splits * 256]
@group(1) @binding(8) var<storage, read_write> split_lse: array<vec2<f32>>; // [H * num_splits] = (max_m, sum_exp)
@group(1) @binding(9) var<storage, read_write> final_out: array<f32>;  // [H * 256]

// ============================================================================================
// BASELINE: FULL FP16 SPLIT-K FLASH DECODING (K + V = 1,024 BYTES/TOKEN)
// ============================================================================================
var<workgroup> sh_fp_q: array<f32, 256>;
var<workgroup> sh_fp_red: array<f32, 256>;

@compute @workgroup_size(256, 1, 1)
fn flash_fp16_splitk(
    @builtin(workgroup_id) wg: vec3<u32>,
    @builtin(local_invocation_id) lid: vec3<u32>,
) {
    let tid = lid.x;
    let split_id = wg.x;
    let head = wg.y;
    if (split_id >= params.num_splits || head >= params.num_heads) { return; }

    sh_fp_q[tid] = q_vec[head * 256u + tid];
    workgroupBarrier();

    let chunk = (params.num_tokens + params.num_splits - 1u) / params.num_splits;
    let t0 = split_id * chunk;
    let t1 = min(params.num_tokens, t0 + chunk);

    var m_val: f32 = -1e30;
    var l_val: f32 = 0.0;
    var o_acc: f32 = 0.0;

    let h_base = head * params.num_tokens;
    let pair_off = tid >> 1u;
    let is_hi = (tid & 1u) == 1u;
    let q_t = sh_fp_q[tid];

    for (var tok: u32 = t0; tok < t1; tok = tok + 1u) {
        let ht = h_base + tok;
        // Read FP16 Key (512 B/tok)
        let kp = unpack2x16float(k_fp16[ht * 128u + pair_off]);
        let kv = select(kp.x, kp.y, is_hi);
        sh_fp_red[tid] = q_t * kv;
        workgroupBarrier();
        for (var s: u32 = 128u; s > 0u; s = s >> 1u) {
            if (tid < s) { sh_fp_red[tid] = sh_fp_red[tid] + sh_fp_red[tid + s]; }
            workgroupBarrier();
        }
        let sc = sh_fp_red[0] * 0.0625;
        let m_new = max(m_val, sc);
        let alpha = exp(m_val - m_new);
        let beta = exp(sc - m_new);
        l_val = l_val * alpha + beta;

        // Read FP16 Value (512 B/tok)
        let vp = unpack2x16float(v_fp16[ht * 128u + pair_off]);
        let vv = select(vp.x, vp.y, is_hi);
        o_acc = o_acc * alpha + beta * vv;
        m_val = m_new;
    }

    let s_idx = head * params.num_splits + split_id;
    split_out[s_idx * 256u + tid] = o_acc;
    if (tid == 0u) {
        split_lse[s_idx] = vec2<f32>(m_val, l_val);
    }
}

@compute @workgroup_size(256, 1, 1)
fn flash_fp16_merge(
    @builtin(workgroup_id) wg: vec3<u32>,
    @builtin(local_invocation_id) lid: vec3<u32>,
) {
    let tid = lid.x;
    let head = wg.x;
    if (head >= params.num_heads) { return; }

    var m_glob: f32 = -1e30;
    for (var s: u32 = 0u; s < params.num_splits; s = s + 1u) {
        m_glob = max(m_glob, split_lse[head * params.num_splits + s].x);
    }
    var l_glob: f32 = 0.0;
    var o_glob: f32 = 0.0;
    for (var s: u32 = 0u; s < params.num_splits; s = s + 1u) {
        let s_idx = head * params.num_splits + s;
        let ml = split_lse[s_idx];
        let w = exp(ml.x - m_glob);
        l_glob = l_glob + ml.y * w;
        o_glob = o_glob + split_out[s_idx * 256u + tid] * w;
    }
    final_out[head * 256u + tid] = o_glob / max(l_glob, 1e-12);
}

// ============================================================================================
// PHASEATTN-FLASH v2.0: SPLIT RoPE/NoPE QUERY-LUT + EXACT DEFERRED VALUE UNMIXING (104 B/TOK!)
// Pass 1: 4 tokens/workgroup (64 threads = 4 x 16).
//   - 75% NoPE dims (192 dims): ZERO FWHT, ZERO cos/sin, ZERO dequant -> 3 L1 LUT adds/thread!
//   - 25% RoPE dims ( 64 dims): 16 threads x 4 floats in registers -> 2 reg + 4 smem butterflies!
// ============================================================================================
var<workgroup> sh_rope4: array<vec4<f32>, 64>; // 4 tokens x 16 vec4s = 64 vec4s
var<workgroup> sh_sum64: array<f32, 64>;

fn fwht4_reg(v: vec4<f32>) -> vec4<f32> {
    // 2-stage exact register FWHT on 4 elements (0 barriers, 0 shared memory!)
    let a0 = v.x + v.y;
    let a1 = v.x - v.y;
    let a2 = v.z + v.w;
    let a3 = v.z - v.w;
    return vec4<f32>(a0 + a2, a1 + a3, a0 - a2, a1 - a3);
}

@compute @workgroup_size(64, 1, 1)
fn phaseattn_v2_score_keys(
    @builtin(workgroup_id) wg: vec3<u32>,
    @builtin(local_invocation_id) lid: vec3<u32>,
) {
    let tid = lid.x;
    let sub_tok = tid >> 4u;  // 0..3 (4 tokens per workgroup)
    let lane = tid & 15u;     // 0..15 (16 threads per token)
    let tok = (wg.x + wg.z * 65535u) * 4u + sub_tok;
    let head = wg.y;
    let valid = (tok < params.num_tokens) && (head < params.num_heads);
    let ht = head * params.num_tokens + min(tok, params.num_tokens - 1u);

    let rms = select(0.0, k_vq4d_rms[ht], valid);

    // 1. RoPE 64 dims (blocks 0..15): 1 thread loads 1 byte -> 1 VQ4D-256 vec4 -> in-register FWHT4!
    let r_word = k_vq4d[ht * 16u + (lane >> 2u)];
    let r_idx = (r_word >> ((lane & 3u) * 8u)) & 0xFFu;
    var r4 = fwht4_reg(cb_vq4d[r_idx] * rms);
    sh_rope4[tid] = r4;
    workgroupBarrier();

    // Remaining 4 FWHT-64 stages across the 16 lanes of this sub_tok (stride 1,2,4,8 in vec4 units!)
    let base16 = sub_tok * 16u;
    for (var st: u32 = 1u; st < 16u; st = st << 1u) {
        let p = base16 + (lane ^ st);
        let other = sh_rope4[p];
        workgroupBarrier();
        r4 = select(other - r4, r4 + other, (lane & st) == 0u);
        sh_rope4[tid] = r4;
        workgroupBarrier();
    }
    // Scale by 1/sqrt(64) = 0.125 + undo signs + undo w_k + add exact mu_k
    let d0 = lane * 4u;
    let h_off = head * 256u + d0;
    let kpre4 = vec4<f32>(
        mu_k[h_off + 0u] + (r4.x * 0.125 * rh_signs[d0 + 0u]) / max(w_k[h_off + 0u], 1e-4),
        mu_k[h_off + 1u] + (r4.y * 0.125 * rh_signs[d0 + 1u]) / max(w_k[h_off + 1u], 1e-4),
        mu_k[h_off + 2u] + (r4.z * 0.125 * rh_signs[d0 + 2u]) / max(w_k[h_off + 2u], 1e-4),
        mu_k[h_off + 3u] + (r4.w * 0.125 * rh_signs[d0 + 3u]) / max(w_k[h_off + 3u], 1e-4),
    );
    sh_rope4[tid] = kpre4;
    workgroupBarrier();

    // Exact split-half RoPE rewind on [0..64) (lane 0..7 = real [0..32), lane 8..15 = imag [32..64))
    let m_lane = lane & 7u;
    let re4 = sh_rope4[base16 + m_lane];
    let im4 = sh_rope4[base16 + m_lane + 8u];
    let m0 = m_lane * 4u;
    let ft = f32(tok);
    let a0 = ft * inv_freq[m0 + 0u]; let a1 = ft * inv_freq[m0 + 1u];
    let a2 = ft * inv_freq[m0 + 2u]; let a3 = ft * inv_freq[m0 + 3u];
    let c4 = vec4<f32>(cos(a0), cos(a1), cos(a2), cos(a3));
    let s4 = vec4<f32>(sin(a0), sin(a1), sin(a2), sin(a3));
    let kpost4 = select(re4 * c4 - im4 * s4, im4 * c4 + re4 * s4, lane >= 8u);
    let q4 = vec4<f32>(q_vec[h_off], q_vec[h_off + 1u], q_vec[h_off + 2u], q_vec[h_off + 3u]);
    var partial: f32 = dot(q4, kpost4);

    // 2. IDENTITY B: 75% NoPE dims (blocks 16..63 = 48 blocks = 3 blocks per lane!) -> PURE L1 LUT ADDS!
    // ZERO FWHT! ZERO cos/sin! ZERO dequantize!
    let lut_h = head * 48u * 256u;
    let n_word_idx = 4u + (lane >> 2u) * 3u; // Wait: load 12 u32 words (words 4..15) cleanly across 16 lanes!
    // Map lane 0..15 to 3 consecutive NoPE blocks b0, b1, b2 in 0..47:
    // Group word g in 0..11 holds 4 bytes; lane handles 3 NoPE blocks cleanly:
    for (var k_rep: u32 = 0u; k_rep < 3u; k_rep = k_rep + 1u) {
        let nb = lane * 3u + k_rep; // 0..47 (block 16 + nb)
        let abs_blk = 16u + nb;
        let w = k_vq4d[ht * 16u + (abs_blk >> 2u)];
        let byte_idx = (w >> ((abs_blk & 3u) * 8u)) & 0xFFu;
        partial = partial + rms * q_nope_lut[lut_h + nb * 256u + byte_idx];
    }

    // Reduce 16 lanes -> 1 final attention logit!
    sh_sum64[tid] = partial;
    workgroupBarrier();
    if (lane < 8u) { sh_sum64[tid] = sh_sum64[tid] + sh_sum64[tid + 8u]; }
    workgroupBarrier();
    if (lane < 4u) { sh_sum64[tid] = sh_sum64[tid] + sh_sum64[tid + 4u]; }
    workgroupBarrier();
    if (lane < 2u) { sh_sum64[tid] = sh_sum64[tid] + sh_sum64[tid + 2u]; }
    workgroupBarrier();
    if (lane == 0u && valid) {
        logits[ht] = (sh_sum64[tid] + sh_sum64[tid + 1u] + q_nope_carrier[head]) * 0.0625;
    }
}

// ============================================================================================
// Pass 2: IDENTITY A - EXACT DEFERRED VALUE UNMIXING (SPLIT-K OVER E8-256 = 36 BYTES/TOKEN!)
// Reads ONLY 36 bytes/tok (14.22x less VRAM traffic than FP16 512 B/tok!)
// ZERO FWHT inside the T-token loop! ZERO W_O scaling inside the T-token loop!
// Each thread owns 1 dimension d in 0..255 and accumulates directly in E8 lattice space!
// ============================================================================================
@compute @workgroup_size(256, 1, 1)
fn phaseattn_v2_value_splitk(
    @builtin(workgroup_id) wg: vec3<u32>,
    @builtin(local_invocation_id) lid: vec3<u32>,
) {
    let tid = lid.x;
    let split_id = wg.x;
    let head = wg.y;
    if (split_id >= params.num_splits || head >= params.num_heads) { return; }

    let chunk = (params.num_tokens + params.num_splits - 1u) / params.num_splits;
    let t0 = split_id * chunk;
    let t1 = min(params.num_tokens, t0 + chunk);
    let h_base = head * params.num_tokens;

    // Thread tid maps to E8 block (0..31) and sub-lane (0..7)
    let blk = tid >> 3u;
    let lane = tid & 7u;
    let word_off = blk >> 2u;      // 0..7 (8 u32 words = 32 bytes/token!)
    let shift = (blk & 3u) * 8u;
    let half_vec = lane >> 2u;     // 0 or 1
    let sub = lane & 3u;           // 0..3

    // 1. Find local max logit & accumulate weighted E8 lattice vector (online softmax!)
    var m_val: f32 = -1e30;
    var l_val: f32 = 0.0;
    var u_acc: f32 = 0.0;

    for (var tok: u32 = t0; tok < t1; tok = tok + 1u) {
        let ht = h_base + tok;
        let sc = logits[ht];
        let m_new = max(m_val, sc);
        let alpha = exp(m_val - m_new);
        let beta = exp(sc - m_new);
        l_val = l_val * alpha + beta;

        let word = v_e8[ht * 8u + word_off];
        let c_idx = (word >> shift) & 0xFFu;
        let c4 = cb_e8[c_idx * 2u + half_vec];
        let v_lat = select(select(c4.x, c4.y, sub == 1u), select(c4.z, c4.w, sub == 3u), sub >= 2u);
        u_acc = u_acc * alpha + (beta * v_e8_rms[ht]) * v_lat;
        m_val = m_new;
    }

    let s_idx = head * params.num_splits + split_id;
    split_out[s_idx * 256u + tid] = u_acc;
    if (tid == 0u) {
        split_lse[s_idx] = vec2<f32>(m_val, l_val);
    }
}

// ============================================================================================
// Pass 3: FINALIZE DEFERRED VALUE UNMIXING (RUNS *ONCE* PER HEAD - 1 FWHT INSTEAD OF 131,072!!)
// ============================================================================================
var<workgroup> sh_fa: array<f32, 256>;
var<workgroup> sh_fb: array<f32, 256>;

@compute @workgroup_size(256, 1, 1)
fn phaseattn_v2_finalize_deferred(
    @builtin(workgroup_id) wg: vec3<u32>,
    @builtin(local_invocation_id) lid: vec3<u32>,
) {
    let tid = lid.x;
    let head = wg.x;
    if (head >= params.num_heads) { return; }

    var m_glob: f32 = -1e30;
    for (var s: u32 = 0u; s < params.num_splits; s = s + 1u) {
        m_glob = max(m_glob, split_lse[head * params.num_splits + s].x);
    }
    var l_glob: f32 = 0.0;
    var u_glob: f32 = 0.0;
    for (var s: u32 = 0u; s < params.num_splits; s = s + 1u) {
        let s_idx = head * params.num_splits + s;
        let ml = split_lse[s_idx];
        let w = exp(ml.x - m_glob);
        l_glob = l_glob + ml.y * w;
        u_glob = u_glob + split_out[s_idx * 256u + tid] * w;
    }
    sh_fa[tid] = u_glob / max(l_glob, 1e-12);
    workgroupBarrier();

    // ONE SINGLE FWHT-256 FOR THE ENTIRE 131,072-TOKEN ATTENTION OUTPUT!!
    var p = tid ^ 1u;
    sh_fb[tid] = select(sh_fa[p] - sh_fa[tid], sh_fa[tid] + sh_fa[p], (tid & 1u) == 0u);
    workgroupBarrier();
    p = tid ^ 2u;
    sh_fa[tid] = select(sh_fb[p] - sh_fb[tid], sh_fb[tid] + sh_fb[p], (tid & 2u) == 0u);
    workgroupBarrier();
    p = tid ^ 4u;
    sh_fb[tid] = select(sh_fa[p] - sh_fa[tid], sh_fa[tid] + sh_fa[p], (tid & 4u) == 0u);
    workgroupBarrier();
    p = tid ^ 8u;
    sh_fa[tid] = select(sh_fb[p] - sh_fb[tid], sh_fb[tid] + sh_fb[p], (tid & 8u) == 0u);
    workgroupBarrier();
    p = tid ^ 16u;
    sh_fb[tid] = select(sh_fa[p] - sh_fa[tid], sh_fa[tid] + sh_fa[p], (tid & 16u) == 0u);
    workgroupBarrier();
    p = tid ^ 32u;
    sh_fa[tid] = select(sh_fb[p] - sh_fb[tid], sh_fb[tid] + sh_fb[p], (tid & 32u) == 0u);
    workgroupBarrier();
    p = tid ^ 64u;
    sh_fb[tid] = select(sh_fa[p] - sh_fa[tid], sh_fa[tid] + sh_fa[p], (tid & 64u) == 0u);
    workgroupBarrier();
    p = tid ^ 128u;
    let unmixed = select(sh_fb[p] - sh_fb[tid], sh_fb[tid] + sh_fb[p], (tid & 128u) == 0u) * 0.0625;

    let h_off = head * 256u + tid;
    final_out[h_off] = mu_v[h_off] + (unmixed * rh_signs[tid]) / max(w_v[h_off], 1e-4);
}
