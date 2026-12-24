You are an autonomous frontier-ML-systems & exact-verification research engineer building a brand-new standalone public repository for `Moissanite-Labs`:

- **Target Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5k-attention-exact-certs`
- **Target GitHub Repo (local init only — DO NOT push, DO NOT create remote, DO NOT call `gh`):** `Moissanite-Labs/attention-exact-certs`
- **License:** Apache-2.0 (`LICENSE` file with copyright `Moissanite-Labs Contributors`, 2026)

### Mission — Exact Online-Softmax / FlashAttention Tiling Invariance, Algebraic RoPE Orthogonality, Causal-Mask & Attention-Sink / KV-Eviction Error-Bound Certifier (Python + Standalone C11 / AVX-512F)
Build an exact, zero-float-verification, zero-external-dependency (`stdlib` Python `int`/`fractions.Fraction` + standalone C11 checked `__int128` + AVX-512F verified fixed-point kernel) certificate engine for the algebraic invariants, tiling identities, and exact error bounds of modern transformer attention:

1. **Exact Online-Softmax / FlashAttention Algebraic Associativity & Tiling-Invariance Certificates:**
   - Certify the exact **Milakov–Gimelshein / FlashAttention monoid** $(m, \ell, o) \oplus (m', \ell', o')$ on arbitrary block partitions of scores $s \in \mathbb{Q}^N$ and values $V \in \mathbb{Q}^{N \times d}$ using exact rational exponential weights $w_i \in \mathbb{Q}_{>0}$ (both exact rational weights $w_i = 2^{k_i} \cdot r_i$ and exact rational-bracketed $\exp(s_i - m)$ via certified alternating Taylor/Padé enclosures $[\underline{e}_i, \overline{e}_i] \subset \mathbb{Q}_{>0}$!):
     - Certify **exact associative invariance** across ALL tile sizes $B \in \{1, 2, 3, 4, 7, 8, 16, 32, N\}$ and non-uniform block partitions: the exact rational online-rescaled output equals the full-sequence reference output with **0 residual** (exact equality in $\mathbb{Q}$!).
     - Certify exact **shift invariance** $\operatorname{softmax}(s + c \mathbf{1}) = \operatorname{softmax}(s)$ and exact **causal-mask** invariance (changing any future key/value $j > i$ changes row $i$ by identically `0`).
     - Certify **exact online-rescaling overflow/underflow safety** for extreme logits ($s_{\max} = +10{,}000$, $s_{\min} = -10{,}000$ where naive $\exp(s)$ overflows `binary64` immediately, while max-shifted online rescaling stays strictly bounded in $(0, 1]$!).

2. **Exact Algebraic RoPE ($SO(2)$ Rotary Positional Embedding) & Linear-Bias Commutation Certificates:**
   - Represent exact 2D rotary blocks via **Pythagorean / rational-circle points** $(c_\theta, s_\theta) = \left(\frac{1-t^2}{1+t^2}, \frac{2t}{1+t^2}\right) \in \mathbb{Q}^2$ ($c_\theta^2 + s_\theta^2 = 1$) AND exact cyclotomic / Chebyshev multiples $(c_{n\theta}, s_{n\theta}) = (T_n(c_\theta), s_\theta U_{n-1}(c_\theta)) \in \mathbb{Q}^2$:
     - Certify exact **$SO(2)$ orthogonality** $R(n\theta)^\top R(n\theta) = I$, $\det R(n\theta) = 1$, exact **group homomorphism** $R(m\theta)^\top R(n\theta) = R((n-m)\theta)$, and exact **relative-position inner-product invariance** $\langle R(m\theta) q, R(n\theta) k \rangle = \langle q, R((n-m)\theta) k \rangle$ for positions up to $n = 8{,}192$!
     - Certify **exact RoPE-plus-bias linearity** $R_t(W_k h_t + b_k) = R_t(W_k h_t) + R_t(b_k)$ and **exact norm preservation** $\|R_t(x)\|_2^2 = \|x\|_2^2$ (showing why additive $k$-bias quantization errors rotate without shrinking and why $0$-bpw exact bias separation eliminates catastrophic RoPE rotation error!).
     - Certify **GQA (Grouped-Query Attention) head-sharing invariance** and exact **value-orthogonal gauge symmetry** $(Q U, K U)$ for exact rational orthogonal $U \in O(d, \mathbb{Q})$.

3. **Exact KV-Cache Eviction / Sparse Attention / Attention-Sink Output Error Bounds (Tight & Sharp!):**
   - Given exact normalized attention weights $p \in \Delta^{N-1} \cap \mathbb{Q}_{\ge 0}^N$ (sum $= 1$), value matrix $V \in \mathbb{Q}^{N \times d}$, and kept subset $S \subset [N]$ (evicted set $E = [N] \setminus S$, total evicted attention mass $\epsilon = \sum_{j \in E} p_j < 1$):
     - Certify the **exact closed-form renormalized output perturbation identity**:
       $$o_S - o = \frac{1}{1 - \epsilon} \sum_{j \in E} p_j (o - v_j)$$
       and exact sharp $\ell_\infty$ & $\ell_2^2$ error bounds:
       $$\|o_S - o\|_\infty \le \frac{\epsilon}{1 - \epsilon} \max_{j \in E} \|o - v_j\|_\infty \le \frac{\epsilon}{1 - \epsilon} \operatorname{diam}_\infty(V),$$
       and prove **sharpness** via an explicit extremal 2-cluster witness achieving **exact equality**!
     - Certify the **exact Attention-Sink / Zero-Value Bos-Token identity**: show that adding a zero-value sink key $v_0 = 0$ with score $s_0$ scales attention outputs by $(1 - p_0)$ and prevents denominator collapse / rank-1 over-mixing when all semantic keys have uniform negative scores — plus sharp negative controls where evicting an attention sink of mass $\epsilon = 19/20$ blows up output error by `19×`!

4. **Exact Float Tiling Non-Associativity Pitfall Witness (`binary16` / `bf16` / `binary32`) vs Exact Fixed-Point AVX-512F Tiling-Invariant Kernel:**
   - Construct an explicit, reproducible deterministic attention row (`N = 256, d = 64`) where `bf16` / `binary16` FlashAttention gives **measurably different outputs** depending on tile size ($B = 16$ vs $B = 64$ vs full $B = 256$), contrasting directly with our **exact fixed-point integer-accumulator online-rescaled attention kernel**!
   - Implement a **standalone C11 + AVX-512F** exact fixed-point / integer-accumulator (`int32`/`int64`/`__int128`) online-softmax tiled attention kernel (`d = 64, 128`, sequence lengths `N = 256, 1024, 4096`, tile sizes `B = 16, 32, 64, 128`) with runtime CPUID check + forced scalar fallback + ASan/UBSan build:
     - Certify **0-bit difference** (`0 ULP`, exact integer equality) between scalar and AVX-512F AND across tile sizes `B = 16, 32, 64, 128`!
     - Benchmark median wall-clock speedup of AVX-512F vs scalar C11 (`-O3`) and vs Python on the exact verification corpus (5 runs after warmup, `OMP_NUM_THREADS=1`, reporting logical GB/s & exact timings with clear scope disclaimer).

### Strict Engineering, Verification & Hygiene Standards
- **Zero floats anywhere in verification logic** (only in the clearly isolated `bf16`/`binary16` tiling-drift contrast demo!).
- **Zero shared verification code between Python and C11:**
  - `python/` (stdlib-only, `int`, `fractions.Fraction`, `math.gcd`; **0 bare `assert`** statements anywhere in runtime or verifier code — use explicit `if not ...: raise ValueError(...)`).
  - `c/` standalone C11 (`-std=c11 -O3 -Wall -Wextra -Werror` AND `-fsanitize=address,undefined -fno-omit-frame-pointer`) with checked `__int128` arithmetic + AVX-512F kernel (runtime check + forced scalar mode), verifying the exact same serialized canonical certificate corpus independently and producing **byte-for-byte identical verification digest** (`SHA-256`).
- **4-mode Python parity:** run full verification under `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, and `python3 -I -O -B -W error` + both C11 builds (`-O3` and ASan/UBSan).
- **Adversarial Mutation & Boundary Audit:**
  - Dedicated mutation harness mutating both **certificate records** AND **source predicates/guards** across Python and C11 (including causal-mask leak, broken RoPE orthogonality, wrong tile-merge rescale, violated eviction bound), achieving **100% mutant kill rate** with `0` sanitizer errors.
- **Peak RSS `< 250 MiB`** (`OMP_NUM_THREADS=1 CUDA_VISIBLE_DEVICES=""`).
- **Repository Hygiene & Prose Style:**
  - Initialize clean git repo on branch `main`, write clean, grounded README (natural technical prose, NO hype/marketing fluff, NO internal sprint/track/wave IDs, NO absolute `[REDACTED_SECRET:unix_home_path]` paths anywhere in tracked files, `WEIGHTS=0`, exact Law-4 novelty tag: `N0` mathematics, `N1` engineering candidate for exact tiling-invariant fixed-point certification & AVX-512F kernel).
  - Generate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` passes 100%.
  - **DO NOT** run `gh`, **DO NOT** push, **DO NOT** touch any file outside `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5k-attention-exact-certs` except writing the final receipt.
- **Final Receipt:** Write a compact (`<= 30` lines) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W5K_ATTENTION_EXACT_CERTS_DEC11.md` containing: repo path, commit SHA, manifest SHA-256, exact record/test counts, verified mathematical & tiling highlights, AVX-512F speedups & `0`-bit parity, 4-mode Python + C11 byte-for-byte digest, exact mutant kill counts, peak RSS, and Law-4 novelty tag.
