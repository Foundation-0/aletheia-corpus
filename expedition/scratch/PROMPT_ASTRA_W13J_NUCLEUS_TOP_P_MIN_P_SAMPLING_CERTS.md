# Exact Certificate & AVX-512F Verification Engine: `Moissanite-Labs/nucleus-top-p-min-p-sampling-certs`

Build, verify, and publish a brand-new, self-contained **public Apache-2.0** repository:
- GitHub repo: **`Moissanite-Labs/nucleus-top-p-min-p-sampling-certs`** (create publicly under `Moissanite-Labs` with `gh repo create Moissanite-Labs/nucleus-top-p-min-p-sampling-certs --public --description "Exact rational certificates and AVX-512F verification kernels for Top-k, Top-p nucleus, and Min-p LLM decoding filters, tie-boundary invariants, and probability renormalization"`).
- Local workspace: `[REDACTED_SECRET:unix_home_path]/Projects/nucleus-top-p-min-p-sampling-certs`

## Core LLM Decoding & Sampling Certificate Domains (Exact `int`/`fractions.Fraction` Oracle — ZERO Floats in Proofs!)
1. **Exact Top-$k$, Top-$p$ (Nucleus), and Min-$p$ Filter Set Certificates:**
   - Exact sorted rational probability simplex $p_1 \ge p_2 \ge \dots \ge p_V \ge 0$, $\sum_{i=1}^V p_i = 1$, proving exact **Non-Empty Support Invariant**: for every $p \in (0, 1]$, the minimal prefix $S_{\mathrm{top\text{-}p}}$ with $\sum_{i \le m} p_i \ge p$ is non-empty ($m \ge 1$) and uniquely contains the first token crossing threshold $p$; for every $\tau_{\min} \in (0, 1]$, Min-$p$ ($p_i \ge \tau_{\min} p_1$) ALWAYS retains at least $p_1$ (exact threshold $p_1 \ge \tau_{\min} p_1$)!
   - Exact **Filter Ordering & Composition Non-Commutativity Obstruction**: prove with exact rational distributions that **`Top-k` then `Top-p` vs `Top-p` then `Top-k` DO NOT COMMUTE** when renormalizing between stages (renormalizing after `Top-k` inflates prefix mass, shrinking the subsequent `Top-p` nucleus strictly compared to applying `Top-p` first!) — AND prove exact **`Min-p` Scale-Invariance under Uniform Tail Splitting** vs **`Top-p` Tail-Splitting Sensitivity**!
   - Exact **Tie-Breaking Permutation-Invariance Obstruction**: when multiple tokens share equal probability $p_j = p_{j+1}$ straddling the `Top-k` or `Top-p` cutoff, naive index-order truncation breaks permutation symmetry and changes the support distribution depending on vocabulary ordering, whereas tie-aware group inclusion restores exact symmetry!
2. **Exact Renormalized Entropy Contraction, Temperature Monotonicity & Typical-Sampling / Inverse-CDF Certificates:**
   - Exact proof that truncating any strict tail ($m < V$ with $\sum_{i > m} p_i > 0$) and renormalizing $\tilde{p}_i = p_i / Z$ strictly increases every retained token probability ($\tilde{p}_i > p_i$) and strictly bounds total variation distance $d_{\mathrm{TV}}(p, \tilde{p}) = 1 - Z \le 1 - p$!
   - Exact **Greedy Mode-Collapse Obstruction** ($p \to 0$ or $k = 1$ collapses all entropy to $0$) vs **Flat-Distribution Nucleus Blowup** (for uniform $p_i = 1/V$, `Top-p` keeps $\lceil p V \rceil$ tokens while `Min-p` keeps ALL $V$ tokens for any $\tau_{\min} \le 1$!).
   - Exact rational inverse-CDF categorical interval lookup $\sum_{j < i} \tilde{p}_j \le u < \sum_{j \le i} \tilde{p}_j$ proving exact unbiasedness over rational grid uniforms!
3. **Exact `binary32` Cumulative-Sum Boundary-Flip Witness & Strict C11 + ASan/UBSan + Scalar / AVX2 / AVX-512F Engine:**
   - Construct exact rational distributions where `binary32` cumulative probability sum crosses $p$ one token EARLY or LATE relative to exact `Fraction` prefix sum, flipping the nucleus support set!
   - Implement exact scaled-integer prefix-sum nucleus `Top-p`, `Min-p` threshold filter, renormalization mass $Z$, and inverse-CDF categorical search kernels in strict C11 with Scalar (`-fno-tree-vectorize`), AVX2, and AVX-512F paths.
   - Prove **0 differing bits** across Scalar, AVX2, and AVX-512F over thousands of vocabulary distributions, kill `100%` of injected Python and native mutations, and benchmark 7-trial CPU-time medians (`OMP_NUM_THREADS=1`).

## Mandatory Build, Audit & Publishing Hygiene
- `Makefile` with `make check` running: exact Python certificate generator + verifier in all 3 strict modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), `SHA256SUMS` byte-exact regeneration check, strict C11 + ASan + UBSan build & bit-exact SIMD + mutation suite, and 7-trial benchmark.
- Clean `README.md` (natural British technical prose, **0 internal IDs**, **0 host paths**, **0 model/vendor/CLI names**, `WEIGHTS=0`, Apache-2.0 `LICENSE`).
- Push clean `main` to `Moissanite-Labs/nucleus-top-p-min-p-sampling-certs`, verify in a fresh anonymous `/tmp` clone (`make check` with `OMP_NUM_THREADS=1`), remove `/tmp` clone, and pass `aletheia audit-check` cleanly (`0` bare assertions, `0` warnings, `0` `__pycache__`, `0` leaks).
- Write a `<=20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13J_NUCLEUS_TOP_P_MIN_P_SAMPLING_CERTS_DEC11.md` with repo URL, remote SHA, exact theorem/counterexample counts, mutation kill counts, SIMD speedups, and `audit-check` verdict.
