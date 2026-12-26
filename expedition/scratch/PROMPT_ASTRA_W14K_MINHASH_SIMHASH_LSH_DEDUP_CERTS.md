# Exact Certificate & AVX-512F Verification Engine: `Moissanite-Labs/minhash-simhash-lsh-dedup-certs`

Build, verify, and publish a brand-new, self-contained **public Apache-2.0** repository for exact MinHash, SimHash, and $(b, r)$-band Locality-Sensitive Hashing (LSH) deduplication & retrieval certificates and bit-exact SIMD kernels:
- GitHub repo: **`Moissanite-Labs/minhash-simhash-lsh-dedup-certs`** (create publicly under `Moissanite-Labs` with `gh repo create Moissanite-Labs/minhash-simhash-lsh-dedup-certs --public --description "Exact rational certificates and AVX-512F verification kernels for MinHash Jaccard unbiasedness, SimHash angular collision laws, (b,r)-band S-curve amplification, and deduplication bounds"`).
- Local workspace: `[REDACTED_SECRET:unix_home_path]/Projects/minhash-simhash-lsh-dedup-certs`

## Core ML Data-Curation & Vector-Retrieval LSH Certificate Domains (Exact `int`/`fractions.Fraction` Oracle — ZERO Floats in Proofs!)
1. **Exact MinHash Jaccard Theorem & $(b, r)$-Band LSH S-Curve Amplification:**
   - Exact exhaustive permutation proof over all $n!$ permutations ($n \le 7$, up to `5,040` permutations!) proving **Exact MinHash Unbiasedness**:
     $$\Pr_{\pi \sim S_n}\left[\min(\pi(A)) = \min(\pi(B))\right] = J(A, B) = \frac{|A \cap B|}{|A \cup B|}$$
     for ALL nonempty subset pairs $(A, B)$ with exact rational variance $\operatorname{Var}(\hat{J}_k) = \frac{J(1-J)}{k}$ across $k$ independent hashes!
   - Exact **$(b, r)$-Band LSH Amplification Law**: exact rational candidate probability $P_{b,r}(s) = 1 - (1 - s^r)^b$, proving exact strict monotonicity in $s$, exact strict increase in $b$ (more recall, more false positives), exact strict decrease in $r$ (higher precision, lower recall), exact inflection point $s_{\mathrm{inf}} = \left(\frac{r-1}{b r - 1}\right)^{1/r}$ (certified via exact rational derivative sign change!), and exact **Mis-Tuned Band Obstruction** proving why choosing too small $r$ causes false-positive explosion ($P_{b,r}(0.2) > 0.99$) while too large $r$ drops true near-duplicates ($P_{b,r}(0.8) < 0.1$)!
2. **Exact SimHash Angular Hyperplane Collision & Jaccard-vs-Cosine Metric Separation:**
   - Exact discrete symmetric-probe SimHash geometry on exact regular $2M$-gon / cubic-octahedral rational probe ensembles, proving exact rational collision rate equals exact normalized angular complement $1 - \frac{\text{separated probes}}{\text{total probes}}$, plus exact Hamming-distance expectation $\mathbb{E}[d_H(\operatorname{SimHash}(u), \operatorname{SimHash}(v))] = k \cdot p_{\mathrm{sep}}$!
   - Exact **Jaccard vs Cosine Separation Counterexamples**: construct explicit document frequency vectors $(u, v) \in \mathbb{Z}_{\ge 0}^d$ proving BOTH extremes:
     - Identical token support ($J = 1$) yet near-orthogonal weighted TF-IDF cosine ($\cos(u, v) < 1/100$)!
     - High cosine similarity ($\cos(u, v) > 99/100$) yet tiny Jaccard ($J < 1/10$) caused by rare tail tokens!
   - Exact **Linear-Hash Non-Uniformity Counterexample**: exhibit a weak modular hash $h(x) = (a x + c) \bmod p$ with collisions/bias that violates exact MinHash Jaccard equality compared to exact permutation MinHash!
3. **Exact `binary32` S-Curve Underflow Witness & Strict C11 + ASan/UBSan + Scalar / AVX2 / AVX-512F Engine:**
   - Demonstrate an explicit `binary32` precision failure where $s^r < 2^{-24}$ causes `1.0f - (1.0f - s^r)^b` to collapse identically to `0.0f` (falsely certifying ZERO false-positive collision probability across millions of document pairs!) whereas exact rational / Bernoulli-bound arithmetic captures exact positive collision probability!
   - Implement exact 64-bit/32-bit MinHash signature band-comparison & Jaccard-match counting and exact SimHash 64-bit/256-bit Hamming-distance / band-collision matching kernels in strict C11 with Scalar (`-fno-tree-vectorize`), AVX2, and AVX-512F paths.
   - Prove **0 differing bits** across Scalar, AVX2, and AVX-512F over thousands of signature corpora, kill `100%` of injected Python and native mutations, and benchmark 7-trial CPU-time medians (`OMP_NUM_THREADS=1`).

## Mandatory Build, Audit & Publishing Hygiene
- `Makefile` with `make check` running: exact Python certificate generator + verifier in all 3 strict modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), `SHA256SUMS` byte-exact regeneration check, strict C11 + ASan + UBSan build & bit-exact SIMD + mutation suite, and 7-trial benchmark.
- Clean `README.md` (natural British technical prose, **0 internal IDs**, **0 host paths**, **0 model/vendor/CLI names**, `WEIGHTS=0`, Apache-2.0 `LICENSE`).
- Push clean `main` to `Moissanite-Labs/minhash-simhash-lsh-dedup-certs`, verify in a fresh anonymous `/tmp` clone (`make check` with `OMP_NUM_THREADS=1`), remove `/tmp` clone, and pass `aletheia audit-check` cleanly (`0` bare assertions, `0` warnings, `0` `__pycache__`, `0` leaks).
- Write a `<=20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W14K_MINHASH_SIMHASH_LSH_DEDUP_CERTS_DEC12.md` with repo URL, remote SHA, exact theorem/counterexample counts, mutation kill counts, SIMD speedups, and `audit-check` verdict.
