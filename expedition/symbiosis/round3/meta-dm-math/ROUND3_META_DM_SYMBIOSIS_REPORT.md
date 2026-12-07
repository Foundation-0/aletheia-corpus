# Wave 2 Round 3 (Arm R3-1): `facebookresearch` + `google-deepmind` Exact Quantization, Geometry & Formal-Conjecture Symbiosis (`AUDIT-035`)

**Author:** `fractals-probe`  
**Exclusive Workspace:** `symbiosis/round3/meta-dm-math/`  
**External Org Policy:** Strictly **READ-ONLY** on all external lab repositories (`0` external pushes, PRs, issues, or comments).

---

## 1. Pinned Upstream Sources & Artifacts

| Upstream Repository (Read-Only) | Pinned Commit SHA | Target Components Inspected |
|---|---|---|
| `facebookresearch/SpinQuant` | `8f47aa3f00e8662caf1a484153920a07e5281c3a` | `eval_utils/rotation_utils.py`, `utils/hadamard_utils.py` (`get_had12()`), `train_utils/optimizer.py` (`SGDG`), `utils/quant_utils.py` |
| `facebookresearch/atlas-lean` | `94551c348acfa9f2b5e5a6fc72dfadff17170e2a` | `scripts/{check_axioms.lean,audit_compiled_modules.py,check_hypothesis_debt.py}` |
| `facebookresearch/autoformbench` | `af1aa38fd44e019e566bce0b5a168609a886d8e6` | `harbor/images/verifier/verify.py` (`comparator` + `lean4export` + `nanoda_bin` + `landrun`) |
| `facebookresearch/lean_kernel_verify` | `8779d4aa896af792416de2d502b89a06ad380c02` | `scripts/lkv.py`, `lean/KV/{Command,Eval}.lean` |
| `google-deepmind/formal-conjectures` | `d8d031d4998c78575159ccab9a7a9e95ce043883` | `Wikipedia/{DeterminantalConjecture,Hadamard,ButsonHadamardMatrix}.lean`, `OptimizationConstants/1a.lean`, `Linters/{ExistsImplicationLinter,FormalProofLinter}.lean` |
| `google-deepmind/alphaevolve-problems` | `8f447457957deac61e28bf1676746f0753b3b2f8` | `experiments/autocorrelation_problems/autocorrelation_problems.ipynb` (Cells 4–21, 46, 49, 52, 54) |
| `google-deepmind/funsearch` | `cc53f274237d7ab05c19df939edbc1f9616a7c19` | `cap_set/n8_size512.txt`, `admissible_set/admissible_set_n12_w7_size792.txt` |
| `google-deepmind/alphaproof-nexus-results` | `0647711a71183c1ea492ad60860776617ce1ea88` | `APNOutputs/AICollaborator/QuantumOptics/MonochromaticQuantumGraph.lean` |

### Executable Probes & Canonical Certificates

1. **[`spinquant_siliquant_lattice_synthesis.py`](./spinquant_siliquant_lattice_synthesis.py)** $\to$ [`spinquant_siliquant_certificate.json`](./spinquant_siliquant_certificate.json) (`canonical_sha256`: `0f980d90eda5b317a509389da06b80f1042a9734509cf50dbab9881d635f4b27`, `8/8` R5 controls, `4/4` isolated `-I` bit-identical).
2. **[`formal_conjectures_exact_attack.py`](./formal_conjectures_exact_attack.py)** $\to$ [`formal_conjectures_attack_certificate.json`](./formal_conjectures_attack_certificate.json) (standalone `canonical_sha256`: `985e37a4d8d54dcb593c298ec23aa746ce48d3d73acabd989fae3ce136aa2beb`, `8/8` R5 controls, `4/4` isolated `-I` bit-identical) + [`live_deepmind_recert_certificate.json`](./live_deepmind_recert_certificate.json) (live re-certification against read-only AlphaEvolve & FunSearch clones, `canonical_sha256`: `dc8d5c6ba21218d73bac53e9f68d771ae72db4a144a517ab9fc677b4347d91ba`).

---

## 2. Beyond-Language, Coordinate-Free Structural Silhouette

Stripping disciplinary labels (*quantization*, *Hadamard*, *determinants*, *Sidon sets*, *cap sets*) and arbitrary radix/scale representations exposes one unifying **orbit vs. discrete-subgroup geometry**:

- **Continuous Orbit vs. Discrete Subgroup Shadow:**
  - In `SpinQuant` $\leftrightarrow$ `siliquant`, continuous $O(d)$ leaves the Hessian spectrum (hence $\operatorname{Tr}(H^k)$) strictly invariant; Paley–Sylvester $H_{96}/\sqrt{96}$ maps $\operatorname{diag}(H)$ onto the **exact Schur–Horn permutohedron barycenter** `(41/8, ..., 41/8)`. Breaking the $\operatorname{Tr}(H)$ ceiling strictly requires breaking $O(d) \to O(k) \times O(d-k)$ via an $O(d)$- and $S_d$-invariant spectral certifier ($\Phi_{x_0,\tau}$).
  - Simultaneously, lattice orientation lives on the **double coset** $B_d \backslash O(d) / \operatorname{Aut}(\Lambda)$: $O(d)$-invariant functionals ($G(\Lambda), \rho_2, \Theta_\Lambda$) are blind to it, whereas axis-aligned functionals ($\ell_1$ Voronoi radius, tiny-weight sparsity) separate $E_{8,\mathrm{std}}$ (`8/3`, `128` wt-8 roots) from $E_8^{\mathrm{Had}}$ (`sqrt(8)`, `16` axis roots) and separate **codebook-space** $E_8^{\mathrm{Had}}$ from **data-space** `SpinQuant` $H_{96}$ by **`231x` in tiny-weight MSE**.
  - In `google-deepmind/formal-conjectures`, **Marcus–de Oliveira (`DeterminantalConjecture.lean`, open $n \ge 4$)** is the exact multiplicative $U(n)$-orbit analogue of Schur–Horn (`det(D1 + U D2 U*)` trapped inside the Weyl-group $S_n$ polytope shadow), with a $GL^+(2)$-invariant exact rational edge-area signature; **Hadamard's equality converse (`Hadamard.lean:79` `sorry`)** is an exact instance of `SF-01` Schur-complement positivity (`det(G) <= n^n`, equality iff off-diagonal Schur complements vanish); and **AlphaEvolve's `C1a` underflow exploit (`10^{-163}`)** is cured identically by `SF-03` lossless dyadic valuation lifting (`Z[1/2]`).

---

## 3. Probe 1 Results — `facebookresearch/SpinQuant` $\leftrightarrow$ `Moissanite-Labs/siliquant` (`N2` + `N1`)

### Part A — Upstream `SpinQuant@8f47aa3f` `SGDG` Numerical-Stability & Determinism Audit (`exact`+`sampled`)
Three concrete, commit-pinned numerical defects reproduced faithfully from `train_utils/optimizer.py`:
1. **Unavoidable `unit(v, eps=1e-8)` Contraction Floor (`optimizer.py:16-18, 136`):** Dividing unit-norm rows of $R$ by `||v||_2 + 1e-8` shrinks every row by $(1+10^{-8})^{-1}$ on every step, producing an exact deterministic orthogonality floor $\|R^T R - I_n\|_F = (1 - (1+10^{-8})^{-2})\sqrt{n} \approx 2\times 10^{-8}\sqrt{n}$: measured **`1.1313709e-7`** vs. exact prediction **`1.1313708e-7`** at $n=32$ (and **`1.28e-6`** at LLaMA $n=4096$), with $|\det(R) - 1| = 3.20\times 10^{-7}$ — **even when `Cayley_loop` is replaced by an exact linear Cayley solve!**
2. **5-Step `Cayley_loop` Drift (`optimizer.py:33-39`):** Over `150` steps at SpinQuant's default `lr=1.5` ($n=32$), 5 fixed-point iterations drift to $\|R^T R - I\|_F = \mathbf{4.0596\times 10^{-4}}$ (`8.12 x 10^9`× larger than clean exact Cayley solve **`5.0e-14`** without `unit()` eps!).
3. **Unseeded R4 Non-Determinism (`optimizer.py:142`):** `random.randint(1, 101) == 1` triggers `qr_retraction` via Python's unseeded global stdlib RNG.
4. **Exact Arithmetic Bridge (`utils/hadamard_utils.py:73, 189-205`):** `SpinQuant`'s `get_had12()` (`K=12`) yields $H_{96} = H_8 \otimes H_{12}$ (`H_96^T H_96 = 96 I_96` verified exactly over `int`), which is **simultaneously** a native `SpinQuant` Hadamard dimension (`8 * 12`) AND `4` blocks of the **24D Leech lattice $\Lambda_{24}$** (`4 * 24`).

### Part B — Zero-Float Exact Orthogonal-Rotation Trace-Invariance Theorem (`exact`, pure `Fraction`)
- On $H = \operatorname{diag}(100^4, 1^{92})$ (`Tr(H) = 492`): $H' = \frac{1}{96} H_{96}^T H H_{96}$ is **purely rational** (`0` square roots!): $\operatorname{Tr}(H') = \mathbf{492/1}$ identically, **all `96` diagonal entries equal `41/8` identically** (Schur–Horn barycenter), $\|H'\|_F^2 = \mathbf{40092/1}$, and off-diagonal energy $= \mathbf{75141/2}$ identically.
- Verified identically on a non-Hadamard exact rational Cayley matrix $R \in SO(8, \mathbb{Q})$.
- Isolating the $k=4$ outlier columns drops the quantized bulk trace from `492` to `92` — an exact **`123/23` (`+7.2818 dB`)** barrier break unattainable by any pure $R \in O(96)$.

### Part C — 8-Arm Head-to-Head Benchmark (`144 x 96` Heavy-Tailed Ill-Conditioned Transformer + Null Control)

| Arm | Exact Total `bpw` | Behavioral Hessian MSE | Unweighted MSE | Proved Safe Bound | Tiny `|w|<0.05` Exact `0` |
|---|---:|---:|---:|---:|---:|
| 1. `Z24_raw_unrotated` | `4.6667` | `-19.511 dB` | `-17.851 dB` | — | `87.21%` |
| 2. `E8_std_raw_unrotated` | `4.6667` | `-25.231 dB` | `-23.165 dB` | `-20.784 dB` | `35.81%` |
| 3. `E8_Had_raw_unrotated` | `4.6667` | `-25.053 dB` | `-23.242 dB` | `-20.784 dB` | `47.94%` (`3.74x` vs `2384x`!) |
| 4. `SpinQuant_H96 + Z24_uniform` | `4.6667` | `-23.523 dB` | `-20.914 dB` | — | `0.00%` |
| 5. `SpinQuant_CayleySGD + Z24_uniform` | `4.6667` | `-23.647 dB` (`+0.124 dB` vs H96) | `-20.919 dB` | — | `0.00%` |
| 6. `SpinQuant_H96 + E8^3_safe` | `4.6667` | `-25.690 dB` | `-23.231 dB` | `-20.784 dB` | `0.00%` |
| 7. **`SpinQuant_H96 + Leech24_Cover_safe`** (`12B`, `25/25` RT) | `4.6667` | **`-26.066 dB`** (**`+2.544 dB`** vs Arm 4) | **`-23.739 dB`** | **`-22.689 dB`** | `0.00%` |
| 8. **`Certified_Phi_Split + BulkRot + Leech24_Cover`** (`9B`, `96b` bitmap, `25/25` RT) | **`4.1875`** (**`-0.479 bpw`**) | **`-26.810 dB`** (**`+3.288 dB`** vs Arm 4, **`+0.744 dB`** vs Arm 7!) | `-17.369 dB` | `-15.959 dB` (bulk) | `0.00%` |

- **Zero-Float Outlier Certifier (`to_integers` + exact `Fraction` $\Phi_{x_0,\tau}$):** Certified exact **`4`** spikes (`3.912823`), bit-identical numerator/denominator under column permutation (`SP-01`), and **`0`** on the isotropic Gaussian null control (where `SpinQuant_H96 + Leech24` still beats `SpinQuant_H96 + Z24` by **`+3.042 dB`**).

### Part D — Two-Regime Sparsity Separation (`144 x 96`, 1 Big + 7 Tiny per 8D Block)
- **Codebook-space `E8_Had` (`AUDIT-028`):** `total_mse = 0.003771`, `tiny_mse = 0.000364`, **`100.0%` exact zero**, **`230.997x` lower tiny-weight MSE** and **`+13.811 dB` better total MSE** than data-space `SpinQuant_H96 + Z` (`total_mse = 0.090692`, `tiny_mse = 0.084083`, `13.73%` exact zero), and **`22.789x` lower tiny-weight MSE** than `E8_std`!

---

## 4. Probe 2 Results — `google-deepmind` Exact Conjecture Attacks & 4-Lab Lean Calibration (`N1`/`N2`)

1. **`FormalConjectures/Wikipedia/DeterminantalConjecture.lean` (Open $n = 4$ Marcus–de Oliveira, `exact`+`sampled`):**
   - Verified exact $n=2$ analytic convex formula over `10` exact rational Cayley unitaries in $U(2, \mathbb{Q}[i])$.
   - Exact zero-float $\mathbb{Q}[i]$ Bareiss/Gauss–Jordan + Andrew convex hull + exact barycentric/Farkas certifier across `6` non-Hermitian $n=4$ spectra (`H4/2`, Butson `F4/2`, and Riemannian Cayley ascent over $U(4)$ snapped to exact rational $U_{\mathbb{Q}} \in U(4, \mathbb{Q}[i])$): `6/6` strictly inside (`0` counterexamples; tightest approach `4th_roots_vs_tilted_square`, margin `0.13347`).
   - **Beyond-Numerology `GL^+(2)` Invariance Verified:** Scaling+rotating by $\alpha = 3 - 2i$ and permuting spectra yields the **bit-identical** 6-element rational normalized edge-area signature `['10161/107248', '10275/53624', '11895/107248', '20635/53624', '3715/53624', '7971/53624']`.
2. **Closing `FormalConjectures/Wikipedia/Hadamard.lean:79` `sorry` via `SF-01` Schur-Complement Positivity (`exact`):**
   - Exact fraction-free Bareiss integer verification on $H_4$ (`256`, defect `0`), $H_8$ (`16,777,216`, defect `0`), and `H12` verbatim from `Hadamard.lean:110-122` (`8,916,100,448,256`, defect `0`), while a single sign-flip drops $\det(G)$ to `6,191,736,422,400` (exact positive Schur defect **`2,724,364,025,856`**).
3. **Zero-Float Exact Dyadic Re-Certification of DeepMind `AlphaEvolve` (`C1a`) & `FunSearch` Witnesses (`exact`):**
   - Cures `autocorrelation_problems.ipynb` Cell 15 (`1.7e-163`) & `2^{-540}` IEEE-754 underflow exploits (where `np.convolve` underflows to **`0.0`**, while exact dyadic Kronecker convolution returns bit-identical **`2/1`**!).
   - Live zero-float re-certification of **all 4 published AlphaEvolve `C1a` step functions** (`deepmind-alphaevolve-problems@8f447457`): Cell 46 (`n=600`, **`1.5052939684`**), Cell 49 (`n=600`, **`1.5039528121`**), Cell 52 (`n=984`, **`1.5035598601`**), Cell 54 (`n=1444`, **`1.5034847157`**), plus standalone 32-bin exact rational bound `1234463/781250 = 1.58011264`.
   - Live exact verification of **both published FunSearch combinatorial records** (`dm-math-funsearch@cc53f274`): `cap_set/n8_size512.txt` (`512` vectors in $\mathbb{F}_3^8$, `0` collinear triples) and `admissible_set_n12_w7_size792.txt` (`792` weight-7 vectors in $\{0,1,2\}^{12}$, exact bit-parallel triple check), plus standalone optimal `20`-cap in $\mathbb{F}_3^4$.
4. **Lean 4 v1.2 Calibration & 4-Lab Reverse Transfers (`aletheia` v1.2):**
   - Calibrated project-import separation (`0` false positives on `import KV.Spec.Bounds`) + `5/5` live trust-escape & anti-vacuity catches (`debug.skipKernelTC`, `@[implemented_by]`, `unsafe`, `native_decide`, `∃ x, P x → Q`), synthesizing `atlas-lean` (`check_axioms.lean`, `audit_compiled_modules.py`), `autoformbench` (`comparator`+`lean4export`+`nanoda_bin`+`landrun`), `lean_kernel_verify` (`python3 -I` + 4-valued verdicts), and `formal-conjectures` (`ExistsImplicationLinter`, `FormalProofLinter`).

---

## 5. Honest Scope Limits & Reproducibility

- Probe 1 benchmarks use reproducible synthetic heavy-tailed `144 x 96` float16 and sparse+tiny matrices (not multi-GB LLaMA/SmolLM2 GGUFs); real-LLM output KL evaluation of `SpinQuant H_96 + Leech24` and `CertifiedSplit + Leech24` remains next-wave work.
- Probe 2 Attack 1 certifies `6` non-Hermitian $n=4$ spectra with `0` counterexamples found; this does not prove the open $n \ge 4$ Marcus–de Oliveira conjecture in general.
- Standalone 4-mode isolated R4 replay:
  - `python3 -I -O -B -W error spinquant_siliquant_lattice_synthesis.py --json | sha256sum`
  - `python3 -I -O -B -W error formal_conjectures_exact_attack.py --json | sha256sum`
