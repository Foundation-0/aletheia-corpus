# Task: Exact-Q[i] Scattering Passivity Cliffs, Exceptional-Point Branch Singularities & Photonic MZI DAC Quantization (`aska-physical/works`)

You are executing an autonomous, CPU-only (`< 150 MiB` RAM, zero GPU, zero Lean `lake build`) exact-operator mathematical-physics strike for **`aska-physical/works`** (orthogonal photonics / microwave / superconducting multi-port pillar — strictly disjoint from PRs `#44` and `#45`!).

## Mandatory Constraints
1. **Strict Hygiene & `apros` Writing Gate:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing ANY prose (`README.md`, report, PR body). Author git commits as `Ahraz Arifuddin <shahid@askaconsult.com>`. Zero internal IDs (`M2ML-*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `CS-*`, `K-*`, `AUDIT-*`, `TANGENTIAL-*`, `P538`, `#45xx`), zero host paths (`[REDACTED_SECRET:unix_home_path]`), zero secrets, zero AI/model/vendor names, zero `Co-Authored-By` trailers in any committed file or PR body.
2. **Resource Caps:** CPU-only Python (`< 150 MiB` RAM), `GPU_RUNS=0`, `LAKE_BUILDS=0`, `SPEND_USD=0`, `THIRD_PARTY_PRS=0`, `WEIGHTS=0`. Clone `https://github.com/aska-physical/works.git` into `$HOME/.cache/aletheia-work/works-photonic-passivity-ep`, inspect existing structure (`gh pr view 44 --repo aska-physical/works --json files` and `gh pr view 45 ...` so ZERO overlap!), branch `feat/photonic-passivity-ep-dac`, push & open PR on `aska-physical/works`, verify CI, then `rm -rf` the clone (`CLEANUP_OK=YES`).
3. **Verification Gate:** Zero bare `assert` statements in all Python scripts/tests (use explicit `if not ...: raise RuntimeError(...)`). Verify EVERY Python script under all 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`. Run `$HOME/.local/bin/aletheia audit-check <pr_subdir> --safety-scan` and verify `PASS` (`0` findings).

## Local Context to Inspect First (Read-Only)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tangential_phys_wilkinson_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tangential02_ncs_jordan_receipt.txt`

## Scientific Objectives (Exact-Q / Q[i] Theorems, Honest Counterexamples & Multi-Seed CPU Ablations)
Strip quantized multi-port scattering networks, PT-symmetric coupled cavities, and universal photonic Mach–Zehnder interferometer (MZI) meshes to exact $\mathbb{Q}/\mathbb{Q}[i]$ linear-algebraic and spectral operators:

1. **Exact-$\mathbb{Q}[i]$ Cayley Passivity Domain Cliff (Quantizing Admittance $\tilde Y$ vs Scattering $S$):**
   - For any passive linear multi-port network with normalized admittance $\tilde Y$ ($\operatorname{Re} \tilde Y = \frac{1}{2}(\tilde Y + \tilde Y^\dagger) \succeq 0$) and Cayley scattering matrix $S = (I - \tilde Y)(I + \tilde Y)^{-1}$:
     - Certify the exact algebraic identity in Gaussian rationals $\mathbb{Q}[i]$:
       $$I - S^\dagger S = 2 (I + \tilde Y^\dagger)^{-1}(\tilde Y + \tilde Y^\dagger)(I + \tilde Y)^{-1}.$$
     - Prove & certify via exact-$\mathbb{Q}[i]$ witnesses why **quantizing directly in the $S$-matrix domain** (`INT4`/`INT8`/`FP16`/`FP4`) routinely violates passivity ($\lambda_{\min}(I - \hat S^\dagger \hat S) < 0$, spurious active gain $> 1$!) near the lossless boundary $|\lambda(S)| = 1$, whereas **quantizing the symmetric/Hermitian passive admittance $\tilde Y$ with $\operatorname{Re} \hat Y \succeq 0$ (or Cholesky/PSD-guarded $\operatorname{Re} \hat Y$)** guarantees exact passivity $I - \hat S^\dagger \hat S \succeq 0$ unconditionally via the Cayley map!
     - **Honest Counterexample / Tradeoff:** Construct an explicit exact-$\mathbb{Q}[i]$ pole-adjacent witness ($\tilde Y \to -I$ or near-open-circuit high impedance $\|\tilde Y\| \gg 1$) where admittance-domain quantization suffers severe dynamic-range / rounding distortion in $S$ compared to projected scattering-domain quantization — proving the exact domain-selection boundary!

2. **Exact Exceptional-Point (EP) $O(\varepsilon^{1/n})$ Quantization Branch-Point Cliff in PT-Symmetric Coupled Resonators:**
   - For $2\times 2$ PT-symmetric coupled waveguides/resonators $H(\gamma, \kappa) = \begin{pmatrix} i\gamma & \kappa \\ \kappa & -i\gamma \end{pmatrix}$ (and $3\times 3$ third-order EP3 generalization):
     - At the exact Exceptional Point $\gamma = \kappa$ (defective Jordan block!), prove exact-$\mathbb{Q}[i]$ square-root eigenvalue splitting $\Delta \lambda = \pm \sqrt{2 \kappa \varepsilon - \varepsilon^2}$ under DAC coupling/detuning quantization $\varepsilon$ — giving $O(\varepsilon^{1/2})$ splitting at EP2 and $O(\varepsilon^{1/3})$ splitting at EP3 vs $O(\varepsilon)$ at Hermitian diabolic points!
     - Quantify exact finite-bit DAC (`4, 6, 8, 10, 12` bits) phase-transition flips across the PT-broken / PT-unbroken boundary $\gamma = \kappa$ AND exact non-normal power-overshoot transients $\|e^{-iHt}\|_2^2$!

3. **Reck vs Clements Photonic MZI Mesh DAC Quantization Accumulation (`>= 24` CPU Seeds + Matched Haar Nulls, `< 150 MiB` RAM):**
   - For $N \in \{4, 8, 16\}$ universal unitary meshes built from $2\times 2$ MZI blocks $T(\theta, \phi)$ driven by $b$-bit phase DACs ($b \in \{4, 6, 8, 10\}$):
     - Prove exact first-order unitary Frobenius error decomposition & exact coherent vs incoherent accumulation bounds across optical depth ($2N-3$ Reck vs $N$ Clements), AND test exact Pythagorean rational phase witnesses!
     - Across `>= 24` deterministic seeds + matched Haar-random unitary targets, compare Reck vs Clements under (a) uniform DAC phase quantization, (b) deterministic/systematic thermal crosstalk bias (coherent error amplification!), and (c) randomized phase-offset dithering. Report exact Frobenius/infidelity statistics and honest regimes where Clements vs Reck behaves identically (e.g., purely i.i.d. isotropic phase noise depending only on total MZI count $N(N-1)/2$, vs spatially correlated / loss-imbalanced propagation where optical depth $N$ vs $2N-3$ separates them sharply!).

4. **Mandatory Recursive "Why?" Peeling to Physical Bedrock & Unlock Horizon:**
   - Include a dedicated section in `ANALYSIS.md` peeling *"Why?"* down to mathematical/physical bedrock (unitarity/passivity boundary curvature on the Siegel disk $\|S\|_2 \le 1$, Puiseux branch-point geometry of defective Jordan blocks $\Delta\lambda \sim \varepsilon^{1/n}$, and coherent vs incoherent path-length scaling in layered unitary factorizations), explicitly including `BEDROCK_MARKER: YES`.

## Repository Packaging & Shipping (`aska-physical/works`)
1. Inspect `aska-physical/works` layout and create a clean disjoint subdirectory (zero overlap with `#44` and `#45`) on branch `feat/photonic-passivity-ep-dac`.
2. Include `README.md` (`apros` voice, honest `N0`/`N1` tags), `ANALYSIS.md` (`BEDROCK_MARKER: YES`), exact-$\mathbb{Q}/\mathbb{Q}[i]$ + multi-seed ablation verifier script(s), and compact deterministic JSON summary (`WEIGHTS=0`).
3. Verify `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s) and `$HOME/.local/bin/aletheia audit-check <dir> --safety-scan` (`PASS`, `0` findings).
4. Commit (`Ahraz Arifuddin <shahid@askaconsult.com>`), push, open PR on `aska-physical/works` via `gh pr create --body-file - <<'EOF'` (`apros` voice), check CI status, and `rm -rf $HOME/.cache/aletheia-work/works-photonic-passivity-ep` (`CLEANUP_OK=YES`).

## Compact Receipt (Mandatory)
Write a concise `<=25` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tangential03_photonic_passivity_ep_receipt.txt` containing:
- `PR_URL`, `BRANCH`, `COMMIT_SHA`, `CI_STATUS`, `DISJOINT_FROM_PR44_45=YES`
- Exact $\mathbb{Q}[i]$ Cayley passivity witness & pole-adjacent counterexample, EP2/EP3 $O(\varepsilon^{1/2})/O(\varepsilon^{1/3})$ numbers, and 24-seed Reck vs Clements DAC/crosstalk/loss numbers
- `VERIFY_3X_I=PASS`, `AUDIT_CHECK=PASS`, `SAFETY_SCAN=PASS (0 findings)`, `BEDROCK_MARKER=YES`, `THIRD_PARTY_PRS=0`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `CLEANUP_OK=YES`
