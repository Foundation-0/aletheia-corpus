# Pure-Math Representation Theory, Chirality & Homological Equivalence Study (`OPUS-73`, `LPI-446`) — Singularity-Free $\operatorname{Spin}(3)$ Polynomial Irreps, $SO(3)$-vs-$O(3)$ Chirality Invariants & Exact $\mathbb{F}_2$ CSS Chain Homology

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nvidia_orgs/opus73_spin3_chirality_homology`
Execution mode: **STRICTLY CPU-ONLY PURE MATHEMATICS** (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `--jobs 2`). Pure algebraic representation theory, Lie geometry, and homological algebra (`H4`-clean; ZERO ML/RL/inference/training).
Clean-room rule: 100% original mathematical derivation and clean-room exact-arithmetic implementation.

## Mathematical Motivation & Public Literature Context
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nvidia_orgs/LPI446_NVIDIA_PORTAL_MAP.md` (Section 3 Strikes 4, 5, 6) for exact references to three concrete mathematical obstructions surfaced in open scientific software:
1. **Identity-Singularity Obstruction on $SO(3)$ (`NVIDIA/cuEquivariance` issue `#319`):** Axis-angle / $\arccos$-based charts on $SO(3)$ suffer a removable $0/0$ derivative singularity at the identity rotation $R = I$ (producing `NaN` derivatives in symbolic/automatic differentiation).
2. **Enantiomer Parity Obstruction under $SO(3)$ vs. $O(3)$ Averaging (`NVIDIA-BioNeMo/avgflow`):** Group averaging over $SO(3)$ preserves chirality, whereas averaging over $O(3)$ annihilates pseudoscalars; characterizing the exact minimal polynomial/harmonic invariants separating mirror-image point configurations (enantiomers) under $SO(3)$ vs. $O(3) = SO(3) \times \mathbb{Z}_2$ requires explicit parity-graded representation theory.
3. **Exact $\mathbb{F}_2$ Homological Equivalence of CSS Surface and Color Codes (`NVIDIA/Ising-Decoding` × `[REDACTED_SECRET:private_org_ref]` `coding-homology-bounds/Chain.lean`):** Verifying whether two Pauli error chains $e_1, e_2 \in \mathbb{F}_2^n$ with identical syndrome lie in the same homology class $[e_1 - e_2] = 0 \in H_1(C_\bullet; \mathbb{F}_2) = \ker(\partial_1) / \operatorname{im}(\partial_2)$ admits an exact algebraic characterization via canonical row-echelon/logical-dual pairings over $\mathbb{F}_2$, independent of floating-point approximations.

## Three Concrete Pure-Math Structural Targets (100% Zero-Float Exact Arithmetic!)

### Pillar 1 — Globally Smooth Polynomial Wigner $D^\ell$ Matrices on $\operatorname{Spin}(3) \cong S^3$ (Resolving the $R = I$ Singularity Obstruction)
1. **Exact Homogeneous Polynomial Representation (`int`/`Fraction` exact oracle):**
   - Construct the exact degree-$2\ell$ homogeneous polynomial representations $D^\ell(q)$ for $\ell \in \{0, 1, 2, 3, 4\}$ directly in quaternion coordinates $q = (w, x, y, z) \in S^3 \subset \mathbb{R}^4$ (via the $\operatorname{SU}(2) \to SO(3)$ double cover on symmetric powers $\operatorname{Sym}^{2\ell}(\mathbb{C}^2)$ and real spherical-harmonic basis change!).
   - Prove AND verify by exact rational/Gaussian-rational symbolic differentiation that:
     - Every entry of $D^\ell(q)$ and its exact Jacobian $\partial D^\ell / \partial q_\mu$ is a **global polynomial on $\mathbb{R}^4$** with ZERO denominators, ZERO square roots in the coordinates, and exact finite, nonzero Lie-algebra derivatives at the identity $q = (1, 0, 0, 0)$ (matching the exact $\mathfrak{so}(3)$ infinitesimal generators $J_x, J_y, J_z$!).
     - Contrast explicitly with the axis-angle / Rodrigues / $\arccos((\operatorname{tr} R - 1)/2)$ chart: prove the exact algebraic order of the derivative blowup at $R = I$ AND give the exact rational Taylor/Padé singularity-free differential map on $SO(3)$ vs. the globally polynomial lift to $S^3$!
     - Verify exact group homomorphism $D^\ell(q_1 q_2) = D^\ell(q_1) D^\ell(q_2)$, exact orthogonality $D^\ell(q)^\top D^\ell(q) = \|q\|^{4\ell} I_{2\ell+1}$, and exact **Clebsch–Gordan equivariance** $C^{(\ell_1,\ell_2 \to L)} (D^{\ell_1}(q) \otimes D^{\ell_2}(q)) = D^L(q) C^{(\ell_1,\ell_2 \to L)}$ in exact rational / algebraic arithmetic (using squared/scaled integer Clebsch–Gordan coefficients — ZERO floats!) across rational Pythagorean/Hurwitz points on $S^3$!

### Pillar 2 — Exact $SO(3)$ vs. $O(3)$ Chirality Separation & Parity-Graded Harmonic Invariants
1. **Exact Chirality Invariant & Obstruction Theorems:**
   - Prove in exact rational arithmetic on explicit 3D chiral point clouds (irregular tetrahedra and 4–6 atom chiral templates with exact integer coordinates and their exact mirror images $x \mapsto -x$):
     - Every $O(3)$-invariant scalar (all pairwise distance polynomials, all even-parity contractions of spherical harmonics $Y_\ell^m$) takes **identical values** on any configuration $X$ and its mirror $-X$ (exact algebraic obstruction!).
     - Every $SO(3)$-invariant **pseudoscalar** (parity $\pi = -1$: e.g., scalar triple product $\det[v_1, v_2, v_3]$ and odd-parity Clebsch–Gordan contractions of spherical harmonics with $\ell_1 + \ell_2 + \ell_3$ odd — specifically verify the minimal degree $(\ell_1, \ell_2, \ell_3) = (1, 1, 1)$ and $(1, 2, 2)$ / $(2, 2, 3)$ parity-odd contractions!) flips sign identically under $X \mapsto -X$, separating mirror-image enantiomers with exact rational margin while remaining **strictly invariant** under all rational rotations $R \in SO(3, \mathbb{Q})$!
     - Prove exact **minimal degree sharpness**: exhibit explicit chiral symmetric configurations where $(\ell_1, \ell_2, \ell_3) = (1, 1, 1)$ vanishes identically (e.g., inversion-asymmetric chiral clusters whose dipole moment vanishes!), proving higher-degree odd-parity harmonics (`L >= 2`, e.g. `(2, 2, 3)` or `(1, 2, 2)` / `(2, 3, 4)`) are strictly necessary!

### Pillar 3 — Exact $\mathbb{F}_2$ Chain-Complex Homological Equivalence for Surface & Color CSS Codes
1. **Exact $\mathbb{F}_2$ Homological Algebra Oracle (`int` bitmasks ONLY):**
   - Construct explicit exact families of **rotated planar surface codes** ($d = 3, 5, 7$) AND **2D triangular color codes** ($[[7,1,3]]$ Steane code and $[[19,1,5]]$ hexagonal color code!) as exact $\mathbb{F}_2$ chain complexes $C_2 \xrightarrow{\partial_2} C_1 \xrightarrow{\partial_1} C_0$ with $\partial_1 \partial_2 = 0$ (CSS orthogonality $H_X H_Z^\top = 0 \pmod 2$).
   - Prove and verify by exact $\mathbb{F}_2$ Gaussian elimination:
     - Exact homology dimension $k = \dim_{\mathbb{F}_2} H_1 = n - \operatorname{rank}(H_X) - \operatorname{rank}(H_Z)$, exact canonical symplectic logical basis $(L_X, L_Z)$ satisfying $H_Z L_X^\top = 0$, $H_X L_Z^\top = 0$, and $L_X L_Z^\top = I_k \pmod 2$.
     - Exact **Homological Equivalence Theorem**: for any two error chains $e_1, e_2 \in \mathbb{F}_2^n$ with identical syndrome $H_Z e_1 = H_Z e_2$, we have $[e_1 - e_2] = 0 \in H_1$ if and only if $L_Z (e_1 \oplus e_2) = 0 \pmod 2$ AND $e_1 \oplus e_2 \in \operatorname{rowspan}_{\mathbb{F}_2}(H_X)$ — proving BOTH algebraic directions (logical-pairing criterion AND explicit stabilizer witness certificate $c$ with $c H_X = e_1 \oplus e_2$!) match 100% identically across exhaustive / structured error test suites for BOTH surface codes ($d=3,5,7$) and color codes ($[[7,1,3]]$, $[[19,1,5]]$) — plus explicit color-code **restriction/unfolding homomorphism** relating $[[7,1,3]]$ / $[[19,1,5]]$ to coupled surface codes!

## Mandatory R4 Clean-Room Verification Bundle
Inside `opus73_spin3_chirality_homology/`:
1. `MANUSCRIPT.md` — clean-room mathematical manuscript (ZERO host paths, ZERO internal IDs, ZERO model/vendor/CLI names, ZERO em/en dashes, honest Law-4 novelty tags `N0`/`N1_prov`/`N2_prov`, honest sharpness/refutation ledger).
2. `STUDY_REPORT.md` — concise theorem table, exact invariants, and reproduction guide (same clean-room rules!).
3. `spin3_chirality_homology_certificates.json` — exact integer/rational witnesses, polynomial coefficients, enantiomer templates, and CSS chain-complex matrices/logical bases (ZERO floats!).
4. `verify_spin3_homology.py` — **100% zero-float** (`int`, `fractions.Fraction`, `math.gcd`, `math.isqrt` ONLY — ZERO `float()`, ZERO `numpy`, ZERO `scipy`, ZERO bare `assert`s!), independently verifying EVERY theorem across Pillars 1–3 and every key printed number in `MANUSCRIPT.md` & `STUDY_REPORT.md`!
5. `mutate_spin3_homology.py` — `>= 80` targeted perturbations (`100%` rejected, `0` survivors, `0` misattributions, `0` exception-only, `--jobs 2` support).
6. `run_r4.py` — deterministic R4 runner (`--write --jobs 2` & `--check --jobs 2`) verifying 3 Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`), 100% perturbation rejection, AST hygiene, CLI usage tests, clean-room scan, `R4_RECEIPT.json`, `SHA256SUMS.txt`, and `PYCACHE=0`.

## Final Verification Before Receipt
1. Run `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --write --jobs 2` and `--check --jobs 2`.
2. Run `sha256sum -c SHA256SUMS.txt` (`100% OK`) and confirm `PYCACHE=0`.
3. Delete any `/tmp` scratch files.
4. Write `OPUS73_RECEIPT.md` AFTER final `--write` with verbatim `SHA256SUMS.txt`, exact `run_r4.py --check --jobs 2` output, itemized theorems (`N0`/`N1_prov`/`N2_prov`), and honest limits/obstructions.
