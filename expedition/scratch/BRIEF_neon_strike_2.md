# Brief: `neon-strike-2` — Wave-33 `STRIKE-2`: $\mathbb{Q}(i)$ Kähler–Schur SOS, Universal Integer `CholeskyDD` & Gate-5 `PTKrein`

You are a `gemini-4-neon-xhigh` formal-math proving agent on the **Cave Expedition & Continuum Revival** swarm.
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (bounded slice) if needed for exact hygiene rules.

## Mission
Build a 100% clean-room, **pure-`Init` Lean `4.36.0`** formalization (`[propext, Quot.sound]` ONLY — zero Mathlib, zero `Classical.choice`, zero `sorry`, zero `native_decide`) plus a zero-shared-code exact-$\mathbb{Q}(i)$ Python oracle & R5 must-fail suite in:
`$HOME/Projects/expedition/track-s245-kahler-schur-ptkrein/`

## Reference Anchors (Read Targeted Slices Only; Keep Context <350K)
- `$HOME/Projects/expedition/scratch/NEON_GRAND_SYNTHESIS_CONTINUUM_WEAVE.md` (`STRIKE-2` L187–228, `§6` Prior-Art L402–415)
- `$HOME/Projects/expedition/scratch/NEON_ANALYSIS_3A_0THERNES_ALGEBRA_SPECTRAL.md` (`monodromia` PT-metric / EP2 findings)
- `$HOME/Projects/expedition/scratch/NEON_ANALYSIS_4_TEORTH_TSOTCHKE.md` (`tsotchke/moonlab` QGT findings)
- `$HOME/.cache/f0-continuum-mirror/continuum/studies/exact-bareiss-diagdom-psd/` and `schur-omitted-gauge-invariance/` (exact `leanprover/lean4:v4.36.0` toolchain & style!)
- READ-ONLY prior-art checks ONLY (ZERO copying!): `$HOME/.cache/tsotchke-mirror/moonlab/` (`qgt.c`, `qgtn.c`, `diffgeo.c`) and `$HOME/.cache/0thernes-mirror/monodromia/`.

## Core Mathematical Theorems to Prove (Pure-`Init` Lean `4.36.0` + Exact-$\mathbb{Q}(i)$ Oracle)
1. **Part A: Cleared-Denominator $\mathbb{Z}[i]$ / $\mathbb{Q}(i)$ Hermitian Kähler–Schur Sum-of-Squares & Dark-Mode Berry-Leakage Associator:**
   - Define exact Gaussian integers `GaussInt` ($\mathbb{Z}[i]$) and Hermitian forms over $\mathbb{Z}[i]$ / $\mathbb{Q}(i)$ cleanly in pure-`Init` Lean `4.36.0`.
   - Prove the **Hermitian Kähler–Schur Congruence & PSD Persistence Identity**: for a block Hermitian matrix $G = \begin{pmatrix} A & B \\ B^* & D \end{pmatrix}$ over $\mathbb{Z}[i]$ (both invertible $D$ via exact adjugate/cleared-denominator Schur complement $(\det D) A - B \operatorname{adj}(D) B^*$ AND singular range-included $D$ via kernel-orthogonal / Moore–Penrose generalized Schur complement!), show:
     - Hermitian PSD ($v^* G v \ge 0$) splits cleanly into real symmetric Fisher–Rao metric $g = \operatorname{Re} G$ and skew-symmetric Berry curvature $\Omega = 2 \operatorname{Im} G$ obeying the exact Cauchy–Schwarz / Kähler uncertainty bound $\det g \ge \frac{1}{4}(\operatorname{Pf}\Omega)^2$ (for 2D parameter manifold: $g_{11} g_{22} - g_{12}^2 \ge \frac{1}{4} \Omega_{12}^2$, strictly strengthened when tracing out dark modes!).
     - **Dark-Mode Berry-Leakage Associator:** Tracing/Schur-complementing out hidden modes $H$ produces an exact nonnegative Hermitian correction $B D^\dagger B^* \succeq 0$ whose real part accounts for Fisher information lost to hidden modes and whose imaginary part accounts for non-Abelian / dark-mode Berry-curvature leakage!
   - **Law-4 Prior-Art Discipline:** Explicitly check and document Yongge Tian (2004–2010) generalized Moore–Penrose Schur-complement inertia/rank formulas and Anderson–Trapp shorted operator literature so our novelty tags (`N0`/`N1`/`N2`) are completely honest!
2. **Part B: Universal Arbitrary-$n$ Integer Bareiss–Cholesky / Diagonally-Dominant PSD Certificate (`CholeskyDD`):**
   - Generalize fixed-dimension PSD checkers to arbitrary dimension $n \in \mathbb{N}$ in pure-`Init` Lean `4.36.0`!
   - Prove the exact algebraic certificate soundness theorem: if an $n \times n$ symmetric $\mathbb{Z}$-matrix $M$ (or Hermitian $\mathbb{Z}[i]$-matrix) admits an integer scaled-Cholesky decomposition $d \cdot M = L D L^*$ with $d > 0$ and diagonal $D_k \ge 0$ (or $d \cdot M = L D L^* + R$ where $R$ is strictly diagonally dominant with nonnegative real diagonal!), then $\forall x, x^* M x \ge 0$!
3. **Part C: Gate-5 `PTKrein` Functor (PT-Symmetric Dark Modes vs. EP2 Jordan Degeneracy):**
   - Prove cleanly in pure-`Init` Lean `4.36.0` (over $\mathbb{Z}$ / $\mathbb{Z}[i]$):
     - Given an involutive metric $\eta$ ($\eta^2 = I$, $\eta^* = \eta$) and an $\eta$-pseudo-Hermitian operator $H$ ($\eta H = H^* \eta$), the Krein inner product $\langle u, v \rangle_\eta = u^* \eta v$ is conserved by $H$ ($\langle H u, v \rangle_\eta = \langle u, H v \rangle_\eta$), real-eigenvalue distinct eigenstates are $\eta$-orthogonal, and **broken-PT / non-real conjugate pairs** have strictly zero $\eta$-norm ($\langle v, v \rangle_\eta = 0$).
     - **EP2 Jordan Obstruction Theorem:** At an exceptional point (EP2) where $H = \lambda I + N$ with $N \ne 0$, $N^2 = 0$, $\eta N = N^* \eta$, every eigenvector $v \in \operatorname{im}(N)$ is **strictly $\eta$-null** ($\langle v, v \rangle_\eta = 0$) and has **non-zero Jordan cross-pairing** $\langle v, w \rangle_\eta \ne 0$ with the generalized eigenvector $(H - \lambda I)w = v$ — yielding a clean algebraic invariant separating PT-symmetric Krein dark modes ($\langle v, v \rangle_\eta \ne 0$) from EP2 Jordan collapse ($\langle v, v \rangle_\eta = 0$)!

## Live Compilation & Hygiene (No External Audits / No PR Push)
- Run `lake build` and live `lean` on `VerifyAxioms.lean` (`#print axioms` on EVERY exported theorem $\to$ ONLY `[propext, Quot.sound]`, `0` `sorryAx`, `0` `Classical.choice`, `0` `native_decide`).
- Write zero-shared-code exact-$\mathbb{Q}(i)$ Python verifier `verify_strike2.py` (`3x -I` clean, `0` bare `assert`s, domain-valid R5 must-fail controls).
- Write `$HOME/Projects/expedition/track-s245-kahler-schur-ptkrein/STRIKE2_RECEIPT.md` (ZERO raw unix home paths, ZERO model/vendor names).
- End your final turn by calling `post_message` (`<=8` lines / `<=1,500 B`, `[done]`) AND `swarm_wait` in the SAME final turn!
