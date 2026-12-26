# Multi-Architecture Ping-Pong — Stage `S0_FORK_MISTRAL_TOOLING` (Blinded Fork A: Live Tooling Spherical-Imprint Cancellation Ablation & Recursive SOP-27 Peel)

## Workspace
- Shared workdir (put helper scripts/experiments in `work/`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi189_anti_holosphere`
- Target PR staging repo (only final formalizer/stager writes/commits here): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_anti_holospheric_cancellation`
- Target branch: `feat/anti-holospheric-cancellation-and-bedrock-dichotomy`
- **MANDATORY OUTPUT FILE:** Write your complete structured memo to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi189_anti_holosphere/STAGE_S0_FORK_MISTRAL_TOOLING.md`!

## Visible Prior Stage Outputs
(Blinded first stage — read only the Problem Specification and referenced repo artifacts; do NOT read sibling blinded outputs.)

## Problem Specification
# Specification: Anti-Holospheric Inverse/Cancellation Experiment & Full Recursive SOP-27 Bedrock Peel (`LPI-189` / `SOP-26`)

## PI Hypothesis & Oversight Mandate
1. **Hypothesis (`LPI-189`):** If repeated convergence onto holospheric geometries ($S^{d-1}$, unit-norm Fisher–Rao/Jordan–von Neumann projections, $\hat u = u/\|u\|_2$, $G = \hat X \hat X^\top$, Cayley $SO(d)/SU(2)$ compactifications, CAT(0) circumcenters) is partially or wholly an artifact of **(a) information geometry** and/or **(b) our own tooling imprints**, then applying the **explicit inverse / cancellation operation** must strip away synthetic holospheric bias and reveal the **pure, untainted original form** underneath — while sharply isolating any **non-cancellable irreducible residue** where cancellation algebraically or topologically fails.
2. **Oversight Root Cause (`SOP-26`):** The prior questioning run (`scratch/SOP27_WHY_HOLOSPHERIC_GEOMETRIES.md`, `LPI-188`) was a 40-line 1-pass prose answer that labeled Layer 5 `"T1–T4 False-Bedrock Sieve"` without executing:
   - explicit per-wall `§3.4` `T1–T4` False-Bedrock Sieve tests (`T1` prototype/tooling split, `T2` basis/metric swap, `T3` dual/quotient/inversion flip, `T4` true bedrock certificate or `FALSE_BEDROCK_SUSPECT` tag),
   - `§9` `tools/sop27_generative_gate.py` (`G1..G8`),
   - `§10` Gestalt-First Puzzle-Artwork Recursive Fold (`Q1` attractor, `Q2` erasure boundary, `Q3` dual pistons & collision line),
   - multi-family adversarial self-peeling of our own prior 6-layer synthesis.

## Target Modules & Artifacts Under Audit
- **Prior Peel (to be recursively self-peeled as `FALSE_BEDROCK_SUSPECT`):**
  - `scratch/SOP27_WHY_HOLOSPHERIC_GEOMETRIES.md`
  - `scratch/RECEIPT_LPI188_HOLOSPHERIC_WALLS.md`
- **Tooling Pipeline Under Spherical-Imprint Cancellation Audit:**
  - `tools/caelis_interpose.py`
  - `tools/epistemic_rag_graph.py`
  - `tools/epistemic_rag_spectral_rerank.py`
  - `tools/epistemic_web_indexer.py`
  - `tools/portal_ingest_interpose.py`
  - `tools/braid_matcher.py`
- **Mathematical Pillars Under Exact Inverse/Cancellation Testing:**
  1. **Information Geometry (`Fisher–Rao` on $S^{n-1}_+$):** Inverse $\Phi_{\mathrm{FR}}^{-1}(x) = (x_1^2,\dots,x_n^2)$ mapping $S^{n-1}_+ \to \Delta^{n-1}$ + Amari dually-flat $(\theta,\eta)$ Bregman/KL connections ($R^{(+1)}=R^{(-1)}=0$) vs symmetric Riemannian Fisher curvature $+1/4$ vs $\ell_1$ total variation.
  2. **Cayley / Stereographic Compactification (`HoloSphere` $SU(2)\cong S^3$, `P538` $\mathbb{Q}[i]$ unitary scattering $S=(\tilde Z-I)(\tilde Z+I)^{-1}$, `NeDO` $SO(3)$):** Inverse Cayley $C^{-1}(U) = (I-U)(I+U)^{-1}$ mapping $SO(d)\setminus\{\det(I+U)=0\} \to \mathfrak{so}(d)$ and passive scattering $S \mapsto \tilde Y = (I-S)(I+S)^{-1}$ ($\tilde Y + \tilde Y^\dagger \succeq 0$). Test exact cancellation on the nonsingular/acute locus vs **exact algebraic blow-up at the antipodal pole $\det(I+U)=0$**!
  3. **Conic De-Normalization & Non-$L^2$ Stripping (`abc-lean` Strassen+Cantor, `math0#282` $\Phi_4$ CRT, `math0#284` Strong BSD covolume, `point-charges#26`):** Strip $\hat u = u/\|u\|_2$ and $L^2$/CAT(0) symmetrization; pass to raw preordered cones (Strassen `rel_of_forall_lt`), non-Archimedean ultrametric trees ($|x+y|_p \le \max(|x|_p,|y|_p)$), discrete $\mathbb{Z}$-covolumes, CRT product rings, and homogeneous inverse-square ratios $q_k/r_k^3 = \kappa\mu_k$.

## Falsifiable Kill Gates (Preregistered)
- **KG-TOOL (Tooling Imprint Cancellation):** Run a deterministic exact-$\mathbb{Z}/\mathbb{Q}$ counterfactual benchmark (`work/verify_tooling_imprint_cancellation.py`, 0 floats, 0 bare asserts) on $\ge 20$ balanced queries (10 non-spherical discrete/combinatorial/arithmetic + 10 geometric/physical) comparing unmodified tooling vs cancelled tooling (stripping hardcoded `cayley_su2_unitary` / `holosphere` / `lattice_sphere_packing` hub tags, stripping $S^{d-1}$ Cayley projection, replacing $L^2$/cosine/spectral rerank with exact $\ell_1$/Jaccard/rank-order). Report exact rational drop $\Delta_{\mathrm{holo}}$ in holospheric top-$k$ retrieval on non-spherical queries vs geometric queries.
- **KG-MATH (Exact Mathematical Inverse-Cancellation Dichotomy):** Prove in Pure-`Init` Lean `4.36.0` (0 Mathlib, 0 `sorry`, 0 custom axioms, `lake build --wfail`, `leanchecker -v` + `--fresh` `RC=0`) AND verify in exact-$\mathbb{Z}/\mathbb{Q}$ Python (`work/verify_inverse_cancellation_exact.py`, 0 floats, 0 bare asserts, `3x R4`) ALL THREE:
  1. **Exact Cancellation Bijection & Pole Wall:** Rational Cayley/inverse-Cayley on $S^1/\mathbb{Q}[i]$ and $SO(2)/SO(3)$ cancels spherical/unitary curvature to flat $\mathbb{Q}$ / $\mathfrak{so}(d)$ / passive half-plane $\mathrm{Re}(z)\ge 0$ everywhere away from the antipodal pole ($u = -1$ / $\det(I+U) = 0$), and fails **iff** the antipodal pole is hit;
  2. **Exact Fisher–Rao De-Squaring Cancellation:** $\Phi_{\mathrm{FR}}^{-1}(x) = x^2$ cancels the positive spherical orthant $S^{n-1}_+$ identically onto the flat affine simplex $\Delta^{n-1}$ (preserving affine flatness / zero dual-connection curvature);
  3. **Pure Untainted Original Form vs Irreducible Residue:** Ordered-cone Strassen separation (`rel_of_forall_lt`) and ultrametric strong triangle inequality require ZERO inner product and ZERO sphere (cancelling $L^2$ completely), whereas antipodal pole wrapping ($\det(I+U)=0$), $L^2$ parallelogram identity (Jordan–von Neumann), and symmetric second-cumulant quadratic variance persist as exact, tagged non-cancellable residues.
- **KG-GATE (`SOP-27` `G1..G8`):** The final multi-family recursive bedrock treatise MUST pass `python3 -I -B tools/sop27_generative_gate.py` with `VERDICT=PASS` across ALL gates `G1..G8` (`>=10` exact `file:line` citations, per-wall `T1–T4`, Gestalt `Q1–Q3`, self-peel of `LPI-188`, and `>=2` independent model families).


## Stage `S0_FORK_MISTRAL_TOOLING` Instructions (Blinded Fork A: Live Tooling Spherical-Imprint Cancellation Ablation & Recursive SOP-27 Peel)
Work BLINDED and independently on Part I of SPEC_lpi189_anti_holosphere.md. 1) Audit ALL SIX actual tooling files in [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/: caelis_interpose.py, epistemic_rag_graph.py, epistemic_rag_spectral_rerank.py, epistemic_web_indexer.py, portal_ingest_interpose.py, braid_matcher.py — extract >=12 exact file:line citations of every hardcoded spherical/Cayley/holosphere/L2-cosine/spectral projection imprint. 2) Write and run a deterministic exact-Z/Q Python counterfactual cancellation benchmark at work/verify_tooling_imprint_cancellation.py (0 floats, 0 bare asserts, stdlib-only, reading real keyword/ontology structures from tools/ and testing >=20 balanced queries: 10 non-spherical discrete/combinatorial/arithmetic + 10 geometric/physical) comparing unmodified tooling vs cancelled tooling (stripping hardcoded cayley_su2_unitary/holosphere/lattice_sphere_packing hubs, stripping S^{d-1} Cayley projection, swapping L2/cosine/spectral rerank to exact L1/Jaccard/rank-order). Compute exact rational hit-rate delta Delta_holo on non-spherical vs geometric queries! 3) Execute a FULL upgraded SOP-27 Recursive Bedrock Peel on our tooling AND self-peel scratch/SOP27_WHY_HOLOSPHERIC_GEOMETRIES.md + scratch/RECEIPT_LPI188_HOLOSPHERIC_WALLS.md, explicitly documenting SEPARATELY T1, T2, T3, T4 per wall (§3.4), ALL 5 G3 generative axes, Law-3 trust-boundary tags, AND SEPARATELY Q1 (attractor), Q2 (erasure boundary), Q3 (dual pistons & collision line) (§10). Write full report + exact tables to STAGE_S0_FORK_MISTRAL_TOOLING.md.

## Hygiene Rules (Mandatory)
- Zero leaks in committed files: no `/home/<user>`, no internal IDs, no model/CLI/vendor names, no `Co-Authored-By`, no `.olean`.
- Pure-`Init` Lean 4.36.0 (`-DwarningAsError=true`, 0 `sorry`/custom `axiom`/`native_decide`, standard axioms only, `leanchecker -v` & `--fresh`).
- Independent exact-integer/`Fraction` Python verification (`0 float`, `0 bare assert`, `3× R4` byte-identical).
- Author & Committer for any local commit: `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`. Do NOT `git push` or `gh pr create`.
