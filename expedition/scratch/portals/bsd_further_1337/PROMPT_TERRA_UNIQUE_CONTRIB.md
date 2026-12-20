# Task: Design & Draft Uniquely High-Value Contributions to `1337isnot1337/bsd-further` (`codex/gpt-6.1-terra`)

You are working on `https://github.com/1337isnot1337/bsd-further` (already cloned at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/repo_nano`; audit map at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/NANO_AUDIT_MAP.md`).
Remember: DO NOT run `lake build` locally on `repo_nano` (it requires Lean `v4.34.1` + multi-GB Mathlib `d13f23b7`; we will compile any Lean PRs off-host or in Pure-`Init` Lean `4.36.0`).

## Goal: Uniquely High-Value, Non-Generic Contributions (Zero Busywork!)
We do NOT want generic cosmetic refactors. We want **mathematically surgical contributions leveraging breakthroughs that ordinary contributors do not have**:

### Read Our Unique Local Breakthroughs + Target Files in `bsd-further`
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/NANO_AUDIT_MAP.md` and `repo_nano/{README.md, STATUS.md}`.
2. Read the exact files behind the open issues & architecture in `repo_nano`:
   - `C15/SmallPolynomial.lean` (Issue #1: `SmallPolynomial.mass` simplification),
   - `TensorRate/Triangle.lean` (Issue #2: `Triple.tri` Behrend-bound isolation in the limit step),
   - `OAI/NumberTheory/BSD/WeakBSD.lean` + any `AtlasEuler` / `RankCircuits` / explicit-formula / local-factor files referenced in `STATUS.md`,
   - Wait: also check `git branch -r` / `shared-costs` diff summary so we have **ZERO merge conflicts** with Draft PR #4!
3. Cross-reference with ALL THREE of our newly shipped, independently kernel-verified BSD & degree-3 Lean 4.36.0 studies:
   - **`Foundation-0/math0#284`** (`scratch/lpi180_fable_bsd_cr/{DISSECTION_FFBSD_VS_WEAKBSD.md, UNNORMALIZED_COVOLUME_BRIDGE.md, RECEIPT.md}`): 54 Pure-`Init` theorems — Theorem A (triangular prime sum carries $c_r$ at NO order), Theorem B ($\operatorname{Reg}\cdot|\text{Ш}|$ fails isogeny invariance, exact conductor `2454` ratio 4), Theorem C (smoothed $1/\log n$ prime sum encloses $\log c_r$ within $Z_2/T^2 + 2e^{-T}/T^2$ under RH), Theorems D–E (full isogeny invariance of BSD quotient from Cassels Selmer-ratio + Cassels–Tate).
   - **`Foundation-0/math0#285`** (`scratch/lpi178_pingpong/pp_fork_join_sym2_tate/STAGE_S2_VERIFY_DEEPSEEK.md` + `PR_BODY.md`): 122 Pure-`Init` theorems — Hodge-primitive $H^\perp \subset \mathrm{NS}(E \times E)$ quadratic-key transfer, `Sym^2 E` asymmetric $[-1,3)$ trace box obstruction, `CM_claim_refuted` ($(0,2,3,10)$ vs $(0,2,2,7)$), and $4p - a_p^2 = 3p - b_p \ge 3$.
   - **`Foundation-0/math0#286`** (`scratch/lpi178_pingpong/pp_candidateA_post_fable_bsd_thmD/{STAGE_S2_VERIFY_DEEPSEEK.md, PR_BODY.md}`): 7 Pure-`Init` modules (`PadicValuation`, `CasselsTate`, `KodairaTamagawa`, `MazurTorsion`, `WeilEtale`, `IsogenyTwist`, `HeightDeterminants`) + 12,463 exact checks — Weil–étale archimedean barrier, exact conductor `2454` jump $v_2(Q'/Q) = -1$, Cassels–Tate layer readout $b_n \le x_p \le b_n + (N-n)d_n$, rank-2 four-height determinant identity.

## Deliverables (Write to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/terra_deliverables/`)
1. **`ISSUE1_SMALLPOLY_PATCH.md` + `SmallPolynomial.lean.proposed`:** A mathematically cleaner, tighter proof/patch for Issue #1 (`C15/SmallPolynomial.lean`) using our exact quadratic/greedy $L^2$-stop structure (verifying 0 conflict with `shared-costs`, preserving exact theorem signatures & `[propext, Classical.choice, Quot.sound]` axiom gate!).
2. **`ISSUE2_TRIPLE_TRI_PATCH.md` + `Triangle.lean.proposed`:** A sharp simplification for Issue #2 (`TensorRate/Triangle.lean` `Triple.tri`) isolating the Behrend-bound step cleanly (preserving exact types, zero `shared-costs` conflict).
3. **`UNIQUE_HIGH_VALUE_BRIDGES.md`:** 3 deep, non-generic mathematical contributions specifically connecting `bsd-further`'s deobfuscation/WeakBSD machinery (`RankCircuits`, `C15`, `TensorRate`, `AtlasEuler`, `WeakBSD`) to our exact obstructions & lifts (`#284`, `#285`, `#286`) — identifying:
   - Exact dead-ends in "Weak BSD -> Strong BSD" that our Lean theorems ALREADY wall off (so she doesn't burn weeks hitting them),
   - Exact structural simplifications inside `bsd-further`'s existing engine where our Strassen/Schur/spectral-defect/quadratic-key insights collapse boilerplate or sharpen constants,
   - Exact self-contained Lean 4 module(s) we can contribute cleanly as follow-up PRs (or companion discussion issues).

Write a crisp `<= 25`-line summary receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/RECEIPT_TERRA.md`.
