# Portal Excavation — DEC30 1015Z (read-only; no pushes/comments/PRs made)

Vocabulary stripped to bare operators. Stage A = statement/object as given; Stage B = what it actually isolates for our tracks.

## 1. constantterm/gln

### PR #174 (OPEN, +66/-0, 1 file) — https://github.com/constantterm/gln/pull/174
- File: `Results/Clauses/Shtukas/FarModelIdentity.lean`, namespace `ShtukaScaffoldNotes`.
- Stage A: `farPoint_model_eq_multiplesModel (x : Grand.FarPoint n)` — far-point model = multiples-model with legs `{1, density g}`; `phiSimple_eq_farPoint_model` same through `PhiSimple` (needs `α ≠ 0`, `1 < density`; fails at `g = 1`).
- Stage B: near-definitional (unfold + `mul_comm`; `PhiSimple` = `MultiplesModel` by `rfl`). No converse, nothing about `Grand.Sht`. No `sorry`; axioms = propext/Choice/Quot.sound only.
- Door 22 relevance: isolates the **leg-pair identity operator** (far model ↔ multiples model). Does NOT touch `ShtukaCondition`/`Shtuka0f`/`ProjectedLegs`/`SlidingLegs`. Context flag in body: 24 of 29 `Results.*` theorems have `Grand.Sht` in closure — the scaffold is load-bearing downstream.

### PR #175 (OPEN, +268/-0, 2 files, carries #174) — https://github.com/constantterm/gln/pull/175
- File: `Results/Clauses/Shtukas/SlidingLegs.lean`.
- Stage A signatures:
  - `multiplesModel_slide_eq_scale (x : Grand.FarPoint n) (ξ : ℝ)` — legs at `exp ξ`, `exp ξ * density g` = far model scaled by `ξ`.
  - `gap_frob_multiplesModel_slide [Grand.Arith L]` — library `gap_frob` restated for slid model.
  - `far_density_lentFrame_eq_density` — `density (lentFrame g) = density g`.
  - `legs_simple (g) (α) (b a) (hα : α ≠ 0) (h : b < a)` — band function of `FramedDatum.simple g α b a` has legs exactly `{b, a}`.
- Stage B: isolates the **scale-slide operator on leg pairs** and a **two-leg exactness lemma**. Explicitly not proved: anything about `Grand.Sht`, rest of `IsSimple`, >2 legs, Frobenius twist scaffold-side. No `sorry`; standard axioms only.
- Obstruction mapping: this is the S1-adjacent piece (generic lattice/leg comparison) but only for 2-leg simple data — it does not close S1 (generic), S2 (signed intersections), or S3 (embeddings/jumps).

### PR #176 (OPEN, +7401/-0, 29 files) — https://github.com/constantterm/gln/pull/176
- 16 Lean modules under `Arithmon/ChargedOctonions/` + Python replay harness (`replay/*.py`, audit logs, `reproduce.py`).
- Stage A: factorial-size rational matrix sequences for 23 octonion multiplication operators in a "FirstWorld ℚ L" interface; exact graph heights; exact height for amplified scalar reduced trace; necessary+sufficient morphism criterion modulo degree-null positive divisors.
- Key signatures:
  - `matrix_height_exact {c : Conjugator} (hc : c ∈ conjugators) : ht (action W site (aLarge hc)).graph = cost c.w.d / 2`
  - `trace_height_lower ... : cost c.w.d ≤ ht (action W site (traceLarge hc)).graph`
  - `charge_necessary` / `charge_sufficient`: `(action ...).Mor 0 (fun _ => E) ↔ ddeg (0 ⊔ (P W c.w.d - E)) = 0` — morphism criterion iff positive-part divisor is degree-null.
  - `identity_graph : (1 : UMap L).graph = Lin.Sub.ker (Mat.fst - Mat.snd)`; `signed_divisor`, `disjoint_PF`, `degree_P`.
- Axiom status: **0 `sorry`, but 2 theorems use `native_decide`** (`allVerified`, `allWitnesses` — finite marking/witness checks, 30 cases). PR body claims "only standard axioms for the principal theorems"; the native_decide usage is disclosed in-module but contradicts the headline claim. Principal height/charge theorems are kernel-only per comments.
- Stage B: a **falsifiable finite audit harness** (Python replay + `by decide` counts: 7/15/8 case split, 30 distinct codes) attached to exact height identities. Conditional on the supplied FirstWorld model; 7 multiplicatively-closed markings checked separately, no native theorem instantiated for them. No human review.
- Door 22 relevance: touches graph heights + minimal morphism divisors (our named targets) but in a self-contained octonion/conjugator model, **not** connected to `ShtukaCondition`/`Shtuka0f`/`ProjectedLegs`/`FarModelIdentity`. Zero overlap with S1/S2/S3 as stated.

### PR #150 (OPEN, +220/-0, 1 file) — https://github.com/constantterm/gln/pull/150
- `Mixing.BlockPermutationCode.exists_perms_sharp` + `card_close_mul_le`: sharpens greedy permutation-code packing via fixed-subset moment counting `E[(1+t)^X] ≤ e^{rt}`; family size `2^{(2n-2)N}` at `n ≥ 2` (vs old `n ≥ 3`, `2^{nN}`). Standard axioms only, callers unchanged. Substantial but coding-theory side, not Shtuka.

## 2. 1337isnot1337/solved-conjectures

All four: Lean 4 + Mathlib, compile with `-DwarningAsError=true`, audited theorems depend only on propext/Classical.choice/Quot.sound, **no `sorry`, no `native_decide`, no custom axioms**, stock-kernel replay gate passed. AI-generated, adversarially agent-reviewed, not human-reviewed.

### PR #3916 (MERGED, +5950) — Taylor series centre (Hayman–Lingham 5.21)
- https://github.com/1337isnot1337/solved-conjectures/pull/3916
- Stage A: for any nonempty finite `E ⊂ disc`, ∃ analytic f whose Taylor series re-centred at w converges absolutely exactly off E; ∃ bounded univalent f whose good-centre set contains 0 and has area 0. Key sigs: `exists_centers_eq_compl_finite`, `exists_univalent_centers_ne`, `mem_centers_comp_mob`.
- Stage B: complex-analysis existence operator (Möbius re-centring + compression). **No overlap** with Foundation-0/math0 or quotient-lp-bounds.

### PR #3917 (OPEN, +7221) — Symmetric projections of convex bodies (Myroshnychenko–Ryabogin–Saroglou Q1.1)
- https://github.com/1337isnot1337/solved-conjectures/pull/3917
- Stage A sigs:
  - `theorem_1 {n j} (hj : 3 ≤ j) (hjn : j < n) (K : ConvexBody ...) (h : ∀ P, finrank P = j → CompleteSymmetry (proj P K)) : ∃ b r, K = closedBall b r` — and `theorem_1_iff` (iff).
  - `planar_counterexample {n} (hn : 3 ≤ n) {ε} (0 < ε ≤ 1/12)` — j=2 fails in every n ≥ 3 (support function `1 + ε·x₀x₁x₂` perturbation).
  - `question_1_1` — full answer for `2 ≤ j < n`.
- Proved rather than cited: injectivity of spherical Radon transform (continuous fns), constant-width theorem; Rademacher from Mathlib. Equator integrals replaced by unit-ball integrals; Montgomery–Zippin not used.
- Stage B: **characterization operator** — "all j-projections completely symmetric ⟺ ball" for j ≥ 3, with explicit j=2 counterexample family. Direct relevance to our symmetric-projections → Grothendieck/operator-norm track: gives a rigidity criterion (symmetry of projections forces spherical support), plus a provable counterexample template at j=2. Does NOT itself bound operator norms — it's a geometric rigidity theorem, not a norm inequality.

### PR #3918 (OPEN, +4921) — Random monomial algebras / weak Lefschetz (Nagel–Petrović Conj 3.9)
- https://github.com/1337isnot1337/solved-conjectures/pull/3918
- Stage A: ≥3 variables, random monomial algebras with p = 1/D² fail WLP w.p. → 1; char 0: fails exactly when p → 0 and pDⁿ → ∞; level algebras conditioned on nonempty socle: probability does not tend to 1 for any fixed 0 < p < 1. Proved rather than cited: Stanley–Watanabe for monomial complete intersections, Harris inequality, tail bounds. Sigs: `theorem_1_purePowers`, `lossConst_le_prob₁`, `hilb_monIdeal`.
- Stage B: probabilistic threshold operator on monomial ideals (Hilbert-function growth vs multiplication-map rank). Combinatorial-algebra; no direct LP-bound unlock, but the Harris-inequality + tail-bound machinery is reusable for quotient-lp-bounds probability estimates.

### PR #3919 (OPEN, +6683) — Kim–Lew tolerance t=1 (Leray numbers)
- https://github.com/1337isnot1337/solved-conjectures/pull/3919
- Stage A sigs:
  - `theorem_two {K} (hK : Down K) {d} (h : IsLeray k K d) : lerayNumber k (tolerance K 1) ≤ (d+3)²/4 - 1` — sharp (`theorem_two_sharp` attains it).
  - `theorem_one` — link-intersection bound `#T ≤ e+1 ∧ lerayNumber (linkIntersection Λ T) ≤ #T*(e+1-#T)` (answers Selvaraja Q6.2, sharp).
  - Collapsibility versions d=1 all t, d=2 t=1, sharp; colourful Helly corollary.
- Proved rather than cited: Wegner (collapsible), Kalai–Meshulam (partition matroids), Dirac (chordal graphs), Hochster's formula.
- Stage B: **exact combinatorial bound operator** `lerayNumber(tolerance₁ K) ≤ ⌊(d+3)²/4⌋ − 1`, sharp, with nerve/chain/cochain machinery over finite vertex sets. Directly relevant to quotient-lp-bounds / simplicial-combinatorial LP tracks: tolerance-1 closure is a concrete simplicial operator with a proved quadratic bound and sharpness witnesses. t ≥ 2 explicitly NOT claimed.

## 3. enuminous deltas (2026-12-29 pushes)

### enuminous/RSI — https://github.com/enuminous/RSI
- `eccf44c988` (15:27Z): repair frozen-demo + repo SHA-256 manifests (digest corrections only).
- `a306a7b140` (00:38Z): add MCM-14.2 CI workflow (`.github/workflows/mcm14-2.yml`, +27) — runs `python -m rsi mcm14-2 --out results/MCM14-2-SIM-001.json`, uploads artifact.
- `8f1cdcf13e` (00:38Z): README documents MCM-14.2 "Measurement and Control Repair": synthetic latent target for external-error scoring, matched-observation nonrecursive comparator, identity-token perturbations, event-order integrity checks, feedback-off condition. **Status self-declared: "IMPLEMENTED / CI EXECUTION PENDING... synthetic functional measurements only... no phenomenal-experience, physical-mechanism, or real-agent claim."**
- Stage B: a versioned **synthetic measurement-repair harness** (comparator + perturbation + integrity checks + ablation condition) with CI. Falsifiable structure exists (known-by-construction latent target), but it is a self-labelled synthetic demonstrator, not a validated experiment. Relevant as an audit-harness *pattern* for ML/inference tracks; zero new math.

### enuminous/Borges-Library-CollapseOmega — https://github.com/enuminous/Borges-Library-CollapseOmega
- `ca847b4edf` (22:18Z), `64e03e773f` (00:42Z), `6187d69780` (12-27): all "catalog(sophia): refresh" — automated manifest/papers.json snapshot bumps of `enuminous/papers`.
- Only content delta in latest: adds one catalog entry `research/Umber-Finch-PEACHES-Desktop-AI-Consent-Analysis-2026-12-29.md` (15669 bytes, review_status UNREVIEWED_METADATA_ONLY); doc count 523 → 524; tree_sha bump.
- Stage B: **no code/math delta** — pure catalog metadata refresh. No zoo audit harness, no falsifiable operator here. (Note: `enuminous/papers` itself contains `unity-001/OBSERVATORY_STATIONARY_SCALAR_PAIR_ZOO_AUDIT_2026-12-15.md` in the catalog — a zoo-audit document exists upstream but was not part of these commits.)

## 4. Top 3 concrete, falsifiable unlocks (ranked)

**Unlock 1 — Kim–Lew tolerance-1 sharp bound as a simplicial LP-bound weapon (quotient-lp-bounds track).**
- URL: https://github.com/1337isnot1337/solved-conjectures/pull/3919
- Signature: `theorem_two : IsLeray k K d → lerayNumber k (tolerance K 1) ≤ (d+3)²/4 − 1` (+ `theorem_two_sharp`, + link-intersection `theorem_one`).
- Why: exact, sharp, axiom-clean quadratic bound on a concrete simplicial closure operator, with Hochster/Kalai–Meshulam/Dirac machinery proved inline and reusable.
- Kill gate: instantiate `tolerance K 1` on our quotient-lp complex; if our target bound exceeds `(d+3)²/4 − 1` for the relevant d, this theorem refutes the track's premise immediately; if it matches, we inherit sharpness witnesses for free. Falsifiable in one afternoon of statement-matching.

**Unlock 2 — Symmetric-projections rigidity iff + j=2 counterexample family (Grothendieck/operator-norm track).**
- URL: https://github.com/1337isnot1337/solved-conjectures/pull/3917
- Signature: `theorem_1_iff : (∀ j-dim P, CompleteSymmetry (proj P K)) ↔ K = closedBall b r` for `3 ≤ j < n`; `planar_counterexample` (support `1 + ε·x₀x₁x₂`, `ε ≤ 1/12`) for j=2.
- Why: converts "symmetric projections" from a vague symmetry assumption into a proved rigidity dichotomy — either the body is a ball (norm computations trivialize) or j=2 with an explicit perturbation template. This is the Stage A→B collapse our Grothendieck-norm strikes need: any norm bound proof can now branch on this iff.
- Kill gate: check whether our target operator-norm configuration has all j-projections completely symmetric for some j ≥ 3. If yes, body = ball, bound reduces to Euclidean case (kill or trivialize). If no, the j=2 counterexample template (`1 + ε·x₀x₁x₂`) is the falsification candidate to test against our bound.

**Unlock 3 — gln #176 exact graph-height identities + finite replay audit harness (Shtuka/Door 22 adjacent).**
- URL: https://github.com/constantterm/gln/pull/176
- Signatures: `matrix_height_exact : ht (action W site (aLarge hc)).graph = cost c.w.d / 2`; `charge_necessary`/`charge_sufficient` (morphism iff `ddeg (0 ⊔ (P W d − E)) = 0`); Python replay audits in `Arithmon/ChargedOctonions/replay/`.
- Why: only inspected artifact that touches our named targets (graph heights, minimal morphism divisors) with exact equalities plus a runnable falsification harness (negative controls included). The charge criterion is a clean necessary-and-sufficient divisor-nullity test.
- Kill gates: (a) `native_decide` in `allVerified`/`allWitnesses` means the finite marking checks are NOT kernel-verified — re-verify those 30 cases by kernel `decide` or independent computation before citing; (b) results are conditional on the supplied FirstWorld model — confirm the model matches our Foundation-0/math0 setup before importing anything; (c) zero connection to `ShtukaCondition`/`Shtuka0f`/`ProjectedLegs` as stated — treat as pattern, not dependency.

## Non-unlocks (explicit)
- gln #174/#175: definitional leg identities, 2-leg only, explicitly nothing about `Grand.Sht`; do not close S1/S2/S3.
- solved-conjectures #3916 (Taylor centres) and #3918 (random monomial WLP): no direct overlap with math0/quotient-lp-bounds; #3918's Harris + tail-bound machinery is the only reusable export.
- enuminous/RSI MCM-14.2: synthetic demonstrator, self-labelled non-confirmatory; harness pattern only.
- enuminous/Borges-Library-CollapseOmega: catalog metadata refresh only; no code/math delta in the 2026-12-29 pushes.
