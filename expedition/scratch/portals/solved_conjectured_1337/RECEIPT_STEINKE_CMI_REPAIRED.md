# Receipt — Steinke–Zakynthinou CMI Audit Repairs (Part 2)

VERDICT=REPAIRED. Branch `feat/threshold-cmi-private-tag-sharpening-and-kl-walls`.
Commit SHA: `c108bcc7e6cb49995a7bc590a25e100442f82981` (author+committer: Ahraz Arifuddin <ahraz.arifuddin@gmail.com>, zero Co-Authored-By). NOT pushed; awaiting Round-2 blinded audit.

## Audit findings — all 4 confirmed fixed
1. Direction fix: `TightnessBarrier.lean` deleted; `ExpressionFloor.lean` + README + verifier frame `2ln2+2ln(1+√2) > 3` solely as an arithmetic floor on the upper-bound template expression, never a lower bound on proper CMI.
2. `StructuralTheorems.lean`: 12 universally quantified theorems (∀ n s / ∀ k r / ∀ p q) proved by induction + Int/Nat ring lemmas in pure `Init` — incl. `node_charge` (⌈2(n+1)/s⌉·s ≤ 4n) and `geom_cs_identity`. Zero `sorry`/`axiom`/`native_decide`/`set_option` (removed a `maxRecDepth` relaxation; build still clean).
3. `verify_threshold_cmi.py`: zero `float()` anywhere (incl. failure paths), zero bare asserts; int/Fraction only.
4. Hygiene: `rg -n "SOP-|LPI-|EXP-Q|KG-|CS-|AUDIT-|/home/" studies/threshold-cmi-private-tag-sharpening` → RG_EXIT=1.

## Build / kernel verification
- `lake clean && lake build --wfail`: RC=0, 0 warnings (toolchain lean4 v4.36.0).
- `lake env leanchecker --fresh`: RC=0 for ExactKLBudget, PrivateTagSharpening, ExpressionFloor, StructuralTheorems, ThresholdCMI (top).
- `#print axioms` (main theorems incl. node_charge, geom_cs_identity, transport_bound_int, template_expr_lo_eq_3, proper_fully_opt_lt_21): only `[propext]`, `[propext, Classical.choice, Quot.sound]` — no sorry/custom axioms.
- Theorem count: 56 total = 12 universally quantified (StructuralTheorems) + 44 finite rational certs (ExactKLBudget 26, PrivateTagSharpening 10, ExpressionFloor 3, StructuralTheorems finite 5).

## Independent verifier (3× R4, PYTHONDONTWRITEBYTECODE=1)
`python3 -I -B` / `-I -O -B` / `-I -B -W error`: all RC=0, 50/50 PASS, identical stdout SHA-256 `91e65eea7ec8b74a7cbfc6a35278acaa300ab5e52b7ec1bea91bf51477daa838`.

## Staging hygiene
`.lake/` ignored via new study-local `.gitignore`; not staged. Working tree clean post-commit.
