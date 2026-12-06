# Blinded 2-Architecture External Audit Critiques — `studies/ground0-para-polytr/`

- **Audit Date (UTC):** `2026-12-06`
- **Target Snapshot:** `$HOME/.cache/aletheia-snaps/para_polytr_audit/r1` (strict `chmod -R a-w` RO copy of `$HOME/Projects/expedition/studies/ground0-para-polytr/` (`11` files) + `RECEIPT.md` copy of `$HOME/Projects/expedition/scratch/GROUND0_PARA_POLYTR_RECEIPT.md`; deleted post-verdict with `SNAP_GONE=1`)
- **Blinded Prompt:** `PROMPT_BLIND_AUDIT.md` (`6871 B`, `sha256:99c7c5792e5da4a11d2909b77fa40fd7beb65d8af889fcfede1c81d7a029c476`, `0` vendor/model/tier/CLI/home-path literals)
- **H4 Compliance:** Strict `0` Claude across both external panels (`SOP-11` / `SOP-20`).

---

## Panel A — `vibe` (`mistral-large-4-0`, Western / Mistral)

- **Invocation:** `ext_worker_run.py --cli vibe --read-only --thinking low --model mistral-large-4-0 --timeout 360 --scope pure-lean` (`vibe --workdir ... --trust --auto-approve --output json --max-turns 48 --time-limit 360 --thinking low --enabled-tools read_file`)
- **Telemetry:** `rc=0`, `elapsed=76.4s`, `6` assistant turns, `20` completed `file_system.read_file` RO calls (`0` denied calls), `homing=ORBITING p_fail=0.18 score=+0.64 (0.3ms)`
- **Raw Log:** `vibe.log` (`367706 B`, `sha256:437c56d27899c6fe501cec23835d618a5a7bf807e40701fc9af8ae2639d07345`)
- **Extracted Critique:** `5580 B`, `sha256:ceaa42e645b53f05c79542359a637f637f7d6614e5620e547d2bb9658983a224`
- **Summary Verdict:** **`PASS`** (`P0: 0 | P1: 0 | P2: 3`)

### Verbatim Critique (Panel A)

All files read in full. Here is the audit report.

# Adversarial Audit Report — `Para(Optic) × PolyTr_U × PC-WSC-Seq` (Strike U-3)

## 1. Verdict

**PASS** — `P0: 0 | P1: 0 | P2: 3`

All 318 theorems in `axioms.log` report `does not depend on any axioms` (318/318, consistent with `VerifyAxioms.lean`'s 318 `#print axioms` lines and the 146+87+85 module split in `RECEIPT.md`). `lake-manifest.json` has `"packages": []`, `lean-toolchain` pins `leanprover/lean4:v4.36.0`, and the only imports are the three sibling modules (`VerifyAxioms.lean:6-8`, `Ground0PCWSCFunctor.lean:10-11`) — zero Mathlib/external references. Per the read-only constraint I did not execute `lake build` or the Python suite; build/test claims in `RECEIPT.md` are accepted as attested, not re-verified.

## 2. Module-by-Module Audit Matrix

| Module | Non-vacuity / soundness | Edge cases | Verdict |
|---|---|---|---|
| `Ground0ParaOptic.lean` (1,701L) | `Optic`/`ParaLens` laws are `rfl`-level but genuinely definitional (coend slide roundtrip L1050 is a real sliding equality, not a tautology). `gd_quadratic_strict_descent` (L1347) hypotheses `hr ≠ 0`, `1 ≤ a·‖x‖²`, `a·‖x‖²+1 ≤ 2d` exactly yield `(dr)²−r'² = r²·a‖x‖²·(2d−a‖x‖²) ≥ 1` — sound, and `d ≥ 1` is forced so no degenerate `d=0`. `nashProduct`/PD/Coord/Matching-Pennies all genuine; `nash_pos_scale_inv` permits `c=0` (mathematically correct, zero payoff is trivially Nash). `pcwsc_*` bridge: `hmatch` two-layer precondition explicit; zero-gradient handled by `gd_zero_grad_fixed`. | `Fin 0` vectors handled via `Fin.elim0`; witness `gd_witness_exact_step` (`r=2→0`, `1≤16`) correct. | Clean |
| `Ground0PolyTr.lean` (1,446L) | Remark 7.20: `rem720_traceProd_no_hom_yThenOne` derives a genuine contradiction `oneTree1 → yTree1` (impossible since `dir 0 → dir 1`); cone-conflict and separation theorems sound. Thm 8.21 curry/uncurry roundtrips hold by induction over all `k` on universe trees `UTree k` with pointwise `Equiv` — genuine, not vacuous. `OrgTr` feedback latches `(step, outQF.2)` — non-degenerate; even-parity witness `s + 2(i+d)` genuinely preserves the invariant. | `rem720_no_trace_preserving_product_exists` is conditional on `hpreserve` (see P2-2). | Clean |
| `Ground0PCWSCFunctor.lean` (1,298L) | `DriftMetric` is an explicit pseudometric (zero + triangle; symmetry intentionally absent — see P2-1). `layer_drift_step`/`telescopic_eq_closedDrift`/`functorial_chain_*_sound` are exact-Q and algebraically sound. `exists_nonzero_nullvec_of_rows_lt_cols` handles `m=0` and all-zero-head-row cases constructively. Underdetermined duality requires `Ncal < K`, `0 < M`, `0 ≤ B` and yields `B+1 ≤ ‖ΔW·v‖²` via `vNormSq v ≥ 1` — sound. `FullRankCalCert` (`R·C = s·I_K`, `s ≠ 0`) genuinely encodes full column rank; fullrank duality proof via double-sum swap + Kronecker delta is correct. Witnesses check out: `217/240 = 30+40+75+72 / 240`; `91809 = (101·3)²`. | No division anywhere; `qMk` guards `0 < q`. | Clean |
| `VerifyAxioms.lean` / `axioms.log` | 318/318 `[]`, zero `sorry`/`axiom`/`native_decide`/`propext`/`Classical.choice`/`Quot.sound`. | — | Clean |
| `verify_para_polytr.py` (773L) | Exact `int`/`Fraction` only; `check_cond` instead of bare asserts; `require_strict_int` uses `type(val) is not int` (rejects `bool`). Enumeration checks (`enum_poly_homs`/`enum_tree_homs`) are genuine exhaustive counts: 0 homs `yThenOne → traceProd`, 0 factoring mediators for the `y2Branch` cone, Thm-8.21 depth-1 hom-count equality. | CLI emits sorted canonical JSON; `allow_nan=False`. | Clean |
| `test_para_polytr.py` (133L) | 11 tests incl. 8 R5 negative controls, each asserting the specific domain error code (tampered unit lens → composition mismatch; `α=3/2` overshoot → non-descent; non-Nash profiles; no-null-proj benign leak; false mediator; underreported `216/240` bound; full-rank `3≥3` nullspace impossibility; non-orthogonal `[1,0,0]` cal leak; `bool` rejected as int). AST hygiene gate scans both files for `ast.Assert`/`ast.Div`/float constants. | Controls fail for the tested mathematical reasons, not incidentally. | Clean |
| `RECEIPT.md` | Claims match actual theorem statements and counts; scoping of `rem720_*` and Thm 8.21 described accurately. | See P2-2/P2-3 for literature-scope nuances. | Clean |

## 3. Findings List

**P0:** None.

**P1:** None.

**P2 (scoping nuances, no fix required):**
1. `Ground0PCWSCFunctor.lean:373-377` — `DriftMetric` omits a symmetry axiom. Intentional (docstring says "pseudometric") and harmless since no proof needs symmetry, but it is strictly weaker than a metric.
2. `Ground0PolyTr.lean:862-872` — `rem720_no_trace_preserving_product_exists` proves universal non-existence only for trees `X` satisfying `hpreserve` (π₁-transition retains a projection to `yTree1`); products that discard the inactive factor (e.g. `branchProd`) are outside its quantifier. `RECEIPT.md:38` states this condition accurately, so no overclaim — but the theorem is not literally "no product exists for any X".
3. `Ground0PolyTr.lean:1230-1261` — Thm 8.21 is established as pointwise `UTreeHom.Equiv` plus curry/uncurry roundtrips, eval universality, and naturality in the left variable only (`thm821_uTree_curry_natural_left`); no right-variable naturality. This matches the receipt's enumerated theorems and is sufficient for the monoidal-closure claim as stated.

No vacuous hypotheses, degenerate definitions, missing domain preconditions, or proof tricks were found in any module.

---

## Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`, Eastern / DeepSeek)

- **Invocation:** `ext_worker_run.py --cli hermes --read-only --model deepseek/deepseek-v4.1-flash-1017 --timeout 600 --scope pure-lean` (`hermes chat --query-file ... --oneshot -Q --max-turns 48 --run-budget 600 --in ... -m deepseek/deepseek-v4.1-flash-1017`)
- **Telemetry:** `rc=0`, `elapsed=269.4s`, `session_id=local-3d8889d80fedc7dd8197f6a95d79b4a7c2d62b6518fbc39a4166a919e4027546`, `homing=UNCERTAIN p_fail=0.32 score=+0.35 (0.4ms)`
- **Raw Log / Critique:** `hermes.log` (`16427 B`, `sha256:85f194776c77458b1182c4b21e55c298167ae0a802d15a18dbfafea05a6d977e9754`)
- **Summary Verdict:** **`FIX_REQUIRED`** (`P0: 0 | P1: 1 | P2: 8`)

### Verbatim Critique (Panel B)

## 1. Verdict

**FIX_REQUIRED** — `P0: 0 | P1: 1 | P2: 8`

Hygiene/dependency core is clean: `lakefile.toml` has no `require`, `lake-manifest.json` `packages: []`, `lean-toolchain` = `v4.36.0`, imports are only intra-project (`Ground0PCWSCFunctor` → the two base modules; `VerifyAxioms` → all three), 318 `^theorem` declarations across the three modules (146/87/85), 318 `#print axioms` lines, 318 `axioms.log` entries in the same order and names (boundary-checked at every module seam: `nat_mul_assoc`…`pcwsc_concrete_2x3_target_active`, `nat_sub_lt_of_lt_add`…`twoStepCoalition_feedback_preserves_even`, `nat_le_of_mul_le_mul_pos_right`…`concrete_3x3_fullrank_drift`), every entry literally `does not depend on any axioms`. Zero `sorry`/`axiom`/`native_decide`/`Classical`/`propext`/`Quot.sound`/`funext` in proof text (matches only appear in comments).

*Verification limit (stated, not a finding):* the read-only constraint forbade shell/`lake build`/`leanchecker`/`sha256sum`, so "RC=0", the kernel replay, and the SHA-256 table were **not** re-executed. Theorem-level conclusions below come from reading the full sources and independently re-deriving the arithmetic; the axiom claim rests on the 1:1 318/318 name-order alignment, not on a fresh kernel run.

## 2. Module-by-Module Audit Matrix

**Ground0ParaOptic.lean (146 th)**
- Arithmetic (L16-779): genuine from-scratch Nat/Int ring+order via `ZDiff`; `QPair` enforces `den > 0` in the structure, so no zero-denominator path exists. `qEq` proven only refl/symm/trans + 4 algebraic laws — no false claim of ring laws.
- `intNullProj` = `‖g‖²v − (v·g)g` is `‖g‖²`-scaled, not idempotent; `intNullProj_orth` (L978) and `_idempotent_scaled` (L990) are exactly true and the scaling is documented. Handles `n = 0` (`finSum 0 = 0`).
- `Optic` (L1023) is a coend *representative*, `coendSlide` roundtrip is `rfl`; no quotient is built. Identity/associativity are proven **only on the output component** (`.2`), because the residual type legitimately changes (`M → Unit×M`, `(M₁×M₂)×M₃`); `ParaLens` by contrast has real unitors/associators and exact laws (L1162-1256).
- `gd_quadratic_strict_descent` (L1334): hypotheses `r ≠ 0`, `1 ≤ a‖x‖²`, `a‖x‖²+1 ≤ 2d` force `d ≥ 1`; satisfiable (witness L1402); conclusion `r'²+1 ≤ (d·r)²` is the correct integer statement. Non-vacuous.
- Nash (L1413-1562): `argmaxSel`/`nashProduct` match `S_M ⊠`; PD unique `(1,1)`, Coord double Nash, Matching Pennies `∀ x1 x2 ¬isNash` — all closed by exhaustive `Bool` case analysis, not by hypothesis.
- PC-WSC (L1566-1699): `pcwscWeff = W₀ + P_null(M⊙ΔW)`, forward invariance via `matNullProj_vec_zero`, backward cotangent is genuinely `P_null`; 2×3 witness re-derives to `[1,1]` vs `[7,-5]` by hand. Sound; `g = 0` degenerate instance admitted (P2-6).

**Ground0PolyTr.lean (87 th)**
- `FinPoly`/`PolyHom`/`coprod`/`prod`/`tensor`: full eliminator **and** uniqueness at depth 1 (L300-505) — genuine category structure.
- `FinPolyTree`/`FinPolyTrHom` inverse tower (L611-708): composition, truncation functor laws honest. **Tree-level coproduct lacks copairing/uniqueness** (P1-1).
- Remark 7.20 (L779-985): `traceProd` + `π₁,π₂`; `rem720_traceProd_no_hom_yThenOne` is a real refutation (child at direction 0 must be `traceProd 1 oneTree1 yTree1`, which needs `PolyHom onePoly (prod onePoly yPoly)` i.e. `Fin 1 → Fin 0`). `rem720_no_trace_preserving_product_exists` is universally quantified over `X, π₁, π₂` — **not** just the ad-hoc `traceProd` — and its retention predicate `hpreserve` **is** satisfied by `traceProd` via `traceProdSnd`, so it is not vacuous. Two RootEquiv conjuncts of `huniv` are unused (the statement is actually stronger). Scope: depth 2, one cone, conditional predicate (P2-3). Independently confirmed by the Python enumerator: `y1 → tp11` = 0 homs; `y2Branch → tp10` total = 1 (via the `zeroTree1` branch, so "morphisms exist" is true) and factoring = 0.
- Thm 8.21 (L987-1222): `curry`/`uncurry` are typed correctly and mutually inverse at every `k` (root by `rfl`, children by induction); `eval = uncurry id` and `eval_universal` give the triangle. Genuine for the **finite truncation tower**; no limit is constructed (P2-2).
- `OrgTr` (L1224-1446): `feedback` is a real delayed register (latch = pre-step f-output position, direction from `fbDir`), not a collapsing trace; `org_feedback_preserves_inv` is genuine but tracks only the `S`-coordinate; `unrollDynamic_trunc_bisim` is structural and non-degenerate for arbitrary stateful `D`; `twoStepCoalition` preserves parity by a real `+2·(i+d)` step.

**Ground0PCWSCFunctor.lean (85 th)**
- `QNonNeg` ordered semiring (L25-218): complete and correct; `qnnLe_antisym_eq` genuinely yields `qnnEq`.
- `layer_drift_step` (L386) is a correct triangle+Lipschitz derivation, not a restatement of `LayerContract`. But `LayerContract` is a hypothesis that is **never instantiated anywhere in 1298 lines**, and its `err : ∀ x, d(comp x, base x) ≤ e` is a uniform-in-`x` bound while the actual deviation `P_null(M⊙ΔW)·x` is linear in `x` (P2-1).
- `telescopic_eq_closedDrift` / `functorial_drift_append` / chain soundness: re-derived and correct; 4-layer witness `217/240` verified by hand (30+40+75+72 = 217 over 240) and by kernel `rfl` on `86800·240 = 217·96000`.
- Nullspace/Obstruction Duality (L838-1296): `elimRow`/`liftNullVec` is genuine fraction-free elimination (`a·row_j − row_p·r0_j`, recurrence orthogonality verified algebraically); `exists_nonzero_nullvec_of_rows_lt_cols` is constructive for **all** `m<n`, base `m=0`, all-zero row, and pivot cases handled; `hiddenEvalDelta` gives `B+1 ≤ ((B+1)‖v‖²)² ≤ ‖ΔW·v‖²`. `M > 0` is used (row-0 slot), `Ncal < K` is used, `xEval ≠ 0` is replaced by the stronger `‖v‖² ≥ 1`. `FullRankCalCert` (`R·C = s·I`, `s ≠ 0`) genuinely encodes full column rank: `C v = 0 ⇒ 0 = R C v = s v ⇒ v = 0`. Both directions of the duality are real.

**VerifyAxioms.lean / axioms.log**: 318/318, aligned, all `[]`. Consistent.

**verify_para_polytr.py**: zero `float`, zero `ast.Div`, zero bare `assert`, `type(val) is not int` rejects `bool`; enumeration of lenses/trees is a genuine independent implementation (not shared with Lean); `fraction_free_nullvec` is a real algorithm; all 8 R5 controls fail for the intended mathematical reason (bad unitor ⇒ unit law; `α=3/2, ‖x‖²=2` ⇒ `r'²=16 > 4`; each MP profile non-Nash; unmasked ⇒ benign drift `[2,2]`; false mediator ⇒ 0 factoring homs; `216/240 < 217/240`; `3<3` false and `[1,0,0]·C₀=1≠0`; `True` rejected as int).

**test_para_polytr.py**: 11 tests = 1 parity + 8 R5 + AST gate + CLI bit-exactness; matches the receipt's counts exactly.

**RECEIPT.md**: every cited arXiv ID, author, and licence verified live (`2105.06332` = Capucci/Gavranović/Hedges/Rischel, Para construction; `2602.17917v1` = Spivak, CC-BY-4.0), and the cited numbers exist with the cited content: **Remark 7.20** ("PolyTr_U does not have finite products … a direction from p forces r to transition to a child tree about which β carries no information"), **Theorem 8.21** (monoidal closure `PolyTr(r⊗p,q) ≅ PolyTr(r,[p,q])`, proved level-wise "so the isomorphism passes to the limit"), **Definition 9.1 / Prop 10.6 / 10.8**, **Proposition 6.12** (finite coproducts *with copairing and uniqueness*). One receipt claim outruns its theorems (P1-1).

## 3. Findings

### P0 — None
No unsatisfiable-only hypothesis used as content, no false theorem, no degenerate carrier doing the work, no tautological "law" presented as a law, no `sorry`/axiom laundering.

### P1 — 1

1. **`Ground0PolyTr.lean:710, 730-777` (`FinPolyTree.coprod`, `FinPolyTree.inl/inr`, `treeCoprodNext*`; `RECEIPT.md:31`)**
Claim: "finite tree coproducts (`P522` Prop 6.12)" / section header "Finite coproduct of depth-k+1 polynomial trees (P522 Proposition 6.12)".
Actual: only the coproduct *object* (`FinPoly.coprod` on roots), the two inclusions, and two child-map computation lemmas (`treeCoprodNext_inl/inr`) exist. There is **no** `FinPolyTree.coprodElim` (copairing), **no** β-law for it, and **no** uniqueness theorem at tree level. The source's Prop 6.12 is precisely "has finite coproducts" *with* copairing and level-wise uniqueness, so the formalization establishes strictly less than the cited proposition; `FinPolyTree.inl/inr` are also never referenced by any theorem (so they are not even exercised by the axiom audit).
Minimal fix: add `FinPolyTree.coprodElim : FinPolyTrHom (k+1) p r → FinPolyTrHom (k+1) q r → FinPolyTrHom (k+1) (coprod p q) r` with `comp inl/inr` β-lemmas and uniqueness up to `FinPolyTrHom.Equiv`; otherwise reword to "coproduct object with canonical inclusions (eliminator not formalized)".

### P2 — 8

1. **`Ground0PCWSCFunctor.lean:375-383` (`DriftMetric`, `LayerContract`)**
`DriftMetric` has only `dist_zero` and `dist_tri`: no symmetry, no separation (`dist x y = 0 → x = y`), no positivity. `dist ≡ 0` is a valid model in which every drift theorem (`layer_drift_step` … `functorial_chain_closed_sound`) is trivially true. Triangle is strictly enforced; Lipschitz is (correctly) an assumption, not derived. Separately, `err : ∀ x, M.dist (compFwd x) (baseFwd x) ≤ e` is a **uniform-in-x** bound, while `compFwd x − baseFwd x = P_null(M⊙ΔW)·x` grows linearly in `x` — so for any input-unbounded `dist` no layer with nonzero null-projected perturbation can satisfy it, and **no `LayerContract` instance is constructed anywhere** in the file. Fix: add `dist_symm` + a nondegeneracy axiom, and either restrict the error contract to a bounded input domain / benign-orthogonal `ΔW` (`e = 0`) or supply one fully discharged `LayerContract` witness.

2. **`Ground0PolyTr.lean:1051-1222` (`UTree`, `UTreeHom`, `UTree.curry/uncurry`, `thm821_*`; `RECEIPT.md:33`)**
Theorem 8.21 in the source is a statement about the **limit** of the towers ("the isomorphism passes to the limit"). Here `UTree : Nat → Type` is the finite truncation and only the level-wise bijection is proven — no inverse limit, no projection-compatibility. Additionally `UTreeHom.Equiv` (L1077-1085) demands `∃ h : f = g`, i.e. *syntactic* equality of the root `UPolyHom`, which is finer than extensional equality, and naturality in `r` is a single square (`thm821_uTree_curry_natural_left`, L1198). `UPoly.Pos : Type` also fixes universe level 0, whereas the source quantifies over a ΠΣ-universe of cardinalities. Fix: state "finite-depth truncation of Thm 8.21; limit and projection-compatibility not formalized", and rename `UPoly` away from "universe polynomial" (or add a level parameter).

3. **`Ground0PolyTr.lean:928-943` (`rem720_no_trace_preserving_product_exists`)**
Genuine and universal over `X, π₁, π₂` — not merely a refutation of `traceProd` — but conditional on `hpreserve : ∀ x, Nonempty (FinPolyTrHom 1 (X.2 x (π₁.onDir x 0)) yTree1)`. That predicate *is* the right formalization of "the second factor is retained" (and `traceProd` satisfies it via `traceProdSnd`, so the theorem bites), yet it is an assumption, not derived from a definition of "trace-preserving product"; no such definition exists in the file. Two of the three `huniv` conjuncts (`RootEquiv (h ≻ π₁) id`, `RootEquiv (h ≻ π₂) id`) are never used, so the statement is stronger than advertised — but they are dead hypotheses a reader will take as load-bearing. Scope: depth 2, the `(yThenOne, yThenOne)` cone only. Fix: define `TracePreservingProduct` as a structure so `hpreserve` is a projection, and drop or use the unused RootEquiv conjuncts.

4. **`Ground0ParaOptic.lean:1052-1081` (`optic_coend_slide_roundtrip`, `optic_comp_id_*`, `optic_comp_assoc_*`; `RECEIPT.md:24`)**
The receipt's "identity, associativity" for the coend `Optic` are proven only for the visible output component: `optic_comp_id_left_fwd` states `((comp id f).fwd a).2 = (f.fwd a).2` (the residual is `((), m) ≠ m`), and `optic_comp_assoc_fwd` likewise only compares `.2`; the residual types of the two associations are *different types*, so no full law is even statable. Unlike `ParaLens`, no `Optic` unitor/associator 2-cell is provided, so the laws are not established "up to reindexing" either. Fix: either add `Optic.reparam`-based unitors/associators and state the laws against them, or reword to "identity/associativity on output and backward maps; residual reindexing not formalized".

5. **`Ground0ParaOptic.lean:1331-1339` (`gd_quadratic_strict_descent`)**
The conclusion is `r'² + 1 ≤ (d·r)²`, i.e. descent of `r'/d`, not of `r`: since `r' = (d − a‖x‖²)r`, any `d > 1` admits `|r'| > |r|` (e.g. `d=3, a‖x‖²=1 ⇒ r' = 2r`) while all three hypotheses hold. The docstring's "(r')² + 1 ≤ (d r)²" is faithful, but the name and the receipt's "strict quadratic descent" invite the stronger reading. Also the receipt writes the hypothesis as `0 < a‖x‖² < 2d` while the formal one is `1 ≤ a‖x‖²` (strictly stronger, correct for integer slack). Fix: rename to `gd_scaled_residual_contracts` or add the corollary `d = 1 ⇒ r'² < r²`.

6. **`Ground0ParaOptic.lean:1583-1585, 1628-1631, 1635-1638` (`pcwsc_fwd_benign_invariant`, `pcwsc_gd_preserves_benign_fwd`, `pcwsc_two_layer_fwd_benign_invariant`)**
No non-degeneracy hypothesis `g ≠ 0`: at `g = 0`, `matNullProj = 0` and every invariance statement is trivially true (and `pcwsc_two_layer_*` collapses since `hmatch` forces `g2 = 0`). `pcwsc_gd_preserves_benign_fwd` needs no `horth` at all — it is just the universal theorem applied to `pcwscGdNext` — so the docstring's "on any already-benign-orthogonal `ΔW`, **AND** preserves exact forward invariance" adds no content beyond the first half. Fix: add `hg : ∃ j, g j ≠ 0` (or `vNormSq g ≠ 0`) to the "benign direction" theorems and split the trivial corollary out.

7. **`Ground0PolyTr.lean:1271-1288, 1306-1312` (`OrgCoalition.feedback`, `org_feedback_preserves_inv`)**
Docstring says the latch stores the "**updated** feedback output + direction", but `outQF` (hence both the latched position and `fbDir`'s argument) is computed from the pre-step state `s`; it is a correct delay register, just not the "updated" one. The preserved invariant is `Inv ∘ fst`, so nothing is proven about the latched `Fin f.nPos` component — the trace state is carried but unconstrained. Fix: reword to "latches the current (pre-update) feedback output" and, if intended, expose an invariant predicate on `(S × Fin f.nPos)`.

8. **`verify_para_polytr.py:733, 551-557, 630-634, 100-101`; `test_para_polytr.py:119-129`**
(a) `verify_para_lens_laws(lin, lin, lin)` exercises associativity/interchange with one and the same affine lens three times — a symmetric implementation bug would pass; use three distinct lenses. (b) Thm 8.21 is checked at **depth 1 only** and only by hom-set *cardinality*, not by the bijection or by `curry/uncurry` round-trips (trivial at depth 1). (c) `k_max = 3/2, e_max = 3/10` are hand-set and never checked against the layer list, so the "uniform geoSum" check can silently go stale if the layers change. (d) `mat_add` (L100) zips without a length check, silently truncating mismatched matrices (unlike `mat_hadamard`). (e) the receipt claims three isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`) but the CLI test runs only the first two. Fix: distinct lenses, add a depth-2 `curry/uncurry` round-trip check and `max()`-derived `K/E`, add the dim check, and run the third mode.

**Non-findings worth recording (checked, sound):** `FullRankCalCert` genuinely implies full column rank; `exists_nonzero_nullvec_of_rows_lt_cols` covers `m=0`, all-zero pivot row, and every `m<n`; `overfit_obstruction_duality_underdetermined` is unbounded in `B` (`ΔW` scales with `B+1`) and uses `M > 0`; the `2x3` target witness re-derives exactly (`91809 = 303²`, `[7,-5]`); `residualDrift` 4-layer value is `217/240` by hand and by kernel `rfl`; `rem720_cone_conflict_y2Branch` is genuinely a cone conflict (Python independently finds exactly 1 non-factoring morphism and 0 factoring ones); `pcwscLayerLens`'s backward map is the projected masked cotangent it claims to be, not the exact Jacobian — and the docstring says exactly that.

session_id: local-3d8889d80fedc7dd8197f6a95d79b4a7c2d62b6518fbc39a4166a919e4027546
