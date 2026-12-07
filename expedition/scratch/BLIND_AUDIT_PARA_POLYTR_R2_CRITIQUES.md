# Blinded 2-Architecture External R2 Audit Critiques — `studies/ground0-para-polytr/`

- **Audit Date (UTC):** `2026-12-06`
- **Target Snapshot:** `$HOME/.cache/aletheia-snaps/para_polytr_r2_audit/r2` (strict `chmod -R a-w` RO copy of `$HOME/Projects/expedition/studies/ground0-para-polytr/` (`11` files) + `RECEIPT.md` copy of `$HOME/Projects/expedition/scratch/GROUND0_PARA_POLYTR_RECEIPT.md` `sha256:f3c0f1f1bbb2ceb8562d26ad82d6ebb495eae9e553f283e616bbfa0a3493bc89`; deleted post-verdict with `SNAP_GONE=1`)
- **Blinded Prompt:** `PROMPT_BLIND_AUDIT.md` (`7,844 B`, `58` lines, `sha256:e6a6d17a4f349fbaa65c5b8c2dd2c4e4901968f6a91731e9ef6a14621be0c553`, `0` vendor/model/tier/CLI/home-path literals)
- **H4 Compliance:** Strict `0` Claude across both external panels (`SOP-11` / `SOP-20`).

---

## Panel A — `vibe` (`mistral-large-4-0`, Western / Mistral)

- **Invocation:** `ext_worker_run.py --cli vibe --read-only --thinking low --model mistral-large-4-0 --timeout 360 --scope pure-lean` (`vibe --workdir ... --trust --auto-approve --output json --max-turns 48 --time-limit 360 --thinking low --enabled-tools read_file`)
- **Telemetry:** `rc=0`, `elapsed=67.9s`, `5` assistant turns, `22/22` completed `file_system.read_file` RO calls across all `12` snapshot files (`0` denied calls), `homing=ORBITING p_fail=0.23 score=+0.55 (0.3ms)`
- **Raw Log:** `vibe.log` (`407,744 B`, `sha256:990bd741c1f8e0b9fae3eabc8fc7028ae4875aacc2cd0019d6f7adbd6dcccc27`)
- **Extracted Critique:** `4,301 B`, `sha256:7a8850f2608f59584dba975f4715583335a5009016505f09a33bf83db0138912`
- **Summary Verdict:** **`PASS`** (`P0: 0 | P1: 0 | P2: 2`)

### Verbatim Critique (Panel A)

All 12 files have now been read in full. Here is the audit.

**Not executable under the read-only constraint:** `lake build`, `lean --run VerifyAxioms.lean` / `leanchecker`, `sha256sum -c SHA256SUMS`, Python execution of `verify_para_polytr.py` / `test_para_polytr.py`, and any hash comparison. All conclusions below are from direct reading and hand re-derivation.

## 1. Overall Verdict

**PASS** — `P0: 0 | P1: 0 | P2: 2` (two scoped documentation observations, no mathematical or hygiene defects).

## 2. Module-by-Module Audit Matrix

| Module | Verdict | Evidence |
|---|---|---|
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | PASS | `leanprover/lean4:v4.36.0`; `"packages": []`; 4 sibling-only `lean_lib`s, zero external deps |
| `Ground0ParaOptic.lean` (1,701 L) | PASS | No `sorry`/`axiom`/`native_decide`/`funext`/`propext`/`Classical.choice`; `ZDiff` ring/order built from `Int.subNatNat` with cross-multiplication lemmas; `intNullProj_orth` verified by hand (`‖g‖²(v·g) − (v·g)‖g‖² = 0`); `gd_quadratic_strict_descent` algebra re-derived: `d²−(d−aN)² = aN(2d−aN) ≥ 1·1`, times `r² ≥ 1` — correct; witness `r=2 → r'=0`, `1 ≤ 16` ✓; PD/Coordination/Matching-Pennies payoff tables checked by hand; 2×3 PC-WSC witness recomputed: `W_eff = [[2,-1,4],[-1,2,-2]]`, benign `[1,1]`, target `[7,-5] ≠ [1,-1]` ✓ |
| `Ground0PolyTr.lean` (1,839 L) | PASS | `coprodElim_inl`/`inr`/`uniq` proved at arbitrary `k+1` via genuine `FinPolyTrHom.cast` transports (no type-cast erasure); `ExtEquiv` refl/symm/trans all proved by structural recursion, zero `funext`; `coprodElim_depth2_witness` non-trivial (y2Branch has 2 directions to distinct children); Rem 7.20: `rem720_traceProd_no_hom_yThenOne` reduces to `oneTree1_to_yTree1_empty` via `traceProdSnd` — sound; `hpreserve` non-vacuous (satisfied by `traceProd` + `traceProdSnd`, though no standalone theorem states it — P2-1); Thm 8.21 curry/uncurry roundtrips are definitional `rfl` at all `k`, naturality/eval proved; `OrgTr` closure and even-parity witnesses correct |
| `Ground0PCWSCFunctor.lean` (1,299 L) | PASS | `QNonNeg` ordered semiring laws re-checked; telescopic=closed drift equivalence structurally sound; 4-layer witness recomputed by hand: `1/10 → 7/20 → 29/60 → 217/240 ≤ 1` ✓; fraction-free Gaussian elimination (`exists_nonzero_nullvec_of_rows_lt_cols`) is genuine constructive induction with `skipFin`/`liftNullVec` orthogonality lemmas verified; both duality directions re-derived; 2×3 witness `303² = 91809 ≥ 101` ✓ |
| `VerifyAxioms.lean` / `axioms.log` | PASS | 335 `#print axioms` lines (L10–L344) = 335 log lines, 1:1, all literal `does not depend on any axioms`; module split 146 + 104 + 85 = 335 matches the log grouping |
| `verify_para_polytr.py` (1,144 L) | PASS | Strict `type(val) is int` (rejects `bool`), `Fraction`-only rationals, `allow_nan=False`, no `float`/`ast.Div`/`/`/`AugAssign Div`/bare `assert`; depth-2 coprod 2+8=10 pairs with beta+uniqueness; depth-2 curry/uncurry roundtrip; dynamic `max()` geoSum bound; shape-checked `mat_add`; 3 distinct ParaLens witnesses |
| `test_para_polytr.py` (149 L) | PASS | 12 tests = 1 parity + 9 negative controls + AST hygiene + 3×`-I` CLI parity; each negative control targets the correct error code for the genuine mathematical reason |
| `RECEIPT.md` | PASS (with caveat) | All scope qualifiers (e.g. "inverse limit not formalized", `g=0` degenerate note) match the actual code; build/hash claims unverifiable read-only — P2-2 |

## 3. Detailed Findings

- **P0: None**
- **P1: None**
- **P2:**
  - `P2-1` — `Ground0PolyTr.lean` (`rem720_no_trace_preserving_product_exists`): the `hpreserve` hypothesis's non-vacuity is only implicit (derivable from `traceProd_yThenOne_child0_eq` + `traceProdSnd`) but no standalone theorem states it. Cosmetic; the universal theorem itself is correct.
  - `P2-2` — `RECEIPT.md`: build/execution/hash claims (`lake build RC=0`, `leanchecker`, `sha256sum 10/10 OK`, stdout SHA-256) could not be independently confirmed under the read-only constraint; file contents themselves are fully consistent with those claims.

No vacuous theorems, degenerate definitions, missing preconditions, overclaims, or AST-hygiene gaps were found in any of the 12 files.

---

## Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`, Eastern / DeepSeek)

- **Invocation:** `ext_worker_run.py --cli hermes --read-only --model deepseek/deepseek-v4.1-flash-1017 --timeout 600 --scope pure-lean` (`hermes chat --query-file ... --oneshot -Q --max-turns 48 --run-budget 600 --in ... -m deepseek/deepseek-v4.1-flash-1017`)
- **Telemetry:** `rc=0`, `elapsed=235.9s`, `session_id=local-3fe10ca4af1ec1dee0fbefeeebdb7960da9546a3c5715798248a4023b213ed2a`, `homing=ORBITING p_fail=0.22 score=+0.56 (0.3ms)`
- **Raw Log / Critique:** `hermes.log` (`15,871 B`, `sha256:c2d21f375be7fc8fa840d112a31041682da3f253a986a87d8d59f9783e23ea1a`)
- **Summary Verdict:** **`PASS`** (`P0: 0 | P1: 0 | P2: 10`)

### Verbatim Critique (Panel B)

READ-ONLY STATIC AUDIT — `ground0-para-polytr`

EXECUTION BOUNDARY (stated up front)

Nothing was executed. Under the read-only single-agent constraint I did not run:

  - `lake build` — so no independent type-checking; all Lean claims below are
    static (statement fidelity, non-vacuity, hand-derivation, proof-shape
    plausibility), not kernel-confirmed.
  - `leanchecker --fresh` — the "independent kernel replay" (RECEIPT.md:14-18)
    was not reproduced; axiom-independence rests on `axioms.log` being genuine.
  - `python3 verify_para_polytr.py` / `python3 -m unittest test_para_polytr.py`
    and the 3x `-I` CLI parity run — so the claimed stdout hash
    (b3b45a6b…, 1,824 B, RECEIPT.md:45) was not reproduced; I re-derived every
    numeric witness by hand instead.
  - `sha256sum -c SHA256SUMS` — file hashes, the SHA256SUMS self-hash
    (6529f276…, RECEIPT.md:51) and the "LF-only, 0 \r" byte claim are unverified.
  - `aletheia audit-check` (RECEIPT.md:50) — not available here.

Everything below was read directly: all 12 files, 3 Lean modules in full
(1,701 + 1,839 + 1,299 lines), both Python files in full, `VerifyAxioms.lean`,
`axioms.log`, and the metadata. Counts and hygiene scans were done with
read-only regex reads.

====================================================================
1. OVERALL VERDICT
====================================================================

  PASS  —  P0: 0  |  P1: 0  |  P2: 10 scoped observations

  PASS is conditional on the unexecuted build/kernel replay: I found no false
  statement, no unsatisfiable-but-asserted hypothesis, no vacuous "headline"
  theorem, no AST-hygiene violation, no non-Init import, and no declaration
  drift between the three modules and `VerifyAxioms.lean`/`axioms.log`.

====================================================================
2. MODULE-BY-MODULE AUDIT MATRIX
====================================================================

Component                          | Claim                       | Static result
-----------------------------------|-----------------------------|-------------------------------
lean-toolchain:1                   | pin v4.36.0                 | OK, single line
lake-manifest.json:3               | "packages": []              | OK — zero deps
lakefile.toml:1-15                 | 4 lean_libs, no exe         | OK; VerifyAxioms is a target
`^import` in *.lean               | sibling modules only        | OK: ParaOptic/PolyTr import
                                   |                             | nothing; PCWSC imports the two
                                   |                             | siblings; VerifyAxioms imports 3
                                   |                             | None (zero total)
Mathlib / GPL-AGPL / host paths    | zero                        | OK — 4 hits total, all prose
                                   |                             | in RECEIPT.md / headers
`axiom|opaque|unsafe|partial|`     | zero in code                | OK — 3 hits, all comments
`extern|implemented_by|set_option` |                             |
`sorry|admit|native_decide`        | zero in code                | OK — "admit(s)" only in English
                                   |                             | doc-comments (PolyTr:1230,1336;
                                   |                             | PCWSC:929)
`Classical.|propext|Quot.sound|`   | zero in code                | OK — doc-comments only
`funext`                           |                             |
`norm_num|linarith|omega|simp|`    | zero                        | OK — proofs use only rw/
`decide|ring|aesop`                |                             | induction/cases/exact/rfl/change
`^theorem ` counts                 | 146 / 104 / 85 = 335        | OK — exact match (search count)
VerifyAxioms.lean:10-344           | 335 `#print axioms`, 1:1    | OK — 335 lines, in file order;
                                   |                             | no `private` theorem exists, so
                                   |                             | no unprinted theorem can hide
axioms.log:1-335                   | 335x literal "does not      | OK — every line matches the
                                   | depend on any axioms"       | phrase; no sorryAx/propext/choice
Ground0ParaOptic.lean              | ZDiff/Int, QPair, Vec/Mat,  | PASS w/ notes P2-5, P2-10;
                                   | null-proj, Optic/ParaLens,  | all numeric witnesses re-derived
                                   | gd, Nash, PC-WSC            | by hand and correct
Ground0PolyTr.lean                 | FinPoly(+coprod/prod/      | PASS w/ notes P2-1, P2-4;
                                   | tensor), FinPolyTree +      | coproduct UP genuinely proved at
                                   | coproduct UP, Rem 7.20,     | depth k+1; 1440/10/2 counts and
                                   | Thm 8.21 UTree, OrgTr       | Rem 7.20 countermodels confirmed
Ground0PCWSCFunctor.lean           | QNonNeg, compiler chain,    | PASS w/ notes P2-2, P2-3;
                                   | drift bounds, obstruction   | 217/240, 91809, 3x3 cert verified
                                   | duality                     | by hand
verify_para_polytr.py              | exact int/Fraction, 0 float,| PASS w/ notes P2-6..P2-8;
                                   | 0 ast.Div, no bare assert   | witnesses match Lean numerically
test_para_polytr.py                | 12 tests, 9 negatives, CLI  | PASS — 12 methods confirmed; each
                                   |                             | negative raises for the stated
                                   |                             | mathematical reason
RECEIPT.md                         | 335/335, 146/104/85, 217/240| Accurate except scope nuances in
                                   | 91809, 10/10, 16/16, 1440   | P2-1/P2-2; every number I could
                                   |                             | re-derive is correct

Key hand-verifications performed (no execution):

  - 146/104/85 = 335 theorems; `axioms.log` 335 lines, exact phrase, and
    block-for-block in the same order as the source (checked ~120 consecutive
    declarations across all three modules, e.g. ParaOptic log 14-63 vs
    lines 118-665 in exact order). No duplicates observed.
  - `gd_quadratic_strict_descent` (ParaOptic:1334-1395): r' = (d−k)r with
    k = a‖x‖²; hypotheses force k ≥ 1 and 2d−k ≥ 1, and r ≠ 0 ⇒ r² ≥ 1, so
    (dr)² − (r')² = k(2d−k)r² ≥ 1. The stated inequality (r')²+1 ≤ (dr)² is
    true, hypotheses are simultaneously satisfiable (d=2,a=1,x=[1,1],w=[1,2],
    y=1 ⇒ k=2, 3 ≤ 4, r=2), witness r=2→r'=0, 1 ≤ 16 confirmed.
  - 2x3 PC-WSC witness (ParaOptic:1676-1699): g=[1,1,0], ‖g‖²=2, ΔW rows
    [1,0,2]/[0,1,-1] ⇒ P_null rows [1,−1,4]/[−1,1,−2]; benign W_eff g = [1,1]
    (matches base); target t=[1,−1,1] gives [7,−5] and base gives [1,−1]. Exact.
  - 4-layer drift (PCWSC:629-645): 1/8+1/6+5/16+3/10 = (30+40+75+72)/240 =
    217/240; `rfl` closes it only because 43400·240 = 217·48000 = 10,416,000.
    Correct.
  - Obstruction witnesses (PCWSC:1197-1226): C0=[1,1,0], C1=[0,1,1] ⊥ [1,−1,1];
    ΔW row0 = 101·v ⇒ eval out = 303, ‖·‖² = 303² = 91809 ≥ 101. Correct.
  - `exists_nonzero_nullvec_of_rows_lt_cols` (PCWSC:931-991): induction is
    sound — zero-row case recurses on m rows×n+1 cols; pivot case eliminates
    with a = r0 p, lifts u via v(skip j) = a·u_j, v_p = −Σ r0(skip)·u, giving
    r0·v = a·(−Σ r0 u) + a·Σ r0 u = 0 and, for other rows,
    row·v = −row_p Σ r0 u + a Σ row(skip)u = (elimRow)·u = 0; nonzero because
    a ≠ 0 and u_{j0} ≠ 0. Genuine fraction-free elimination, not vacuous.
  - Coproduct cardinalities: Hom(coprod(y⊳1, y²⊳(1,0)), y⊳1) = 2,
    Hom(…, y⊳1 + y⊳1) = 8, with Hom(p,r)·Hom(q,r) = 1·2 = 2 and 2·4 = 8 ⇒
    "10/10 mediator/pair" count is internally consistent; y²⊳(1,0)→y⊳1 = 2
    homs; depth-1 Thm 8.21 cardinality = 6·2·20·6 = 1440, matching RECEIPT:47.
  - Rem 7.20: traceProd 2 (y⊳1)(y⊳1) has root y×y (dirs 1+1) and both
    one-step children contain a live y factor, so Hom(y⊳1, ·) is empty in both
    direction branches — `rem720_traceProd_no_hom_yThenOne` is a real
    countermodel, and `branchProd_discards_snd` shows the discarding variant.
  - ExtEquiv (PolyTr:739-751) is inhabited at every type (`refl` proved), so
    `coprodElim_inl/inr/uniq` are not vacuous; uniqueness is stated up to a
    genuine equivalence relation (refl/symm/trans all proved without funext).
  - Python: `verify_gd_step` overshoot (α=3/2) gives r=2→r'=−4 (16 > 4) ⇒
    non-descent; `verify_pcwsc_seq_drift(216/240)` fails 217/240 > 216/240;
    `custom_nullvec=[1,0,0]` fails C0·v=1; I3 with k=3 fails 3<3. Each of the
    9 negative controls fails at the intended invariant.

====================================================================
3. DETAILED FINDINGS
====================================================================

P0: None.
P1: None.

P2 (scoped; none block acceptance):

P2-1  PolyTr:1319-1334 — `rem720_no_trace_preserving_product_exists` is
      conditional on a strong `hpreserve`: the π₁-child must already receive a
      morphism into `yTree1`. Combined with any `h : yThenOne → X` this is
      contradicted at depth 1 by composing `h.2` with `ψ`
      (`oneTree1_to_yTree1_empty`), i.e. it is essentially
      `rem720_universal_product_forces_discard` (PolyTr:1338-1345) restated.
      The name "universal non-existence" is grander than the content; the
      unconditional load-bearing result is the concrete
      `rem720_traceProd_no_hom_yThenOne` (PolyTr:1231) +
      `rem720_traceProd_not_universal` (1248). RECEIPT:33 does disclose the
      predicate, so this is naming/scope, not an overclaim.
      Minimal fix (optional): rename to
      `rem720_no_product_retaining_second_factor`, or state a dichotomy
      theorem "receiving yThenOne ⇒ π₁-child has no yTree1 morphism ⇒ not a
      product" by chaining 1338 and 1231.

P2-2  PCWSC:382-395, 512-531 — the drift/`LayerContract` layer is entirely
      conditional: no `DriftMetric` instance and no proof that any
      `CompiledLayer` satisfies its `LayerSpec` exists anywhere in the file.
      `CompiledLayer.spec` and `.org` (PCWSC:229-235) are unconstrained payload.
      So "end-to-end compiler soundness" (RECEIPT:40) is soundness *given* a
      per-layer contract, not a theorem about the compiler. RECEIPT names
      `LayerContract` as a hypothesis-carrying structure, so this is framing
      rather than a false claim.
      Minimal fix (optional): add one instantiated example (`dist x y :=
      qnnZero`, `K = 1`, `e = 0`) and/or a lemma deriving `LayerContract` for
      a concrete `pcwscLayerLens`; or reword to "conditional drift soundness".

P2-3  PCWSC:229-235, 267-273 — `CompiledLayer.org` is an `OrgCoalition` over
      `homPoly 2 2` that has no coherence theorem linking it to `(W0, delta)`
      or to `spec`; `chainOrgStep` evolves the automata on a state list
      independently of `chainCompFwd`. The bundling is honest in the docstring
      but the two halves are formally unrelated.

P2-4  PolyTr:1443-1614 — `UTree k` has no truncation functor or projection
      morphisms, so "tower" / "inverse limit" is aspirational; the adjunction
      is proved at each fixed `k` (roots are closed by `rfl`—genuine
      definitional uncurry∘curry). RECEIPT:34 discloses exactly this gap.

P2-5  ParaOptic:1052-1260 — every `optic_*`/`para_*` bicategory law
      (identity, associativity, reparam identity/composition, horizontal
      reparametrization, monoidal interchange, coend slide) is closed by
      `rfl`. They are true by construction of `Optic.comp`/`ParaLens.comp`,
      so they certify the concrete model, not 2-cell coherence. Not a defect,
      but "exact ... laws" (RECEIPT:24) means "definitional", not "derived".

P2-6  verify_para_polytr.py:1134-1140, 1120-1131 — `main()` discards
      `parser.parse_args(...)` so `--check` is decorative (behaviour is
      unconditional), and `"overall_pass": True` is a literal, not a
      computed aggregate (it is only reachable when no `check_cond` raised).
      Minimal fix: `args = parser.parse_args(argv)` and derive
      `overall_pass` from collected per-section booleans.

P2-7  verify_para_polytr.py:1017-1043, 1065-1070 — `verify_obstruction_duality`
      hardcodes a two-row `delta_w` and asserts `cal_out == [0, 0]`, whereas the
      Lean theorem is general in `M`. Also `ERR_NULLSPACE_FULL_RANK_IMPOSSIBLE`
      is raised for the *precondition* `N_cal ≥ K` (line 1021), which is a
      precondition error, not an impossibility proof. Minimal fix: pass `M` and
      size `delta_w` accordingly; use a distinct `ERR_PRECOND_NCAL_LT_K` code.

P2-8  verify_para_polytr.py:659-660, 672-673 — `tree_curry` divides by
      `p_dir_cnt` and looks up `hom_idx[f_key]`. Division is safe only because
      a zero `p.dir` forces an empty direction loop (an implicit invariant), and
      a mismatch in `enum_poly_homs` ordering would raise a raw `KeyError`
      instead of a coded `VerificationError`. Minimal fix: guard
      `p_dir_cnt == 0` explicitly and wrap the lookup in `check_cond`.

P2-9  SHA256SUMS:1-10 — the manifest covers the 10 artifacts but not
      `RECEIPT.md` or `SHA256SUMS` itself, so the receipt's own content and the
      self-hash claim (RECEIPT:51) are outside the integrity envelope.
      Low risk; optionally add `RECEIPT.md`.

P2-10 ParaOptic:1602-1631 — `pcwsc_bwd_param_benign_orth` is near-definitional
      (the backward map *is* `matNullProj`, so orthogonality is by construction)
      and `pcwsc_gd_preserves_benign_fwd` holds for *any* `ΔW` because it is
      `pcwsc_fwd_benign_invariant` re-applied. `pcwsc_gd_preserves_benign_orth`
      does carry a real hypothesis (`horth` on the incoming `ΔW`) — but it
      *preserves* rather than *establishes* the benign-nullspace invariant;
      no theorem shows the invariant holds for an arbitrary initial `ΔW`
      (it does not). Consider stating explicitly "starting from a benign-
      orthogonal `ΔW`" wherever the invariant is claimed.

Note on a check I initially doubted and then resolved: the RECEIPT's
"depth-1 cardinality 1440" (RECEIPT:47) is correct — per source position the
option count is `p.dir^q.dir` summed over target positions, giving
6·2·20·6 = 1440 for `r=[1,2]`, `p=[2,1]`, `q=[1,2]`. Likewise the "10/10"
coprod figure is `2 + 8` enumerated mediators (= pairs, by the bijection),
not `2 + 4`.

====================================================================
BOTTOM LINE
====================================================================

The formalization is what it says it is: pure `Init` Lean 4.36.0, zero
dependencies, 335 public theorems with a 1:1 in-order axiom log, no `sorry`/
`axiom`/`Classical`/`funext`/`propext`/`native_decide` anywhere in proof code,
and every headline number (217/240, 91809, 7/−5, 2/8/10, 1440) re-derived by
hand and correct. The coproduct universal property — the item flagged as the
prior P1 — is genuinely proved at arbitrary depth `k+1` with real beta-laws and
non-vacuous extensional uniqueness. The residual issues are scoping and
packaging (conditional drift contract, near-definitional bicategory laws,
strong `hpreserve`, decorative CLI flag), none of which invalidate a theorem.
The one thing this audit cannot supply is what only execution could: a fresh
`lake build`, a `leanchecker` replay, and a rerun of the Python suite/hashes.

session_id: local-3fe10ca4af1ec1dee0fbefeeebdb7960da9546a3c5715798248a4023b213ed2a
