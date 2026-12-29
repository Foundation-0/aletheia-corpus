# Blinded 7-Gate Independent Audit: FMM Integrality Rigidity (Init-only Lean 4.37.1)

VERDICT: PASS

Audit of `deliverable/` assembled fresh from `work/` via `assemble.sh`; all gates run in an
isolated copy under a cache snapshot dir (removed afterwards). No files in `deliverable/`
were mutated during the audit.

## Gate summary

| Gate | Result | Key evidence |
|------|--------|--------------|
| 1 Checksum & clean tree | PASS | 20/20 SHA256SUMS OK in isolated copy; 0 `.lake/`, 0 `__pycache__`, 0 stray files; `lean-toolchain` = `leanprover/lean4:v4.37.1`; `lake-manifest.json` packages = `[]` (Init-only, zero external deps) |
| 2 Clean build + fresh kernel check | PASS | `lake build --wfail`: exit 0, 29 jobs, 2m09s, zero warnings; `leanchecker --fresh FmmRigidity`: exit 0, 2m55s; `leanchecker --fresh AxiomAudit`: exit 0 |
| 3 Axiom & trust boundary | PASS | `AxiomAudit.lean`: 508 declarations checked, axioms used = `[propext, Quot.sound]` only; all 19 main theorems depend on `[]`/`[propext]`/`[propext, Quot.sound]`; grep for `sorry`/`admit`/`axiom`/`unsafe`/`implemented_by`/`native_decide`/`ofReduceBool`/`trustCompiler`/`Classical.choice`/`extern`: only doc-comment mentions, zero code occurrences |
| 4 Non-vacuity & soundness | PASS | Independent exact-rational Python re-verification: 37/37 checks pass (details below) |
| 5 Prose gate | PASS | 0 failures, 0 warnings on README.md + PR_BODY.md |
| 6 Hygiene & licensing | PASS | 0 `/home/` leaks, 0 internal IDs, 0 secrets, 0 model/vendor/CLI names; Apache-2.0 `LICENSE.mat_mul` matches README/PR_BODY attribution (gsidebottom/mat_mul @ a39a5b6c) |
| 7 Cleanup & report | PASS | Snapshot dir removed; this report written |

## Counts

- SHA256SUMS entries: 20 (all verified OK, twice: in `deliverable/` and in the isolated copy)
- Lean source lines: 2492 across 14 files; build jobs: 29
- Declarations kernel-checked by `#audit_fmm`: 508; main theorems audited: 19
- Axioms anywhere in package: `propext`, `Quot.sound` only (0 `sorryAx`, 0 `Classical.choice`, 0 `ofReduceBool`, 0 custom axioms)

## Gate 4 detail (independent exact-rational cross-check, Python `Fraction`)

Parsed the Lean data files directly and re-verified, independent of the kernel:

- Shapes exact: u2/v2/w1 = 48x16; u1 = 40x9, v4/w2 = 40x18; A = 32 terms, B = 16 terms, disjoint and covering all 48; edges = 256, all A->B.
- (a) All 4096 `<4,4,4>` Brent equations hold exactly over Q with U=u2/2, V=v2/2, W=w1; all 2916 `<3,3,6>` Brent equations hold exactly with U=u1, V=v4/4, W=w2/2. No truncated/empty indices: zero-padding could not satisfy these equations, and list lengths match exactly.
- (b) `Gauge` = three `GL n R` structures (two-sided inverses over Q, fully general GL_4(Q)^3, NOT restricted to diagonal/unimodular) plus per-term scalars with product 1. `q444_integrality_rigidity_32` quantifies over all such gauges: `|I| + |I∩B| <= 32`, hence `|I| <= 32`, `>= 16` terms fractional, and `|I|=32 iff I=A`. Conflict graph re-verified: every A-term degree 8, every B-term degree 16, all 256 conflict-word traces = 1/2 (non-integral), so two conflicting terms cannot both be integral (six-word trace gauge invariance + Theorem 2).
- (c) `q444_rigidity_at_32` / `q444_equality_unimodular`: conclusion `ScalarUnimodular` = exists rational c with X = c . X0, X0 in GL_4(Z) (unimodular up to scalars). Independently re-verified all three modes: 16x16 basis matrices have two-sided integer inverses (basis*coeff = I = coeff*basis over Z), all 256 matrix-unit span equations per mode hold, all basis words use only A-terms. Bound sharpness re-verified: all A-term outer-product entries divisible by 4 (integral after /2,/2 scaling); no B-term is.
- (d) `q336_no_integral_term`: all 40 single-term traces tr(U V W) are exactly 3/2 or 5/4 (non-integral), gauge-invariant, so 0 of 40 terms can be integral under any invertible gauge. Confirmed.
- (e) `List.getD`: the package defines its own `lget` (core `List.getD` avoided because it uses `Classical.choice`). The only `.getD` is `Option.getD` in `Unimodular444.lean:120`, inside `decide +kernel`-checked certificates and case-split with `Option.getD_some` in proofs — no vacuous default reachable. `fin48` mod-48 wrapping is likewise only used inside kernel-decided certificates that were independently re-verified.

## Caveats (minor, non-blocking)

1. The Gate 2 command as briefed does not run as written: the resource-guard script rejects `--pool-wait` (valid flag is `--wait-seconds`), and `leanchecker --fresh AxiomAudit` fails until `AxiomAudit.olean` is produced (`AxiomAudit` is not a lake target; compiled manually via `lake env lean -o`). Package itself is fine; only the briefed invocation needed adjustment.
2. `q444_integrality_rigidity_32` states the stronger `|I| + |I∩B| <= 32` (double-counts B terms); the `|I| <= 32` corollary is explicit in the conjunction, so no overclaim.
3. "Unimodular normalizer" means unimodular up to rational scalars (`ScalarUnimodular`), exactly as documented in README — consistent, not an overclaim.
4. PR `Foundation-0/math0#438` (OPEN, `feat/fmm-integrality-rigidity`) already has `studies/fmm-integrality-rigidity/` with `src/`, `schemes/` (incl. q444.json, q336.json), `results/`, `tests/`, licenses and a CI workflow, but NO Lean package directory — the deliverable integrates cleanly as a new subdirectory (e.g. `lean/`) with no path conflicts. Read-only check only; nothing pushed or modified.

## Fixes needed before shipping

None. Prose gate clean, hygiene clean, license attribution present. Optional: note in PR body that the Lean package adds a new `lean/` subdirectory under `studies/fmm-integrality-rigidity/`.
