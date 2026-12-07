# REVIEW-OPTIFAB-ISSUE14-GLM53 — Independent Cross-Family Formal & Python PR Review of `aska-physical/optifab` `Refs #14` (`zai-glm-5-3`)

- **Date:** 2026-11-25T08:51Z
- **Reviewer:** Zhipu **GLM 5.3** (`zai-glm-5-3` via `vibe 3.1.4`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`, `git status` clean)
- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/optifab-issue14-and-harness-fix/` (`HEAD 9ed6abc384ad161f6415bf9ff8b1478a11ce70b9`, branch `fix/issue14-lex-wellformed-asymmetric-gate-and-harness-len`, `16 files, +1163/-80`)
- **Verdict:** **`APPROVE`** — Clause-by-clause Lean 4 ↔ Python oracle parity exact (`lexImproves`, `accepts`/`design_step`, `WellFormedPlant` 23 conjuncts, `WellFormedGenome` 7 conjuncts, `posDiff`/`posDistSq`/`noNewExcess`, `gateAsymmetric`/`evolveAsymmetric`, `w`/`a` wire formats); fail-closed stdout length checks in `run_tests.py` & `verify.py` confirmed sound; `24/24` `comparator.json` ↔ `Spec.lean` theorems & `formal_sources_hash` exact; `test_issue14_and_harness.py` `10/10 OK` across all 3 `-I` modes + `must_fail_30` reproduced (`961695` / `1023079`). Only 5 minor non-blocking notes (`Main.lean` header doc for `w`/`a`, pinning new test file, deduplicating `lex_improves` in `oracle.py`, `wellFormedBool <-> WellFormed` Prop/Bool iff, `runAsymmetric` Python mirror).

---

# Verdict: APPROVE

Read-only review of `9ed6abc` vs `origin/main` complete. Git tree left clean (`git status --porcelain` empty at every checkpoint); all verification ran with `PYTHONDONTWRITEBYTECODE=1`, no repo files created, edited, or deleted.

## 1. Lean ↔ Python parity — exact

Every changed semantics point was compared clause-by-clause:

| Concept | Lean | Python | Result |
|---|---|---|---|
| `lexImproves` | `PlantGate.lean:237-241` | `oracle.py:216-223` | Match (`held<cand` ∨ (`=` ∧ headroom strictly wider)) |
| `accepts` wiring + refusal-name order | `PlantGate.lean:245-248`, `Main.lean:71-73` | `oracle.py:231-250` (`design_step`) | Match: `same → bounds → gate verdict → worse → headroom`, including the `worse`/`headroom` split falling out of `lexImproves` rejections |
| `WellFormedPlant` (23 conjuncts) | `PlantGate.lean:290-301` | `oracle.py:168-184` | Match, same order (`0<lo.pcm ∧ lo.pcm≤hi.pcm`, ppm caps at 1,000,000, `lowH≤hours`, etc.) |
| `wellFormedPlantBool` / `wellFormedGenomeBool` | `PlantGate.lean:313-337` | same functions | Bool checks mirror the Prop clauses exactly |
| `WellFormedGenome` | `PlantGate.lean:304-306` | `oracle.py:186-194` | Match (7 conjuncts, `floor > 0`) |
| `posDiff`/`posDistSq`/`noNewExcess` | `PlantGate.lean:341-355` | `oracle.py:45-55` | Match, including truncation on length mismatch (unreachable behind the shape check) |
| `gateAsymmetric` | `PlantGate.lean:384-399` | `oracle.py:57-73` | Match: `cost → budget → shape → (recovery: strict widen ∧ noNewExcess → okRecovery | noImprovement) → (distance) → ok`; `r<0` vs `0≤r` branch identical |
| `evolveAsymmetric`/`admitted` | `PlantGate.lean:402-405`, `:368-372` | `oracle.py:75-79` | Match (`ok`/`okRecovery` admitted) |
| `headroom` (incl. `[]→0`) | `PlantGate.lean:27-33` | `oracle.py:60` | Match |
| Wire format `w`/`a` lines vs parser | `oracle.py:200-214`, `82-89` | `Main.lean:99-105, 115-117, 38-46` | Match: 6-part `w` parsed via `plantOf pl [] lo hi` (fixed irrelevant to WellFormed), 3-part `a` as `[mode,x,budget,cost]`; `asymVerdictName` covers all 7 constructors |

## 2. Fail-closed stdout checks — correct

- `run_tests.py:202-209` `split_output_lines`: empty stdout → `[]`; strips at most **one** trailing newline, so `"ok 9\n\n"` yields `["ok 9",""]` — a spurious line, not a pass. `run_tests.py:211-217` zips then independently compares `len(out) != len(want)` and appends a `("output line count mismatch", ...)` failure. Extra lines, missing lines, blank lines, truncation mid-line, and empty-for-nonempty all fail. Covered by five dedicated tests (`test_issue14_and_harness.py:53-80`).
- `verify.py:1084-1087`: per-line replay now counts `abs(len(expected_lines) - len(out))` (the old code silently tolerated *extra* lines); `replay_expected` and `replay_lines` both iterate `ledger["entries"]` (`loop.py:171-181`), so the lengths are consistent. `verify.py:1089-1091` replaces `.strip()` (which masked blank/CRLF noise) with exactly-one-trailing-newline removal; empty stdout now also mismatches. Both fail-closed.

## 3. Formal soundness

- **Axiom/sorry hygiene**: zero `sorry`/`axiom`/`native_decide` in `Proofs.lean` and `Main.lean`; the 24 `sorry`s live only in the challenge file `Spec.lean` as documented. `comparator.json` permits only `propext`, `Quot.sound`, `Classical.choice`.
- **Consistency**: `comparator.json:theorem_names` == the 24 theorems declared in `Spec.lean` (verified programmatically, both directions). `bar.toml` code list (63 entries) resolves to real names in `PlantGate.lean`; the selective additions (`Genome.floor`, `AsymVerdict.ok/.okRecovery/.admitted`) correspond to projections the new *statements* mention literally.
- **Statement quality**: new theorems are meaningful. `tie_headroom_decay_refused` (Spec.lean:93-101) needs only the tie and non-widening, both satisfiable. `asym_gate_pure_safety_admitted` (Spec.lean:208-218) is the anti-vacuity leg for the asymmetric gate; `asym_gate_recovery_lyapunov_descent` (Spec.lean:219-228) — its `max 0 (-head)` strict-descent conjunct is mathematically implied by `head_base < 0 ∧ head_base < head_cand` (checked by hand on all sign cases). `loop_keeps_wellformed_physics` hypotheses (`WellFormedPlant`, `inBounds`, within-limit margins) are satisfiable on the pinned plant.
- **Proof structure** (`Proofs.lean`): all new proofs are honest case splits mirroring the definition (e.g. `asym_gate_ok_stays_within` :553-581 rejects each earlier verdict branch before concluding; `within_of_pos` :296-314 lifts `posDistSq ≤ r²` to `∀ x ∈ cand, x ≤ limit` via `headroom_le` — correct because positive moves above `r` would exceed the budget of squares, which is exactly what `le_of_sq_le` gives). `asym_run_safe_and_bounded` ( :664-705) maintains the within-limit invariant, which correctly makes `okRecovery` unreachable in the loop (headroom ≥ 0 by `headroom_nonneg`), and the count conjunct follows from `1 + (budget - cost) ≤ budget` with `cost ≥ 1`.
- **Certificate freshness**: recomputed `formal_sources_hash()` == `results/formal.json:sources_sha256` (`6b08…37f4`). TEST-RESULTS verdict counts sum exactly: gate 300,000; designs 100,000 (now with `headroom 2880`); asym 25,000; total 430,000. Controls `30/30` with the new `must_fail_30` present.

## 4. Verification executed (read-only)

- `test_issue14_and_harness.py`: **10/10 OK** under `-I -B`, `-I -O -B`, and `-I -B -W error`. The Lean binary is absent in this checkout, so the Lean-parity asserts self-skip by returning `None` (`test_issue14_and_harness.py:29-38`) — when the binary exists it hard-fails via `check=True`, so no fail-open path.
- Reproduced `must_fail_30` (`verify.py:1429-1439`) from the pinned `data/` inputs (sympy stubbed, unused by that path): all nine legs True, outage margins 961695 (in-limit), 1023079 (OOB) — matching the committed witnesses in `test_issue14_and_harness.py:216-218` and `run_tests.py:220-243`.

## Minor notes (non-blocking)

1. **Doc gap**: the `Main.lean` module header (lines 2-24) documents only `h`/`r`/`g`/`l` lines; the two new modes `w` (well-formedness) and `a` (asymmetric) that the harness exercises are undocumented in the header itself.
2. **Unpinned test file**: `tests/test_issue14_and_harness.py` is in neither `verify.py:47 FORMAL_SOURCES` nor `bar.toml [tests] files`, so edits to it invalidate no hash. It only ever adds coverage, so nothing is weakened — but the guarantee table in `formal/README.md` would be fully self-consistent if it were pinned.
3. **Duplicated tie-break logic**: `oracle.py:216-223` `lex_improves` restates the logic inlined in `design_step` (`oracle.py:241-250`) rather than being called by it. Identical today; a future edit could drift them. Lean `accepts` calls `lexImproves` (PlantGate.lean:248) so the Lean side has no such duplication.
4. **Prop/Bool gap**: `wellFormedBool` vs `WellFormed` is checked clause-by-clause identical but has no proved `Iff`; the `w`-line differential tests are the only mechanical link.
5. `runAsymmetric`/`asymAcceptedCount` (PlantGate.lean:407-417) have no Python run-level counterpart (only per-step `evolve_asymmetric`), so the loop-level asymmetric path is Lean-verified and per-step-differentially-tested, but not oracle-differentially-tested as a whole run — acceptable since the theorem carries the loop-level guarantee.

## Not verified here

`lake build`, `lake comparator --paranoid`, and the 430k-input `run_tests.py` were **not** re-run: they write `.lake` build artifacts and rewrite `TEST-RESULTS.md`, which the read-only constraint forbids. The evidence for those is the committed `BAR-REPORT.md` (24/24 theorems accepted under every bundled kernel, 2026-11-25) plus my independent confirmation that the source hash matches the certificate. If the proofs contained a `simp` failure, the certificate regeneration could not have produced the matching committed hashes, but I did not kernel-check them myself — worth a `lake comparator --paranoid` in CI before merge.
