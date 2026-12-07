# R1 Technical Audit Report: `track-s239-f0-atlas-sa`

- **Audit Date:** 2026-11-30
- **Target:** `$HOME/Projects/expedition/track-s239-f0-atlas-sa`
- **Snapshot:** `$HOME/.cache/aletheia-snaps/s239_r1_audit` (read-only during audit, cleaned up after report)
- **Method:** CPU-only blinded 2-CLI R1 audit + independent local execution (`3x -I`, bare `python3 -I`, `aletheia audit-check`, `sha256sum`)
- **Summary Counts:** `C=0`, `H=2`, `M=8`, `L=6`
- **Overall Verdict:** **PASS (with hardening items)** — all live-Lean 4.36.0 (`[propext, Quot.sound]`, 0 `Classical.choice`, 0 `sorryAx`), exact-`Q` SA-1 dual certificates (`N=10..18, 21`), Tarjan-vs-oracle parity, R5 must-fail controls, and `aletheia audit-check` gates pass; comparator wiring, Lean-side SA derivation, and AST allowlisting have non-blocking H/M hardening gaps.

---

## 1. Independent Execution & Gate Results

| Check | Command | Result |
|---|---|---|
| `verify_s239_f0_atlas_sa.py` (`3x -I` + bare `python3 -I`) | `python3 -I verify_s239_f0_atlas_sa.py` | **PASS** (`S239_VERIFY_PASS` x4; note `--check` flag not supported, uses default live-Lean mode) |
| `test_s239_f0_atlas_sa.py` (`3x -I` + bare `python3 -I`) | `python3 -I test_s239_f0_atlas_sa.py` | **PASS** (`Ran 8 tests ... OK` x4) |
| `aletheia audit-check` | `PYTHONPATH=.../aletheia-s168-velocity-engine python3 -B -m aletheia audit-check .../track-s239-f0-atlas-sa --safety-scan --include-host-hygiene --lean-audit --allow-project-import S239 --strict-ancestors` | **PASS** (`17` files, `5` Lean files, `0` findings) |
| `STAGE1_VERDICT.json` SHA-256 parity | `sha256sum` on all 12 tracked files | **PASS** (12/12 hashes match) |

---

## 2. Adjudicated Findings (`C=0, H=2, M=8, L=6`)

### High (`H=2`)
1. **[H] `lean/comparator.json` + `lean/S239.lean:10` + `lean/S239/Challenge.lean:6` + `verify_s239_f0_atlas_sa.py:93`** | **Comparator & `nanoda` gate**: `comparator.json` sets `challenge_module="S239.Challenge"`, `solution_module="S239"`, and `enable_nanoda=true`, but `S239.lean` imports no submodules, `Challenge.lean` contains only definitions (no theorem statements to compare), and `verify_s239_f0_atlas_sa.py` never invokes `nanoda` or statement-equivalence checking (only `lake build` + `#print axioms`).
2. **[H] `lean/S239/SheraliAdams142.lean:66-88`** | **Lean SA-1 scope gap**: `sa_dual_soundness_cleared` assumes `sumTo N (fun i => w i * x i) ≤ 4 * Int.ofNat N` as a hypothesis rather than deriving it from 3-AP / Sherali-Adams constraints, and `deg1_lp_fractional_two_thirds` proves constant-true `2 + 2 + 2 ≤ 2 * 3` plus `sumTo N (fun _ => 2) = 2 * N`. (The actual `4N/7` SA-1 dual certificates are verified in exact-`Q` Python, not in Lean.)

### Medium (`M=8`)
3. **[M] `verify_s239_f0_atlas_sa.py:37-74`** | **AST audit is a denylist, not an allowlist**: `BANNED_CORE_MODULES` blocks 9 specific names/modules alongside `ast.Div` and `float` literals, leaving unlisted imports (e.g., `decimal`, `importlib`), `eval`/`exec`, and `complex` literals unblocked.
4. **[M] `f0_atlas_slice.json:8` + `verify_s239_f0_atlas_sa.py:178-187`** | **Atlas slice retraction not exercised**: `f0_atlas_slice.json` uses `"VERIFIED"` node statuses (a `DepStatus` value rejected by `VALID_EPISTEMIC_STATUSES` in `propagate_retractions`), and the verifier only runs `propagate_retractions` on a 3-node synthetic graph.
5. **[M] `STAGE1_REPORT.md:10` + `sa1_dual_certs.json`** | **SA-1 optimality label & finite `N` scope**: Dual-feasible objectives (`N=10..18, 21`, omitting `19, 20`) are labeled `SA-1 Optimum (Q)` without primal LP witnesses or optimality certificates (though dual upper bounds are exact).
6. **[M] `verify_s239_f0_atlas_sa.py:248-291`** | **Self-regenerating verdict & hardcoded static report**: `overall_pass: True` is hardcoded; `--static-lean` still writes `0` warnings / `0` `Classical.choice` / `0` `sorryAx` into `STAGE1_REPORT.md` despite `None` fields; no golden assertions on F0 counts (`30/48/1/9/4`) or `r3(N)`.
7. **[M] `s239_atlas_sa_core.py:85` + `lean/S239/AtlasGraph.lean:75`** | **Lean/Python graph-dedup & multigraph parity**: Lean `dedupEdges` treats `(a, b)` and `(b, a)` as distinct, whereas Python canonicalizes unordered pairs and collapses parallel edges in `tarjan_biconnectivity`.
8. **[M] `s239_atlas_sa_core.py:182`** | **Retraction output non-idempotence**: `propagate_retractions` outputs `"COMPROMISED"`, which is not in `VALID_EPISTEMIC_STATUSES`, so re-feeding output into `propagate_retractions` raises `ValueError`.
9. **[M] `s239_atlas_sa_core.py:285-288`** | **Zero-multiplier & tag-arity validation order**: `num == 0` entries are skipped before validating `kind`, index bounds, or 3-AP validity, and tag tuple arity is not explicitly checked.
10. **[M] `oracle_s239_independent.py:93-155`** | **Oracle input hardening & shared constraint transcription**: `oracle_verify_sa1_dual` omits index-range (`0 <= i < j < N`) and 3-AP (`b - a == c - b`) checks, and transcribes the same 6 constraint rules as core.

### Low (`L=6`)
11. **[L] `s239_atlas_sa_core.py:361`** | **`nonzero_multipliers` miscount**: Returns `len(cert_entries)` (which includes any `num == 0` entries skipped at line 286).
12. **[L] `verify_s239_f0_atlas_sa.py:115-120`** | **Axiom parser completeness**: `#print axioms` loop does not assert that all 30 theorem lines were parsed.
13. **[L] `verify_s239_f0_atlas_sa.py:132-135`** | **CLI flag mismatch**: `verify_s239_f0_atlas_sa.py` accepts `--static-lean` only (no `--check` flag).
14. **[L] `test_s239_f0_atlas_sa.py:154-174`** | **Synthetic constraint coverage**: `test_sa1_all_constraint_kinds_exercised` exercises `ap`, `y_le_xi`, `y_le_xj`, `McCormick` but omits `sa_xk` and `sa_1mxk` (covered via `sa1_dual_certs.json` in the preceding test).
15. **[L] `lean/S239.lean:12` + `verify_s239_f0_atlas_sa.py:232`** | **Track ID & hash scope**: `S239.trackId` is `"s239-f0-atlas-sa"` vs `"track-s239-f0-atlas-sa"` in `STAGE1_VERDICT.json`; `sha256` map omits `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`.
16. **[L] `s239_atlas_sa_core.py:25,57,96`** | **Minor defensive checks**: `resolve_alias_canonical` does not validate `nxt` is a non-empty string; `tarjan_biconnectivity` uses recursive DFS without `sys.setrecursionlimit` guard (safe for 30-node F0 slice).

---

## 3. Verified Components
- **Lean 4.36.0 (`lean/`)**: 30 theorems (`AtlasGraph` 11, `AtlasTaxonomy` 8, `SheraliAdams142` 11) match `comparator.json`; pure `Init`, 0 `sorryAx`, 0 `Classical.choice`, 0 warnings; all 3 `NonVacuity` witnesses are concrete and non-trivial.
- **Exact-`Q` SA-1 Duals (`sa1_dual_certs.json`)**: `N=10` (`166/29 > 40/7`, `le_4n_7=False`), `N=11..18, 21` (`4N/7`, `le_4n_7=True`) verified in exact `Fraction` arithmetic by both core and independent oracle.
- **F0 Atlas Slice (`f0_atlas_slice.json`)**: `30` nodes, `48` dedup edges, `1` component, `9` bridges, `4` articulation points; Tarjan == brute-force BFS oracle.
