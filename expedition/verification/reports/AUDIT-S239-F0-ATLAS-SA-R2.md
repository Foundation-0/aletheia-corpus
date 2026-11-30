# R2 Technical Audit Report: `track-s239-f0-atlas-sa`

- **Audit Date:** 2026-11-30
- **Target:** `$HOME/Projects/expedition/track-s239-f0-atlas-sa`
- **Snapshot:** `$HOME/.cache/aletheia-snaps/s239_r2_audit` (read-only during audit, cleaned up after report)
- **Method:** CPU-only blinded 2-CLI R2 audit + independent local execution (`3x -I`, bare `python3 -I`, `aletheia audit-check`, `sha256sum`)
- **Summary Counts:** `C=0`, `H=0`, `M=1`, `L=4` (`15/16` R1 findings `CLOSED`, `M1` `PARTIAL`)
- **Overall Verdict:** **PASS** (zero Critical/High defects; all live-Lean 4.36.0 `49` theorems `[propext, Quot.sound]`, `7` Challenge specs, exact-`Q` SA-1 duals, Tarjan-vs-oracle parity, R5 must-fail controls, `--check` strict parity, and `aletheia audit-check` gates pass; 1 Medium AST-operator hardening item remains).

---

## 1. Independent Execution & Gate Results

| Check | Command | Result |
|---|---|---|
| `verify_s239_f0_atlas_sa.py --check` (`3x -I` + bare `python3 -I`) | `python3 -I verify_s239_f0_atlas_sa.py --check` | **PASS** (`S239_VERIFY_PASS` x4; strict `STAGE1_VERDICT.json` + `STAGE1_REPORT.md` parity) |
| `test_s239_f0_atlas_sa.py` (`3x -I` + bare `python3 -I`) | `python3 -I test_s239_f0_atlas_sa.py` | **PASS** (`Ran 8 tests ... OK` x4) |
| `aletheia audit-check` | `PYTHONPATH=.../aletheia-s168-velocity-engine python3 -B -m aletheia audit-check .../track-s239-f0-atlas-sa --safety-scan --include-host-hygiene --lean-audit --allow-project-import S239 --strict-ancestors` | **PASS** (`17` files, `5` Lean files, `0` findings) |
| `STAGE1_VERDICT.json` SHA-256 parity | `sha256sum` on all `16` tracked files | **PASS** (`16/16` hashes match) |

---

## 2. R1 Closure Verification (`15/16 CLOSED`, `1 PARTIAL`)

| R1 ID | Status | Verification Evidence |
|---|---|---|
| **H1** | **CLOSED** | `lean/S239.lean:1-4` imports all 4 submodules; `lean/S239/Challenge.lean:76-100` defines `7` specs; `verify_s239_f0_atlas_sa.py:125-139,235-237` typechecks `example : spec := @impl` live; `lean/comparator.json:56` sets `enable_nanoda=false`. |
| **H2** | **CLOSED** | `lean/S239/SheraliAdams142.lean:612-644` proves `sa_tree_soundness` from `is3APFree` + `treeCheck` alone (zero assumed bound); `:656-666` proves `sa1_bound_N11/N12/N14` via `rfl`; `49` theorems (`14` AtlasGraph + `7` AtlasTaxonomy + `28` SheraliAdams142) verified `[propext, Quot.sound]`. |
| **M1** | **PARTIAL** | `verify_s239_f0_atlas_sa.py:167-216` replaced denylist with structural allowlist (`ALLOWED_BUILTIN_CALLS \| local_defs`, `ALLOWED_ATTR_CALLS`, `BANNED_NAMES`, `ast.Div`, `float`/`complex` literals, `fractions.Fraction`-only imports), but `ast.Pow` (`**`) is unaudited (see Medium #1 below). |
| **M2** | **CLOSED** | `verify_s239_f0_atlas_sa.py:386-405` & `test_s239_f0_atlas_sa.py:136-148` exercise `propagate_retractions` on `f0_atlas_slice.json` (clean + simulated `portal:P001` retraction) against oracle. |
| **M3** | **CLOSED** | `STAGE1_REPORT.md:10-21` & `STAGE1_VERDICT.json:31-112` accurately distinguish `N=10` (`166/29 > 40/7`, `le_4n_7=False`), `N=11..18` (`r3_exact` vs `4N/7`), and `N=21` (`r3_exact=null`/`N/A`). |
| **M4** | **CLOSED** | `verify_s239_f0_atlas_sa.py:491` computes `overall_pass` as gate conjunction; `:296-299,338-352` disclose `static-lean` `None` fields; `:376-383` & `:123,438-439` enforce golden F0 (`30/48/1/9/4`) and `r3(N)` assertions. |
| **M5** | **CLOSED** | `s239_atlas_sa_core.py:61-64` and `lean/S239/Challenge.lean:73-74` + `lean/S239/AtlasGraph.lean:272-311` canonicalize unordered edges `(min, max)` and prove `dedupUndirEdges_preserves_reachability`. |
| **M6** | **CLOSED** | `s239_atlas_sa_core.py:7-9,170-207` include `"COMPROMISED"` in `VALID_EPISTEMIC_STATUSES`; `test_s239_f0_atlas_sa.py:132-134` asserts re-feed idempotence. |
| **M7** | **CLOSED** | `s239_atlas_sa_core.py:291-331` validates tag arity, index bounds, and 3-AP condition before `if num == 0: continue` at `:329`. |
| **M8** | **CLOSED** | `oracle_s239_independent.py:93-208` enforces strict `int` types, `0 <= i < j < N`, `b - a == c - b`, and tag arity with zero shared imports from core. |
| **L1** | **CLOSED** | `s239_atlas_sa_core.py:329-331,383` increments `nonzero_count` only after skipping `num == 0`. |
| **L2** | **CLOSED** | `verify_s239_f0_atlas_sa.py:255-271` parses both `#print axioms` output forms and asserts `parsed_theorems == set(theorems)` across all `49` theorems. |
| **L3** | **CLOSED** | `verify_s239_f0_atlas_sa.py:518,526-534` implements `--check` with `_strict_json_eq` and `STAGE1_REPORT.md` text parity. |
| **L4** | **CLOSED** | `test_s239_f0_atlas_sa.py:171-202` exercises all `6` SA-1 constraint kinds (`ap`, `y_le_xi`, `y_le_xj`, `McCormick`, `sa_xk`, `sa_1mxk`). |
| **L5** | **CLOSED** | `lean/S239.lean:17` `trackId` matches `track-s239-f0-atlas-sa`; `verify_s239_f0_atlas_sa.py:471-488` hashes all `16` tracked files including `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`. |
| **L6** | **CLOSED** | `s239_atlas_sa_core.py:18-34` validates non-empty string alias targets and uses an iterative loop (no recursion). |

---

## 3. New / Remaining Adjudicated Findings (`C=0, H=0, M=1, L=4`)

### Medium (`M=1`)
1. **[M] `verify_s239_f0_atlas_sa.py:181-216`** | **Unaudited `ast.Pow` (`**` / `**=`) exact-`Q` escape**: `ast_audit_exact_q` blocks `ast.Div`, `float`/`complex` literals, and the `pow` builtin, but does not block `ast.Pow` (`**`) or `AugAssign` `**=`, allowing `2 ** -1` to produce `float(0.5)` from pure `int` operands.

### Low (`L=4`)
2. **[L] `s239_atlas_sa_core.py:51-55`** | **Edge container type check**: `normalize_atlas_graph` checks `len(edge) != 2` without verifying `isinstance(edge, (list, tuple))`, so a 2-character string `"ab"` would unpack as `('a', 'b')`.
3. **[L] `s239_atlas_sa_core.py:59-60` + `lean/S239/AtlasGraph.lean:272-273`** | **Self-loop dedup difference**: Python `normalize_atlas_graph` drops self-loops `(u, u)`, whereas Lean `dedupUndirEdges` retains them (reachability-equivalent, not strict edge-list parity).
4. **[L] `lean/comparator.json:56-57` + `verify_s239_f0_atlas_sa.py:278,347`** | **Informational comparator flags**: `enable_nanoda` and `unpermitted_axiom_hard_error` are not executed/read directly by `verify_s239_f0_atlas_sa.py` (though unpermitted axioms do hard-error in `run_live_lean_check`).
5. **[L] `verify_s239_f0_atlas_sa.py:494`** | **Hardcoded `track_id`**: `"track-s239-f0-atlas-sa"` is hardcoded in `build_verdict` rather than extracted from `lean/S239.lean:17` (guarded indirectly via `sha256` under `--check`).
