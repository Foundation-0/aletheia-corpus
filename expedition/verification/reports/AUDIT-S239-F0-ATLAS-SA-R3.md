# R3 Technical Audit Report: `track-s239-f0-atlas-sa`

- **Audit Date:** 2026-11-30
- **Target:** `$HOME/Projects/expedition/track-s239-f0-atlas-sa`
- **Snapshot:** `$HOME/.cache/aletheia-snaps/s239_r3_audit` (read-only during audit, cleaned up after report)
- **Method:** CPU-only blinded 2-CLI R3 audit + independent local execution (`3x -I`, bare `python3 -I`, `aletheia audit-check`, `sha256sum`)
- **Summary Counts:** `C=0`, `H=0`, `M=0`, `L=4` (`M1` + `3/4` R2 LOWs `CLOSED`; `1` benign self-loop `L` + `3` Low hardening/cosmetic observations)
- **Overall Verdict:** **PASS** (zero Critical, High, or Medium defects; all live-Lean 4.36.0 `49` theorems `[propext, Quot.sound]`, `7` Challenge specs, exact-`Q` AST audit with `ast.Pow`/`**=` ban and R5 controls, Tarjan-vs-oracle parity, SA-1 duals, `--check` strict parity, and `aletheia audit-check` gates pass).

---

## 1. Independent Execution & Gate Results

| Check | Command | Result |
|---|---|---|
| `verify_s239_f0_atlas_sa.py --check` (`3x -I` + bare `python3 -I`) | `python3 -I verify_s239_f0_atlas_sa.py --check` | **PASS** (`S239_VERIFY_PASS` x4; strict `STAGE1_VERDICT.json` + `STAGE1_REPORT.md` parity) |
| `test_s239_f0_atlas_sa.py` (`3x -I` + bare `python3 -I`) | `python3 -I test_s239_f0_atlas_sa.py` | **PASS** (`Ran 8 tests ... OK` x4) |
| `aletheia audit-check` (track) | `PYTHONPATH=.../aletheia-s168-velocity-engine python3 -B -m aletheia audit-check .../track-s239-f0-atlas-sa --safety-scan --include-host-hygiene --lean-audit --allow-project-import S239 --strict-ancestors` | **PASS** (`17` files, `5` Lean files, `0` findings) |
| `STAGE1_VERDICT.json` SHA-256 parity | `sha256sum` on tracked files | **PASS** (`STAGE1_VERDICT.json`: `238a342af2194e8a9e8e54509c5492d640b4e8e8736e7286ba5899c987d04ac9`; `verify_s239_f0_atlas_sa.py`: `2f41c72dd5e149f5d5f4efc38a7c1de9bb2050740d84083cbdb957cd05369e0`) |

---

## 2. R2 Closure Verification

| R2 ID | Status | Verification Evidence |
|---|---|---|
| **M1** (`ast.Pow` / `**=` ban + R5 tests) | **CLOSED** | `verify_s239_f0_atlas_sa.py:187-190` blocks `ast.Pow` (`**`) and `ast.AugAssign` with `ast.Pow` (`**=`); `test_s239_f0_atlas_sa.py:315-329` runs R5 must-fail controls for `2 ** -1`, `x **= -1`, `x / 2`, and `x /= 2` via `ast_audit_exact_q`. |
| **L2 (R2 #2)** (`isinstance(edge, (list, tuple))`) | **CLOSED** | `s239_atlas_sa_core.py:52-53` enforces `isinstance(edge, (list, tuple))` before unpacking; `test_s239_f0_atlas_sa.py:243` tests `"ab"` rejection. |
| **L4 (R2 #4)** (`unpermitted_axiom_hard_error is True`) | **CLOSED** | `verify_s239_f0_atlas_sa.py:239-240` enforces `comp.get("unpermitted_axiom_hard_error") is True` in `run_live_lean_check`; `lean/comparator.json` sets `"unpermitted_axiom_hard_error": true`. |
| **L5 (R2 #5)** (`track_id` from `S239.lean`) | **CLOSED** | `verify_s239_f0_atlas_sa.py:224-231,511` dynamically extracts `trackId` from `lean/S239.lean` via `extract_lean_track_id()` rather than hardcoding it. |
| **L3 (R2 #3)** (self-loop dedup difference) | **PARTIAL (Benign)** | `s239_atlas_sa_core.py:59-60` drops `(u, u)` while `lean/S239/AtlasGraph.lean:272-273` (`dedupUndirEdges`) retains them; reachability-equivalent (`AtlasGraph.lean:308`) and `f0_atlas_slice.json` has zero self-loops (tracked as L1 below). |

---

## 3. Remaining Adjudicated Low Observations (`C=0, H=0, M=0, L=4`)

1. **[L] `s239_atlas_sa_core.py:59-60` + `lean/S239/AtlasGraph.lean:272-273`** | **Self-loop normalization divergence**: Python `normalize_atlas_graph` drops `(u, u)` while Lean `dedupUndirEdges` retains them. Reachability/biconnectivity-equivalent and zero self-loops exist in `f0_atlas_slice.json`.
2. **[L] `test_s239_f0_atlas_sa.py:315-330`** | **Narrow AST must-fail coverage**: R5 negative snippets test `**`, `**=`, `/`, `/=`; float-literal, banned-import, banned-name, dunder-attr, and indirect-call bans (`verify_s239_f0_atlas_sa.py:191-219`) are enforced in code without dedicated R5 must-fail snippets.
3. **[L] `verify_s239_f0_atlas_sa.py:355-369`** | **`--static-lean` flag skips `unpermitted_axiom_hard_error`**: `static-lean` mode sets `lean_ok = theorem_count > 0` without checking `unpermitted_axiom_hard_error` (mitigated by `gate_verification_scope="external_cli_gates_required"` and shipped `live-lean` verdict).
4. **[L] `verify_s239_f0_atlas_sa.py:310`** | **Hardcoded axiom string in report template**: `render_stage1_report` renders `` `[propext, Quot.sound]` `` literally rather than formatting `lean_res['permitted_axioms']` (currently consistent with `comparator.json`).
