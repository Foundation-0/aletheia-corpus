All 14 files read completely and every rational witness independently recomputed exactly. Rendering the R2 verdict.

---

# R2 Adversarial Re-Audit Verdict

## 1. Verdict

**PASS** — `P0: 0 | P1: 0 | P2: 0`

## 2. R1 Closure Matrix

| Item | Status | Evidence |
|---|---|---|
| `P1-1` Unicode ID coverage & 1-to-1 axiom alignment | **CLOSED** | `VerifyAxioms.lean:61-65` lists `NimbusSheaf.RatQ.lift₂`, `indOn₂`, `indOn₃` in the RatQ block; `verify_nimbus_sheaf.py` `_LEAN_ID_CONT` (`\u1d40-\u1d6a` etc.) captures subscript-2/3; `DECL_HEAD_RE`/`PRIVATE_DECL_RE`/`PRINT_AX_RE`/`zero_ax_re`/`dep_ax_re` all use `_LEAN_QUAL_ID`; counts 435/300 and 271/187 agree across `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `README.md`; R5 `T27` (verifier ~2740-2775) tests Unicode capture, `LEAN_INDENTED_DECL`, `LEAN_UNPARSED_DECL`, and incomplete `#print axioms` output |
| `P2-1` FD leak / double-close hygiene | **CLOSED** | `_open_dir_chain` (verifier ~460-485): `old_dfd = dfd; dfd = nxt; os.close(old_dfd)` swap-before-close + `except Exception` guarded `os.close(dfd)`; `safe_read_bytes` pre/post `fstat` dev/ino/size parity (`FSTAT_TOCTOU`); `safe_write_lf_utf8` `O_CREAT|O_EXCL|O_NOFOLLOW`, `fsync(fd)` + `os.replace` + `fsync(dfd)`; all with `O_DIRECTORY|O_NOFOLLOW` ancestor walk |
| `P2-2` CLI exit-code/docstring parity | **CLOSED** | Docstring `verify_nimbus_sheaf.py:22` states fail-closed codes; `main()` (end of file) returns `1` when `--static-lean` check fails or `overall_pass` false, `2` on `--generate` with `--static-lean` and on any `VerifierError`, `0` only on live pass |
| `P2-3` getattr/setattr/delattr AST ban | **CLOSED** | `BANNED_CALL_NAMES` (~1690) includes all three; `ast.Name` check bans bare references, folded-const and dynamic-arg getattr checked in `ast.Call`; R5 `T20` exercises folded + dynamic + aliased (`[getattr][0]`) forms |
| `P2-4`/`P2-6` Boundary note & comment cleanup | **CLOSED** | `StepanovWeilToy.lean:585-600` `power_tower_on_line_stable` carries explicit `eps = 0` zero-defect boundary doc contrasting `power_tower_amplification_threshold`; `kronecker_power_tower_witness_q` (`:725-758`) ends with clean doc comment, no stale fragments |
| `P2-5` Standalone scan / zero stray literals | **CLOSED** | `EXPECTED_PARENT_ANCHOR_SPEC` (verifier:50-56) keys are SHA-256 of filenames, values content hashes — no plaintext anchor names; `STANDALONE_FORBIDDEN_NEEDLES` built from concatenated fragments; `scan_standalone_no_internal_ids` walks the full tree via `os.walk(followlinks=False)` skipping only generated artifacts; R5 `T25` proves leak rejection |

## 3. New / Remaining Findings

- **P0:** None
- **P1:** None
- **P2:** None

Notes (non-defects): `STAGE1_VERDICT.json` contains the expedition `track` string and plaintext anchor filenames, but these live only in the *generated* artifacts which `scan_standalone_no_internal_ids` explicitly skips (`skip_generated=True`); the source tree itself is clean. `RatQ.inv` guards `inv 0 = 0` via `dite` on `a.num = 0` (`RatQ.lean:113-116`), quotient soundness rests on `Quot.sound`/`Quot.ind` only.

## 4. Verification Matrix

| # | File | Lines read | Cross-checks |
|---|---|---|---|
| 1 | `lean/lean-toolchain` | 1/1 | = `leanprover/lean4:v4.36.0` |
| 2 | `lean/lake-manifest.json` | 6/6 | `packages = []` |
| 3 | `lean/lakefile.toml` | 9/9 | single `lean_lib`, no `require`/`leanOptions` |
| 4 | `lean/NimbusSheaf.lean` | 25/25 | 4 imports only |
| 5 | `STAGE1_REPORT.md` | 52/52 | agrees with verdict JSON |
| 6 | `README.md` | 92/92 | 435/300, 271/187 agree; zero-RH scope disclosure present |
| 7 | `STAGE1_VERDICT.json` | 175/175 | all oracle values match recomputation |
| 8 | `LICENSE` | 202/202 | Apache-2.0 |
| 9 | `lean/VerifyAxioms.lean` | 455/455 | 435 `#print axioms`, incl. Unicode trio at :61-65 |
| 10 | `lean/NimbusSheaf/StepanovWeilToy.lean` | 758/758 | witnesses recomputed: kron `[4,48,448]`, sig12 `-7`/`-7/3`, sig22 `-1`/`-13`/`-13` |
| 11 | `lean/NimbusSheaf/CellularSheafNormality.lean` | 898/898 | recomputed: henrici `0`/`32`/`32`, chain `[1,4,16,0]`, C3 `968/125`, C4 `8` |
| 12 | `lean/NimbusSheaf/NimbusVietaCollapse.lean` | 1124/1124 | recomputed: mid `1`, centroid `7/3`, e2 `1/3`, e3 `1/27` |
| 13 | `lean/NimbusSheaf/RatQ.lean` | 1965/1965 | quotient soundness, guarded `inv 0 = 0`, Bernoulli/Archimedean constructive |
| 14 | `verify_nimbus_sheaf.py` | 2811/2811 | strict JSON, pure-Q AST audit, R5 T01-T27 + 4 sci controls all fail-closed |

**Numeric witness recomputation (independent BigInt-Fraction oracle):** all 13 published values reproduced exactly — `1, 7/3, 1/3, 1/27, 0, 32, [1,4,16,0], 968/125, 8, [4,48,448], 49, -7, -7/3, -1, -13, -13`. No `P0`/`P1`/`P2` defects found; all 7 R1 items closed.
