# Cross-Architecture External Audit Report — `AUDIT-HOLOSPHERE-S130-EXT` (`Moissanite-Labs/holosphere` `feat/loopcd-strang-lean-cert @ 0b8cf815`)

- **Audit ID / Queue Item:** `AUDIT-HOLOSPHERE-S130-EXT` (`#3786`, `#3790`)
- **Repository / Commit:** `Moissanite-Labs/holosphere` (`isPrivate == false`), local branch `feat/loopcd-strang-lean-cert` @ `0b8cf81531edcc69abe4c9e95eb4d7eb20cb80ea` (`+1` DCO commit off `origin/main @ 86ecda564c47`, `12` new files)
- **Timestamp (UTC):** `2026-11-26T13:40:00Z`
- **External Collaborators & Verification Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `claude 2.1.332` (`-p --model sonnet --tools "" --permission-mode plan`) across `3` verbatim slices (`p1`: Lean sources + configs; `p2`: `verify_loopcd_strang.py`; `p3`: `tests/test_loopcd_strang_r5.py` + `QuatStrang.lean` header) -> **`NEEDS-FIX`**
  2. `grok 1.0.92` (`-m grok-4.7-build-fast --reasoning-effort low --max-turns 2 --always-approve --no-memory --no-subagents --disable-web-search`) on `verify_loopcd_strang.py` (`p2`) -> **`NEEDS-FIX`**
  3. **Direct Router Verification + Live Reproductions (`/dev/shm/cr_holosphere_s130`):**
     - Verified all `6` key SHA-256 digests (`0b8cf81531ed...`),
     - Reproduced live in `verify_loopcd_strang.py`: char literal `'"'` desyncs `strip_lean_comments_and_strings` (`sorry` hidden -> `False`), AND `verify_pure_q_ast` passes `"from fractions import Fraction\nx = 2 ** -1\ny = Fraction.from_float(x)\n"` (`{'pure_q_ast_clean': True}`),
     - Verified `~/.local/bin/aletheia-py -I -B tests/run_all.py` (`47/47 PASS, skipped=0`, `summary_sha256 = 8eba36214ef59bcaf14bb04b31f9693ef5d25fb32ca21918041e4ba143d67277`), `tests/test_loopcd_strang_r5.py` (`6/6 OK`), `verify_loopcd_strang.py --check --live-lean` (`PASS`, `38` public theorems verified, `payload_sha256 = 3b3193d7...`), `aletheia mutate verify_loopcd_strang.py --work-root . --add-cwd` (`113/113 = 100.0%` KILLED, `0` survived), `audit-check` (`0` findings), and live `git merge-tree --write-tree origin/main HEAD` (`RC=0`).

---

## 1. Overall Verdict: **NEEDS-FIX** — Live Lean 4.36.0 + `leanchecker` + `113/113` mutate pass cleanly, but 4 verifier/Lean binding & AST gaps block PASS

### Verified Passing Controls
- **Live Lean & Tests:** Cold `lake build` + `leanchecker --fresh` (`--check --live-lean`) passed `38` theorems; `~/.local/bin/aletheia-py -I -B tests/run_all.py` passed `47/47`; `113/113` (`100.0%`) mutation kill rate.
- **Public Hygiene:** Zero uncontrolled laptop energy claims, zero `/home/` paths, zero internal `Track`/`CS`/`EXP-Q`/`PREREG` tags, zero `@` handles (`@[...]` attributes cleanly excluded), zero `assert` statements.

### Actionable Findings Requiring Repair

1. **HIGH (`H2`) — Live Lean build tree omits `lake-manifest.json` & triple disk reads:**
   - Directly verified in `/dev/shm/cr_holosphere_s130/lean/loopcd_strang/verify_loopcd_strang.py:535-539`: `default_live_lean_runner` calls `shutil.copytree(..., ignore=shutil.ignore_patterns(".lake", "__pycache__", "*.pyc", "*.json", "*.py", "*.md"))`, dropping **`lake-manifest.json`** from the cold `lake build` + `leanchecker` sandbox while checking `packages == []` only statically outside the copy. Moreover, static scan (`read_text`), cold build (`copytree`), and source hashing (`read_bytes`) read disk separately.
   - **Fix:** Stop ignoring `lake-manifest.json` in `default_live_lean_runner` (and read bound files once in memory so static scan, hash check, and cold temp build inspect the exact same byte snapshot). Also parse `lakefile.toml` against `require` entries cleanly (`M2`).

2. **HIGH (`H1`) — Offline `--check` validates hardcoded `EXPECTED_AXIOM_AUDIT_LINES` without distinguishing live vs static verification:**
   - Without `--live-lean`, `verify_lean_package` compares `EXPECTED_AXIOM_AUDIT_LINES` (`verify_loopcd_strang.py:44-83`) against itself and writes an indistinguishable certificate (`lean_live` flag absent). Add `lean_live: bool` cleanly (or require `--live-lean` when rebuilding/certifying live axiom verification) and ban `Classical.choice` / `sorryAx` / `Lean.ofReduceBool` / `Lean.trustCompiler` / `_native` explicitly even when auditing live lines.

3. **HIGH / MEDIUM (`H3`, `M4` — Reproduced Live in `/dev/shm/cr_holosphere_s130`) — Lean char-literal desync & AST zero-float bypasses:**
   - **Reproduced Live (`H3`):** `strip_lean_comments_and_strings("def x := '\"'\ntheorem cheat : 1 = 2 := by sorry\ndef y := '\"'\n")` treats `"` inside `'"'` as a string opener, completely stripping the `sorry` line (`_FORBIDDEN_LEAN_CODE_RE.search(stripped) == False`)! Also `AxiomAudit`/`_FORBIDDEN_LEAN_CODE_RE` omits `run_cmd` / `run_elab` / `initialize` / `builtin_initialize` / `opaque` / `set_option` / raw `r"..."`.
   - **Reproduced Live (`M4`):** `verify_pure_q_ast("from fractions import Fraction\nx = 2 ** -1\ny = Fraction.from_float(x)\n")` returned **`{'pure_q_ast_clean': True}`** (`verify_loopcd_strang.py:132-189` does not restrict `ast.Pow` negative/non-constant exponents, import aliases like `from fractions import Fraction as F`, `from math import *`, `Fraction.from_float`, non-constant `Fraction(var)`, or `sympy`/`mpmath`/`getattr`). Strengthen both guards + add `test_loopcd_strang_r5.py` negative controls.

4. **MEDIUM (`F6` — Verified Directly on Disk) — `slerp_wraps_antipode_at_90deg_vs_loopcd` phrasing:**
   - Directly observed at `/dev/shm/cr_holosphere_s130/lean/loopcd_strang/LoopCDStrang/SphereChord.lean:240-247`: the theorem defines `let hSlerp := (-h1.1, -h1.2)` directly (`decide`) rather than deriving SLERP geodesic propagation from `(h_R, h_1)`. Either prove SLERP antipodal wrap from the geodesic composition or accurately state `"constructive contrast witness at 2theta = pi"` in `SphereChord.lean` & `README.md` (and soften `canonicity` -> `sound normalizer` and informal angle-step prose in `F7`/`F8`), plus pin raw vs canonical bytes & `"100% on-disk SHA-256"` wording regarding the script itself (`cert_obj == fresh` canonical-bytes compare vs Python `==`).

---

## 2. Deterministic Gates & Verified Manifest

| Gate | Result |
|---|---|
| `verify_loopcd_strang.py --check --live-lean` (`-I -B`) | **`PASS`** (`38` public theorems verified, `payload_sha256 = 3b3193d7...`) |
| `~/.local/bin/aletheia-py -I -B tests/run_all.py` | **`47 / 47 PASS, skipped = 0`** (`summary_sha256 = 8eba36214ef59bcaf14bb04b31f9693ef5d25fb32ca21918041e4ba143d67277`) |
| `python3 -I -B tests/test_loopcd_strang_r5.py` | **`6 / 6 OK`** |
| `aletheia mutate lean/loopcd_strang/verify_loopcd_strang.py --work-root . --add-cwd` | **`113 / 113 = 100.0%` KILLED** (`0` survived, `truncated: False`) |
| `aletheia audit-check lean/loopcd_strang tests/test_loopcd_strang_r5.py ...` | **`PASS`** (`0` safety/lean/ancestor findings) |
| Live `git merge-tree --write-tree origin/main HEAD` | **`RC=0`** |

- **Reviewed Key File SHA-256s (`0b8cf815`):**
  - `lean/loopcd_strang/LoopCDStrang/QuatStrang.lean`: `6465e4f71f2557dbdb217aa5abc3e88d71cbb9e8d0287c0e5dd637f1293e1e5b`
  - `lean/loopcd_strang/LoopCDStrang/IntPoly.lean`: `5c2ceb678d00239739b7e3483cde7cf0b8a8c8653cd0f993547385d09c42c972`
  - `lean/loopcd_strang/LoopCDStrang/SphereChord.lean`: `09a26d0a6e48c2c56b9fa97facc4941066741adefed4dcebfac7a90015c82c9c`
  - `lean/loopcd_strang/AxiomAudit.lean`: `43775e2730b1c7d8c464c45ad79461367a3971a662fa93e557fe7b86f2232d6e`
  - `lean/loopcd_strang/verify_loopcd_strang.py`: `e9a9752c370adf392f527c03d930bc560a8be82e1103f2b09458e2b378916244`
  - `tests/test_loopcd_strang_r5.py`: `babf1a16ef8598f93d23cb21d55f3fa6efbba4a27e22b10ff64eeef1792effe7`
