# AUDIT-178: Independent Clean-Room Audit of Frozen `Track S78` (`track-s78-engram-lora-capacity-siliquant-mdl/`)

- **Audit ID:** `AUDIT-178`
- **Target Directory:** `track-s78-engram-lora-capacity-siliquant-mdl/` (`6` frozen files pinned to `#2294`)
- **Audit Mode:** Zero-shared-code independent clean-room verification in isolated `0o700` scratch snap (snap deleted before completion; `0` GPU touch; `0` GitHub writes; `0` source mutations; `OPENBLAS_NUM_THREADS=1`)
- **Verdict:** **`PARTIAL / FRAGILE`** — **100.0% of the Mathematics, `7/7` Pinned Upstream Sources, and `17/17` Literal Zero-Axiom `[]` `Lean 4.36.0` Proofs are Sound (`0` Math / Primary-Source / Lean-Artifact Defects)**; blocked by **`2` HIGH** (`S78-F1`, `S78-F2`) + **`1` MEDIUM** (`S78-F3`) live-reproduced verifier/I/O/ZBF defects (plus `1` LOW `S78-N1` interval-header note).

---

## 1. Freeze, Hygiene & Official Gate Lock (`100%` Reproduced)

- **Source Freeze (`6/6` Exact Match vs. `#2294`, Untouched):**
  - `LoraCapacityJointMdl.lean` | `467` L | `27,608` B | `0o644` | `350eea0cd07c47c6b492e0ec289a8b756a1802e68beee7634e0ea69854c34c89`
  - `REPORT.md` | `190` L | `22,236` B | `0o644` | `efcadabacd6d4edd386fd9781978ba9c32b26ad6aa02ab0d6e6bcc53452fcbb1`
  - `s78_engram_lora_siliquant_certificate.json` | `1` L | `18,553` B | `0o600` | `3b8341ef5f588f970accb9a9d28f0b683af9747be045e69196e6c19d3fa58378`
  - `s78_engram_lora_siliquant_mdl.py` | `1,207` L | `50,821` B | `0o644` | `f9a062fe83ae7b9572762cb57a9b75f8f3cb84ea717389478bd3873eba3531a9`
  - `test_s78_engram_lora_mdl_r5.py` | `766` L | `40,083` B | `0o644` | `e1f5976944d7c31390c2c5d3a446d086408c12f833ffb6a3e98c9bcf29f92963`
  - `verify_s78_engram_lora_mdl.py` | `579` L | `22,200` B | `0o644` | `a3cc45f57b97954c44a49b0fe69f0d0c58a8593de1db83e908b16879e8893cc9`
- **Hygiene & AST Scan:** `FILES=6, DIRS=0, PYC=0, LAKE=0, ELF=0, CRLF=0, LEAKS=0, AST_BARE_ASSERTS=0, AST_FLOATS=0, AST_FLOAT_CALLS=0`.
- **Dual `aletheia audit-check --lean-audit --strict-ancestors --safety-scan --scripts verify_s78_engram_lora_mdl.py test_s78_engram_lora_mdl_r5.py` (`aletheia-fix-lean-gates-v2` & `aletheia-v2`):** **`PASS ×2`** (`files_scanned=6, r4_scripts=2/2, lean_files=1, lean_findings=0, lean_notices=0, safety_findings=0`).
- **Live `Lean 4.36.0` (`LoraCapacityJointMdl.lean`):** `rc=0`, `stderr=0 B`, `0` warnings, `0` imports, **`17/17` literal zero-axiom `[]` theorems** (`does not depend on any axioms` × 17), all `17/17` `REPORT.md` §7 theorem attributions verified exact.
- **4-Mode `-I` Parity + CI `chmod 644` / `chmod 500` RO-Dir:** `test_s78_engram_lora_mdl_r5.py` **`10/10 OK ×4`** (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42`) + `RO_DIR_644_500=PASS` + `RO_DIR_CHECK=PASS` + `--check --lean --expedition-root` **`PASS` (`17/17`, `7/7` pins)**.
- **Official `aletheia-fast-mutate` (`--guards require_ok --workers 4 --timeout 180 --max-mutants 0`):** **`91/91 (100.0%)`** (`verify = 86/86`, `oracle = 5/5`, `survived=0, timeout=0, truncated=False`).
- **Null-Checked Whole-File DFS AST `BoolOp` (`OP_SWAP + SUBCOND_DEL`):** **`47/47 (100.0%)`** (`NULL_CONTROL=True`, `verify = 38/38`, `oracle = 9/9`, `survived=0`).

---

## 2. Independent Zero-Shared-Code Pure-Math & Primary-Source Audit (`100%` Sound)

- **7/7 Pinned Upstream Sources Disk-Verified Bit-Exact:** `engram_lora_size.txt` (`34,837` B, `6d42d05a...`), `track_s34_certificate` (`11,522` B, `ad03c2fb...`), `track_s31_certificate` (`12,707` B, `f4f7f8ab...`), `track_s30_certificate` (`25,769` B, `39190dda...`), `track_s63_certificate` (`4,718` B, `e14aef18...`), `track_s72_certificate` (`4,733` B, `c2dc4626...`), `track_s72_empirical_results` (`83,361` B, `a7c35c64...`). Verbatim `S72` KL receipts (`Qwen2.5-0.5B` `0.025954645/0.023575341`, `1.5B` `0.022953003/0.014897536`, `3B` `0.023154136/0.020493620`) and `S34` `Gemma-3-4B-IT` ZBG128 receipts (`112601/1000000` etc.) match upstream JSONs bit-for-bit.
- **Independent 60-Digit `Decimal` Recomputation (Zero Shared Code):**
  - Low-rank edges: `v_proj 512×1024 -> 1.401440 bpp` (`κ = 1.942809`), `up_proj 1024×3584 -> 1.321133 bpp` (`κ = 1.831479`), square `1024×1024 -> 1.442695 bpp` (`κ = 2.000000`).
  - `512×1024` 9-rank MP sweep: `r=128 -> 191,493.689 bits = 23.937 KB, 0.973987 bpp`, `r=512 -> 378,193.849 bits = 47.274 KB, 0.480898 bpp`; multiplicative identity $C_{\mathrm{MP}}(r) = \frac{1}{2\ln 2} P_{\mathrm{raw}}(r)\eta_{\mathrm{alg}}(r)\kappa(r)$ confirmed across all 9 ranks.
  - All `4/4` frozen `siliquant` model allocations confirmed to the exact weight, rank, Mbit, and billion-token decimal:
    - `Qwen2.5-0.5B`: `N = 357,826,560`, `P_1 = 549,888`, `0.5144 GB`, `Δr = 467 / 116`, `ΔC = 61.032 Mbits`, `T_crit = 1.630B / 1.794B`.
    - `Qwen2.5-1.5B`: `N = 1,310,195,712`, `P_1 = 1,154,048`, `1.8834 GB`, `Δr = 816 / 204`, `ΔC = 138.377 Mbits`, `T_crit = 4.179B / 6.438B`.
    - `Qwen2.5-3B`: `N = 2,774,532,096`, `P_1 = 1,870,848`, `3.9884 GB`, `Δr = 1,065 / 266`, `r_max: 72 -> 1,138 (15.81×)`, `ΔC = 231.455 Mbits`, `T_crit = 6.929B / 7.828B`.
    - `Gemma-3-4B-IT`: `N = 3,208,642,560`, `P_1 = 1,862,656`, `4.6108 GB`, `Δr = 1,237 / 309`, `r_max: 0 -> 884`, `ΔC = 243.847 Mbits`, `T_crit = 2.359B / 5.435B`, `η_single = 1.331713`, `b_floor(1B) = 4.3226 / 3.6293` (`4.5 bpw > 4.3226`, `3.0 bpw < 3.6293`), quarantined `3.0 bpw` extrapolation `0.796717` nats properly labeled.

---

## 3. Confirmed Blocking Defects (Live-Reproduced on Scratch Snap)

### `S78-F1` [HIGH — Live End-to-End Lean `4.36.0` Proof Forgery & Static Scanner Bypasses (`verify_s78_engram_lora_mdl.py:71-97, 269-421`)]
- **Quote-Parity Inversion Forgery (`L320–324`):** Because `if i > 0 and source[i - 1] == "!":` skips the opening `"` of `s!"x"`, the closing `"` opens a plain string literal that swallows arbitrary Lean code until a literal `"` in `def _b : Char := '"'` closes it:
  1. `s_bang_quote_parity_axiom_smuggle` (`def _a : String := s!"x"\naxiom evil_smuggled : False\ndef _b : Char := '"'`): compiles live (`lean rc=0, stderr=""`) and returns `audit_lean_source_static -> clean=True, findings=[]`!
  2. `s_bang_quote_parity_sorry_smuggle` (`theorem fake : False := by sorry`): compiles live (`lean rc=0`) and returns `clean=True, findings=[]`!
  3. **`s_bang_quote_parity_eval_full_forgery` (Full End-to-End Forgery):** Wrapping `17 × #eval IO.println "'<thm>' does not depend on any axioms"` between `def _a : String := s!"x"` and `def _b : Char := '"'` compiles live (`lean rc=0, stderr=""`) and **PASSES `verify_lean_proof(fp)` END-TO-END (`static_clean=True, theorems_verified=17, zero_axioms_all=True`) WITH ZERO REAL THEOREMS PROVED!**
- **Four Additional Live-Compiling Pure-`Init` Static Bypasses (`lean rc=0, static_clean=True`):**
  4. `spaced_s_bang_native_decide`: `def _f : String := s! "{(fun (_ : 1 = 1) => 0) (by native_decide)}"`
  5. `dbg_trace_native_decide`: `def _f : Nat := dbg_trace "{(fun (_ : 1 = 1) => 0) (by native_decide)}"; 0`
  6. `decide_revert_plus_native`: `theorem t : 1 = 1 := by decide (revert := true) +native` (`_LEAN_DECIDE_NATIVE_RE` only matches contiguous `decide +native`)
  7. `declare_syntax_cat_token`: `declare_syntax_cat foo`
- **Additional Static Rule Gaps:** `@[csimp]`, `#print axioms example`, `Lean.Meta.mkSorry`, `Lean.ofReduceNat`, `run_cmd` / `run_meta` bypass `audit_lean_source_static`, and `verify_lean_proof` does not pin `LoraCapacityJointMdl.lean`'s expected SHA-256.
- **Required R2 Fix:** Port the full R9/R10 Lean 4 state-machine lexer & scanner (proper `s!`/`f!`/`m!` interpolated-string brace stack + spaced `s! "..."` + `dbg_trace`/`throwError` + multi-flag `decide` parser + `@[csimp]` + `declare_syntax_cat`/`run_cmd`/`mkSorry`/`ofReduceNat`/`#print axioms <kw>` + pinned `LoraCapacityJointMdl.lean` SHA-256) and add live E2E regression tests covering all 7 bypasses.

### `S78-F2` [HIGH — Hardened I/O & Filesystem Boundary Gaps (`verify_s78_engram_lora_mdl.py:164-267`)]
- **Live FIFO Hang / DoS (`L183`):** `load_strict_json_file` opens with `os.O_RDONLY | O_NOFOLLOW` WITHOUT `os.O_NONBLOCK` — live `--check pipe.fifo` **hung indefinitely (timed out at 2s)**!
- **Live `$PWD` Symlink Ancestor Bypass (`L168`):** `Path.cwd()` resolves symlinked working directories, so `cd -L sym_d && verify_s78_engram_lora_mdl.py --check c.json` **returned `rc=0` (`PASS`)** instead of rejecting the symlinked ancestor!
- **Live Hardlink Read Acceptance (`L189–191`):** `load_strict_json_file` omits `st.st_nlink == 1`, accepting hardlinked files on read!
- **Non-Atomic Path Traversal & Predictable Temp Naming (`L164–176, 226–266`):** Upgrade both read and atomic `0o600` write to `dir_fd` (`O_RDONLY | O_DIRECTORY | O_NOFOLLOW`) step-down + `$PWD` symlink ancestor check + `O_NONBLOCK` + `st_nlink == 1` + `secrets.token_hex(8)` temp naming + `os.replace(..., src_dir_fd=dfd, dst_dir_fd=dfd)`.

### `S78-F3` [MEDIUM — Missing True `FR0` Surface & Non-Raising `secondary_audit_payload` (`verify_s78_engram_lora_mdl.py:212, 424-500`)]
- `verify_certificate_dict(data)` has no `full_replay=False` (`FR0`) mode (always invokes `build_certificate_envelope()`).
- `secondary_audit_payload(cert_dict, lean_report=None)` swallows `ValueError` and returns `{"ok": False, ...}`, yielding **`0/19` (`19` bypasses)** under direct `zone_b_fuzzer.fuzz_python_validator(v.secondary_audit_payload, cert)` (`CLI=25/25`, `VERIFY_DICT=19/19`, `SEC_RAW=0/19` [19 bypasses], `SEC_WRAPPED=19/19`), and performs no independent field-level check beyond delegating to `verify_certificate_dict`.
- `load_strict_json_file` passes no `parse_int` hook to `json.loads` (relying on Python's raw 4,300-digit `ValueError` rather than an explicit pre-parse ASCII integer length guard).
- **Required R2 Fix:** Add `full_replay: bool = True` to `verify_certificate_dict`, implement a raising field-complete strict-keyset `secondary_audit_payload(payload)` independent of `build_certificate_envelope()`, add strict `parse_int` ASCII guard to `load_strict_json_file`, and verify genuine 4-surface v2.1 ZBF **`82/82 PASS`** (`CLI 25 + FR1 19 + FR0 19 + SEC 19`).

### `S78-N1` [LOW — Non-Blocking `REPORT.md` Interval-Header Precision Note]
- `REPORT.md:73,81` labels the `512 × 1024` column `κ(r) (lo = hi)` and prints `1.472982` at `r = 128`, whereas `s78_engram_lora_siliquant_certificate.json` records `kappa_lo_dec6 = "1.472981"` and `kappa_hi_dec6 = "1.472982"` (`1`-ULP bracket around true `1.4729816...`; similarly `Qwen2.5-3B` `delta_C_mbits` is `[231.455, 231.456]`). Note the 1-ULP bracket cleanly in `REPORT.md` during R2.

---

## 4. Surgical R2 Remediation Scope

Keep `LoraCapacityJointMdl.lean` (`350eea0c...`), `s78_engram_lora_siliquant_mdl.py` (`f9a062fe...`), and `s78_engram_lora_siliquant_certificate.json` (`3b8341ef...`) **`100%` BIT-IDENTICAL UNTOUCHED** — all three are already `100%` sound! Apply surgical R2 hardening strictly to `verify_s78_engram_lora_mdl.py`, `test_s78_engram_lora_mdl_r5.py`, and `REPORT.md` to close `S78-F1..F3` + `S78-N1`, then re-run all post-last-edit gates for fast `AUDIT-178R2` delta sign-off.
