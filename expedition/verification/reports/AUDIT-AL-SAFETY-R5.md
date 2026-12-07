# AUDIT-AL-SAFETY-R5 — Independent Clean-Room R5 Sign-Off on `Foundation-0/aletheia#35` (`5853dec5`)

- **Audit ID:** `AUDIT-AL-SAFETY-R5`
- **Target:** Frozen `#1894` `publish/aletheia-fix-safety-evasions/` (`HEAD = 5853dec597f5e7e37a102ff2f22e923252d118f4`, fast-forward onto `0f5355bcc485db476003cedb430035d3faffd4a0`, `Foundation-0/aletheia#35`) and refreshed review reply `symbiosis/stream/reviews/ALETHEIA_PR35_R2_REPLY.md`
- **Auditor:** `verifier` (independent zero-shared-code clean-room audit; zero edits to source clone, zero GitHub pushes)
- **Sandbox:** Isolated `0o700` snapshot `v-al-pr35-r5` under user cache (deleted cleanly on exit via `trap`; source untouched with `POST_SRC_HEAD=5853dec5...`, `POST_SRC_DIRTY=0`, `POST_SRC_PYC=0`)
- **Verdict:** **`PARTIAL/FRAGILE`**

> **Executive Summary:** ALL `3/3` R4 findings (`AL-PR35-R4-01..03`) are **`100.0% CLOSED`** — quadratic nested-`args` stress payloads dropped from `1,622 / 3,052 ms` to strictly linear `43.8–93.8 ms`, combined short flags (`-qy`/`-yq`) are restored in LF multi-line YAML, reply finding count is accurately updated to `49`, `29/29` live mutate, `105/105` `run_all.py` ×4, `6/6` `merge-tree RC=0`, and all `audit-check` gates PASS. **However**, clean-room adversarial probing against `origin/main` caught **1 crisp MEDIUM regression (`AL-PR35-R5-01`)**: multi-line YAML configs with **Windows CRLF (`\r\n`) line endings** completely evade `CYA-GAP-02` (`clean=True, count=0`) across all `4/4` CRLF variants (`-y`, `-qy`, `--yes`, args-first), whereas `origin/main` detects them (`clean=False, count=1`). A **1-line fix** (`text.replace("\r\n", "\n").replace("\r", "\n")` at the top of `_scan_structured_auto_yes_config`, or skipping `\r` before `\n`) closes this cleanly in a tiny R6 FF!

---

## 1. Git, Manifest, `merge-tree` & Hygiene Receipts

- **Git State (`publish/aletheia-fix-safety-evasions/`):**
  - `HEAD = 5853dec597f5e7e37a102ff2f22e923252d118f4` (strict FF onto `PARENT = 0f5355bcc485db476003cedb430035d3faffd4a0`)
  - `TREE = bbc8a5d8a976a93c33512df7860bcb6a0fdec562`
  - `DCO = 5/5` commits since `merge-base`, `DIRTY = 0`, `POST_SRC_PYC = 0`, `0` GitHub pushes.
- **Exact File Manifest:**
  - `aletheia/safety.py`: `1,501` L, `55,830` B, SHA-256 `50ea723514fe8437988e9ba3558a21ecac17444c38cb23d2f3c8ae032756533f`
  - `tests/test_safety_evasions_r5.py`: `889` L, `51,128` B, SHA-256 `b7efe724424cb1a0975eac8bcb5371e2a5996c7c895fa573be2e95d098975ffe`
  - `symbiosis/stream/reviews/ALETHEIA_PR35_R2_REPLY.md`: `29` L, `8,290` B, SHA-256 `6bd545998cde384c01f561dd8e719232fdfbffdf27698c7d57cc3b60019466ec`
- **Read-Only `git merge-tree --write-tree` (`6/6 RC=0`):**
  - `origin/main` (`2e792048`), `origin/pr/28` (`a05b8265`), `origin/pr/30` (`c844eff5`), `origin/pr/31` (`ac9a8d97`), `origin/pr/32` (`c2712f26`), and local `PR#34` R4 (`5e87c17`, tree `4f726da0`).

---

## 2. Verification of All `3/3` R4 Closures (`AL-PR35-R4-01..03` CLOSED)

1. **`AL-PR35-R4-01` [HIGH — Quadratic $O(n^2)$ DoS] -> CLOSED:**
   - Full `scan_text_safety_surface` timings confirm linear $O(n)$ scaling (2–3 orders of magnitude faster than R4's `1,622 / 3,052 ms`):
     - `unclosed_args_2000`: **`16.02 ms`** -> `unclosed_args_5000`: **`45.97 ms`** (`2.87x` for `2.5x`, `clean=True`)
     - `closed_args_5000`: **`43.78 ms`** (`clean=True`)
     - `nested_yaml_args_1000`: **`24.27 ms`** -> `nested_yaml_args_4000`: **`93.76 ms`** (`3.86x` for `4.0x`, `clean=True`)
     - `many_valid_hits_2000`: **`130.41 ms`** -> `many_valid_hits_5000`: **`375.34 ms`** (`2.88x` for `2.5x`, `5,000` findings)
   - All `7/7` nested / unclosed-bracket positive & negative controls (`nested_bracket_pos`, `nested_bracket_neg`, `unclosed_then_valid_bracket`, `unclosed_then_yaml_pos`, `unclosed_two_blocks`, `nested_yaml_args_pos`, `nested_yaml_args_neg`) verified **`OK`**.
2. **`AL-PR35-R4-02` [MED — Multi-Line YAML Combined Short Flags] -> CLOSED:**
   - LF multi-line YAML positive controls with combined short flags (`-qy` under Node runner, quoted `"-yq"` under Bun runner) both return `clean=False, count=1`; negative control (`--no-yes`, `-q`, `yaml`) returns `clean=True, count=0`.
3. **`AL-PR35-R4-03` [LOW — Stale `53` Finding Count] -> CLOSED:**
   - Live `scan_directory_safety_surface(tests/test_safety_r5.py)` confirms exact `TEST_SAFETY_R5_FINDINGS=49`, matching `ALETHEIA_PR35_R2_REPLY.md:8`.

---

## 3. Parity, Mutation & `audit-check` Receipts (`100.0% PASS`)

- **6-Mode Unit Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`, `-B -X int_max_str_digits=0`, `PYTHONHASHSEED=42 -B`):**
  - `tests/test_safety_r5.py`: **`3/3 OK` ×6**.
  - `tests/test_safety_evasions_r5.py`: **`7/7 OK` ×6**.
- **4-Mode Full Suite Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -B`):**
  - `tests/run_all.py`: **`105/105 OK` ×4**, bit-identical stdout SHA-256 `f10d4290ec9d68b21f9aaae61824662bf09eaf234a79bfa9b997641d623bedf1`.
- **Live `aletheia mutate aletheia/safety.py --max-mutants 0 --work-root . --add-cwd`:** **`29/29` (`100.0%`, `survived=0`, `truncated=False`, `verdict=PASS`)**.
- **`audit-check`:**
  - Repo (`python3 -B -m aletheia.cli audit-check .`): **`PASS`** (`107` files, `0` failures).
  - Isolated 2-file PR surface (`--strict-ancestors --safety-scan`): **`PASS`** (`2` files, `0` findings).
  - Reply draft (`--strict-ancestors`): **`PASS`** (`1` file, `0` leaks, `0` CRLF).

---

## 4. Remaining Regression Caught Live (`AL-PR35-R5-01` — 1-Line Fix!)

### `AL-PR35-R5-01` [MEDIUM] — Windows CRLF (`\r\n`) Multi-Line YAML Evasion Regression vs `origin/main` (`aletheia/safety.py:1044, 1061, 1077`)
- **Root Cause:** `scan_text_safety_surface` (`L1209`) passes raw `text` without newline normalization into `_scan_structured_auto_yes_config(text)`. At `L1061` and `L1077`:
  - `while pos < n and text[pos] in " \t": pos += 1` does not consume `"\r"`, and
  - `elif pos < n and text[pos] == "\n":` fails to match when the line terminator is `"\r\n"` (`text[pos] == "\r"`).
- **Apples-to-Apples Live Proof vs `origin/main`:**
  - On **`origin/main`** (and R3): CRLF multi-line YAML configs using `-y` (`origin_main_crlf_y`) and `-qy` (`origin_main_crlf_qy`) are **DETECTED (`clean=False, count=1`)**.
  - On **`5853dec5`** (R5): ALL `4/4` CRLF multi-line YAML variants (`yaml_crlf_y`, `yaml_crlf_qy`, `yaml_crlf_yes`, and `yaml_crlf_args_first`) **EVADE `CYA-GAP-02` (`clean=True, count=0`)**!
- **Recommended 1-Line R6 FF Fix (`aletheia/safety.py:1046`):**
  - Normalize newlines once at the entry of `_scan_structured_auto_yes_config` (`text = text.replace("\r\n", "\n").replace("\r", "\n")`), keeping `n = len(text)` strictly $O(n)$ and guaranteeing uniform `\n` handling for `text[pos] == "\n"`, `yaml_floor`, `line_end`, and `text.count("\n", 0, ...)` across LF, CRLF, and bare CR files!
  - Add `2` CRLF regression cases (`cmd`-first and `args`-first with `\r\n`) in `tests/test_safety_evasions_r5.py` `test_05`.
- *(Optional non-blocking note: an inline YAML `# comment` on the same line immediately after the args key, e.g., before the newline, also causes `text[pos] == "#"` instead of `"\n"` (`yaml_args_comment: clean=True`). Skipping an optional inline `#[^\n]*` comment after the args key before checking `text[pos] == "\n"` closes this in 2 lines too, though `origin/main` did not match inline comments after the key either so CRLF is the sole true regression vs `origin/main`.)*
