# AUDIT-196R2-GROK47 — Track S96 R2 Adversarial Security & Statement-Parity Audit

- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s96-beyond-lora-and-inkling2-loop/` (8 frozen files)
- **Date (UTC):** `2026-11-25`
- **External Provenance:** `grok-4.7-build-fast` via xAI Grok CLI `1.0.92` (read-only failover from `opencode-go` 5-hour usage quota; zero model/harness identity in prompt)
- **Verdict:** **`PARTIAL/FRAGILE`** (Two concrete R3 blocking defects confirmed live: **`#2728` `X1` Lean-4 lexer bypass** + **`REPORT.md §5.1` misstatements on theorems 5, 14, 17, 20**)

---

## Executive Summary

Frozen manifest (`8/8` files, `0600` cert, `0` `__pycache__`), CLI gates (`--standalone --json | cmp`, `--check`, `--verify-lean`), raw `lean --stdin` (`6 [] + 14 [propext]`, `0` stderr, `0` `sorryAx`/`Classical.choice`), `test_s96_r5.py` (`9/9 OK ×3 -I`), and `_scrubbed_tool_env()` (`0` leaked poison keys, `20/20` Lean verified) all **PASS**.

However, live adversarial probing exposed **two clear R3 blockers**:
1. **Live `#2728` `X1` Lean-4 Lexer Bypass (`verify_s96_beyond_lora_inkling.py:1241, :1398`):** `def b : Bool := !'"'.isDigit` / `theorem t : (1:Nat) = 2 := by sorry` / `def z : Char := '"'` returns **`[]` (`0` findings)** because `!` is in `_LEAN4_CHAR_PREV_IDENT` (`:1241`), causing `'` to be treated as an identifier prime so `"` opens a string (`:1398`) that swallows `sorry` until the closing `"` in `def z`.
2. **`REPORT.md §5.1` Misstatements Across Theorems 5, 14, 17, and 20** (plus minor non-verbatim differences on `2, 3, 6, 8, 11, 12, 13, 19`).

*(Completeness disclosure: Grok's Call 2 script raised `FileNotFoundError` when invoking `lean --version` directly under the scrubbed `PATH` before reaching the scalar-leaf sweep, digit-cap probe, and Pillar 2/3 recomputation; R3 re-audit will verify those alongside the two blockers below.)*

---

## 1. Frozen 8-File Manifest, CLI, & Live Lean Receipts (`PASS`)

- **Inventory:** Exact `8` files (`0` subdirs, `0` `__pycache__`), modes and hashes match `REPORT.md §6` (`s96_beyond_lora_inkling_certificate.json` is `0600`, `11,179` B; `REPORT.md` is `177` lines, `23,984` B, SHA-256 `b09360a11a866246c055208249a448d588f53b1a3c09e9c24905f5bb252c86a2`).
- **CLI & R5:**
  - `--standalone --json | cmp - s96_beyond_lora_inkling_certificate.json`: `rc=0`.
  - `--check`: `rc=0`.
  - `--verify-lean`: `rc=0`, `20` theorems, axioms `propext` only.
  - Raw `lean --stdin < BeyondLoraAndInklingLoop.lean`: `rc=0`, `0 B` stderr, **`6 [] + 14 [propext]`** (`0` `sorryAx`/`Classical.choice`/`ofReduceBool`/`trustCompiler`).
  - `test_s96_r5.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): **`9/9 OK` ×3**.
- **Poisoned-Env Scrubbing:** `LD_PRELOAD`, `LEAN_PATH`, `LEAN_OPTS`, `ELAN_HOME`, `LEAN_CC`, `LEAN_SYSROOT`, `LD_LIBRARY_PATH` absent from `_scrubbed_tool_env()` (`verify_s96_beyond_lora_inkling.py:1592`) and child env; child verified `20/20`.

---

## 2. Blocking Defect 1 — Live `#2728` `X1` Lexer Bypass (`verify_s96_beyond_lora_inkling.py:1241`)

- Caught cleanly: `#eval` (`LEAN4_EVAL_SPOOF`), `dbg_trace`, `decide +native`, `set_option debug.byAsSorry`, `#2645` (`def c : Char := '"' ... sorry ... def d : Char := '"'`), `«sorry»`; `0` FP on frozen `.lean`, `r#"sorry"#`, `«hello»`, plain `decide`, `set_option pp.explicit`.
- **FALSE NEGATIVE (`#2728` `X1`):**
  ```lean
  def b : Bool := !'"'.isDigit
  theorem t : (1:Nat) = 2 := by sorry
  def z : Char := '"'
  ```
  - Static scanner returned **`[]`** (`0` findings).
  - **Root cause:** `!` is included in `_LEAN4_CHAR_PREV_IDENT` (`verify_s96_beyond_lora_inkling.py:1241`), so the scanner treats `'` after `!` as an identifier suffix rather than a Char literal delimiter; the `"` opens a string literal at `:1398` that swallows `by sorry` across lines until `def z`. Fix by adopting the `O(1)` `in_ident` state machine (closing `X1` `!'"'`, `X2` `1'"'`, and `X3` `«x»'"'`).

---

## 3. Blocking Defect 2 — `REPORT.md §5.1` Misstatements (Items 5, 14, 17, 20)

All 20 theorem names exist in `BeyondLoraAndInklingLoop.lean`, but four statements in `REPORT.md §5.1` do not match the formal Lean theorems:
1. **Item 5 (`REPORT.md:103` vs `BeyondLoraAndInklingLoop.lean:135`):** Report states `fVal = lVal -> lVal > 0 -> fVal * 1 = lVal * 1`; Lean proves `(hl : 0 < lVal) (hcons : fVal = lVal) : 0 < fVal ∧ 0 * lVal < fVal * lVal`.
2. **Item 14 (`REPORT.md:111` vs `BeyondLoraAndInklingLoop.lean:370`):** Report states `0 < e0 -> p < q -> p^k * e0 < q^k * e0` (**mathematically false at `k = 0`!**); Lean includes `(hp : 0 < p)` and proves `natPow p (k + 1) * e0 < natPow q (k + 1) * e0`.
3. **Item 17 (`REPORT.md:114` vs `BeyondLoraAndInklingLoop.lean:388`):** Report states `mShared * eTot + mExp * eRes < mShared * eTot + mExp * eTot`; Lean proves `mShared + eRes * mExp < mShared + eTot * mExp`.
4. **Item 20 (`REPORT.md:116` vs `BeyondLoraAndInklingLoop.lean:434, :445`):** Prose claims "12 GB overflow" and "32 GiB fit" conjuncts that do not exist as conjuncts (`12` and `32` occur only inside `3 * 12` and `32 * 32`; the VRAM witness at `:445` is `8 < 20`).
- *Minor non-verbatim items worth aligning in the same pass:* items `2, 3, 6, 8, 11, 12, 13, 19`.

---

## 4. Hygiene & Next Step

Exact `8/8` files remain untouched (`0` subdirs, `0` `__pycache__`, `/tmp/s96r2.{out,err}` removed).

**Final Verdict: `PARTIAL/FRAGILE`** -> R3 needed to close `#2728` `X1` (`in_ident` lexer parity) and sync `REPORT.md §5.1` items `5, 14, 17, 20` (and confirm 100% `SEC`/`FR0` scalar-leaf sweep parity).
