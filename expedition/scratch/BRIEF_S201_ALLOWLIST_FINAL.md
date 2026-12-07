# Track S201 R7 Permanent Allowlist Closure (`s201-allowlist-cpu`) — CPU-Only

## Mission (End Unicode Blacklist Whack-a-Mole Permanently — ZERO GPU/CUDA/PyTorch/Claude!)
Close `R7-H1` + `R7-M1..M3` from `$HOME/Projects/expedition/verification/reports/AUDIT-S201-RESEARCH-DAG-R7.md` (`3e2cd886...`) inside `$HOME/Projects/expedition/track-s201-research-dag/` by replacing the open-ended Unicode blacklist on DAG/Lean/metadata text with a **mathematically closed strict printable-ASCII allowlist**!

## Exact Architectural Fix (Read `AUDIT-S201-RESEARCH-DAG-R7.md` in Bounded `<=120L` Slices)
1. **`R7-H1` + `R7-M3` (Strict Printable-ASCII Allowlist for DAG Claims, Excerpts, Primary Docs, Metadata, & Lean Proof Text):**
   - In `verify_research_dag` and `verify_proof_harness_integrity` (Lean text), enforce ONE mathematically closed rule: **every character MUST be printable ASCII (`0x20 <= ord(ch) <= 0x7E`) or standard whitespace (`\n`, `\r`, `\t`)** — reject ANY character outside that exact set immediately (`NON_ASCII_OR_CONTROL_CHAR`)!
   - *(Note: update any existing test fixture that passed benign curly quotes or Unicode fractions like `½` inside a positive DAG claim to either test that it fails closed OR test RTL/Unicode explicitly inside the dedicated `check_rtl_bidi_safety` RTL allowlist!)* Keep `check_rtl_bidi_safety` cleanly scoped to its own explicit RTL script allowlist (printable ASCII + whitespace + Arabic/Hebrew/Syriac/Thaana/N'Ko/Adlam printable letters/digits/marks, rejecting `Cf`/`Cc`/`Cs`/`Co`/`Cn`/`U+FFFC`/`U+2800`!).
   - This single structural allowlist permanently eliminates `Co` (`U+E000`), `Cn` (`U+2065`, `U+0378`), `So` (`U+FFFC`), `Mn`/`Mc`/`Me`, `Cf`, `sor\u200bry`, Cyrillic/Greek/Latin-ext/fullwidth/math-bold, and EVERY future Unicode codepoint in one closed rule!
2. **`R7-M1` & `R7-M2`:**
   - `R7-M1` (`:1117-1136`): Check negation/retraction across ALL sentences in an excerpt (catching `"Indeed. Not really."`, `"By no means."`, etc.).
   - `R7-M2` (`:796,857`): Preserve single-letter `"a"` before bracket indexing (`a[0] = 94/100`) as well as `:`, `/`, `+`, `=`, `,`.
3. Add explicit R5+R7 must-fail regressions (`U+E000`, `U+2065`, `U+0378`, `U+FFFC`, `sor\u200bry`, `"Indeed. Not really."`, `"By no means."`, `a[0] = 94/100`), verify `unittest`, `aletheia mutate --max-mutants 0` (`100%` kill), `3x -I` bit-identical `--check` (`rederived == STAGE1_VERDICT.json`, `report == rendered`), and `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s201-research-dag" --safety-scan --include-host-hygiene` PASS! Sync `STAGE1_REPORT.md` & `PATCH_READINESS_REPORT.md` (explicitly documenting the strict printable-ASCII allowlist in `verify_research_dag` vs dedicated Unicode RTL allowlist in `check_rtl_bidi_safety`).

## Handoff
Keep context `< 220K`. Post a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary (`1/1 H + 3/3 M` permanently closed via strict printable-ASCII allowlist, R5/mutate counts, `3x -I` SHA-256, `audit-check` PASS, updated SHA-256s) AND call `swarm_wait` in the same final turn!
