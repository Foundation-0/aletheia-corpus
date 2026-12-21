# Task: W19-APROS-GATE — Build & Verify Fail-Closed Mechanical `apros` Prose Gate (`SOP-26` Option A)

Build a fast, strict, zero-dependency (plus optional PyMuPDF `fitz` for `.pdf` text verification) fail-closed CLI script that mechanically enforces the `apros` external-writing gates so NO paper, HTML page, README, model card, or PR body containing em dashes or blatant AI-prose tells can ever go out publicly again.

## 1. Read First
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` so every rule aligns 100% with the hardened skill.

## 2. Files to Create
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/test_verify_apros_gate.py`

## 3. Exact Fail-Closed Rules to Enforce
Check `.md`, `.tex`, `.html`, `.txt`, and `.pdf` files passed on the command line (or via `--dir <path>` recursive scan of text/pdf artifacts):
- **A1 (ZERO Em Dashes — HARD FAIL):**
  - Rejects any `U+2014` (`—`) in prose, headings, captions, titles, abstracts, HTML, or extracted PDF text.
  - Rejects HTML entities `&mdash;`, `&#8212;`, `&#x2014;` (case-insensitive).
  - Rejects LaTeX `\textemdash` and prose `---` (excluding Markdown horizontal rules `^\s*---\s*$`, YAML frontmatter delimiters `^---$`, Markdown table separator rows matching `^\s*\|?[\s:\-\|]+\|?\s*$`, and fenced code blocks ```` ```...``` ```` / `\begin{verbatim}...\end{verbatim}` unless `--check-code` is passed).
  - Inside `.pdf` files: extract every page's text using `fitz` (`pymupdf` — if `.pdf` is passed and `fitz` is unavailable, FAIL CLOSED with a clear message telling caller to run under `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, NEVER silently skip PDFs!). Check extracted PDF text for `U+2014` (`—`) AND spaced `U+2013` (` – `).
- **A2 (ZERO Prose En-Dash Substitutes — HARD FAIL):**
  - Rejects spaced en dashes (` – `, `\s–\s`, HTML `\s(&ndash;|&#8211;|&#x2013;)\s`) used as em-dash workarounds in prose.
  - Permits unspaced en dashes inside numeric/layer/compound tokens (`2–9`, `L24–27`, `Woodbury–Tikhonov`, `Tangential–Kronecker`).
- **A3 (ZERO Spaced Double-Hyphen Substitutes — HARD FAIL):**
  - Rejects `\s--\s` in prose (outside code fences / inline code backticks / CLI flags like `--flag` where `--` has no trailing space).
- **A4 (Blatant Stock AI Cliché / Generic Opener Audit — HARD FAIL in `--strict` / default for papers, WARN or FAIL configurable via `--allow-soft-warnings`):**
  - Catch the exact failure modes flagged in `apros/SKILL.md` (case-insensitive whole-phrase match in prose outside code/quotes):
    - `"my strength is connecting"`
    - `"delve into"`, `"delving into"`
    - `"serves as a testament"`, `"stands as a testament"`
    - `"paves the way for"`, `"pave the way for"`
    - `"underscores the importance"`
    - `"rich tapestry"`, `"intricate tapestry"`
    - `"it is worth noting that"`
    - `"in today's rapidly evolving"`
    - `"not only ... but also"`? NO — don't ban ordinary English grammar! Only ban unmistakable stock AI filler phrases (`delve into`, `serves as a testament`, `paves the way`, `underscores the importance`, `it is worth noting that`, `a paradigm shift`, `game-changer`, `unlocking the potential`, `my strength is connecting`, `in conclusion, we have demonstrated`).
- **A5 (External Leak Hygiene — HARD FAIL):**
  - Unless `--skip-hygiene` is passed, also fail on internal campaign IDs (`W18-`, `W19-`, `LPI-`, `SOP-`, `EXP-Q`, `AUDIT-`, `CS-[0-9]`) and host home paths (`/home/<user>/`, `/Users/<user>/`).
- **CLI Features:**
  - `verify_apros_gate.py <file1> [file2 ...]`
  - `--json` machine-readable report (counts per rule, file, line/page number, short snippet)
  - `--self-test` running built-in deterministic tests covering EVERY rule (clean prose passes, em dash fails, LaTeX `---` in prose fails while Markdown `---` rule and table divider pass, spaced en dash fails while `2–9` and `Woodbury–Tikhonov` pass, spaced `--` fails while `--strict` CLI flag passes, AI cliché fails, PDF extraction fail-closed check).
  - ZERO bare `assert` statements anywhere (use explicit `if ...: raise RuntimeError(...)`).

## 4. Verification (Mandatory)
1. Run `3× R4` on `--self-test` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm byte-identical SHA-256 outputs and `rc=0`.
2. Run `test_verify_apros_gate.py` via `unittest` across all 3 flag modes and confirm `rc=0`.
3. **Live Regression Proof on Paper 2 v1:** Run `verify_apros_gate.py` (using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` so PDF checking works!) on:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/paper.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/paper.tex`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/paper.pdf`
   Confirm it FAILS CLOSED (`rc != 0`) and reports the exact em-dash counts in `.md`, `.tex`, AND `.pdf`!
4. Also run `verify_apros_gate.py --skip-hygiene` on `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` and confirm it PASSES (`0` em dashes)!

## 5. Receipt
Write a `<=18L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W19_APROS_GATE.md` with file SHA-256s, `3× R4` self-test SHA-256, `unittest` pass count, exact Paper 2 v1 failure counts (`.md`/`.tex`/`.pdf`), and `source-examples.md` pass confirmation.
