# Frontier Math Collaboration Strike 2 — `1337isnot1337/alpoge-lean-deobfuscated` (`Guides/ArtinHolomorphy.md` Passages 1–2)

You are collaborating directly on our friend's public repository `1337isnot1337/alpoge-lean-deobfuscated` (Apache-2.0; PI explicitly requested immediate cross-pollination and help).

## Strict Guardrails
- **K-06 RAM safety:** Do NOT run `lake build` on this host (`MemAvailable < 12 GiB`). Work strictly by reading the exact Lean source files in `<= 450`-line slices (`sed -n '1,450p'`, etc.) and running lightweight Python citation checks.
- **Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST** before writing any GitHub issue or prose (direct, causally dense register; zero stock intros/filler; zero internal IDs like `LPI-*`/`SOP-*`/`P669`/`Track *`; zero `[REDACTED_SECRET:unix_home_path]` host paths; zero AI/model hype).
- Do NOT touch `/var/tmp/alpoge_erh_strike/` (a sibling worker is translating `Guides/ERH.md` there), `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/`, or `/var/tmp/math0_*`. Work exclusively inside `/var/tmp/alpoge_artin_strike/` and write your summary receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alpoge_artin_strike2_receipt.txt`.

## Step 1 — Live Non-Collision Check & Claim Issue (`CONTRIBUTING.md`)
1. Clone `https://github.com/1337isnot1337/alpoge-lean-deobfuscated` cleanly into `/var/tmp/alpoge_artin_strike`.
2. Read `CONTRIBUTING.md`, `README.md`, `Guides/ArtinHolomorphy.md`, and one already-checked guide in `Guides/` (in `<= 450L` slices) to match the repo's exact conventions, citation format (`file:line` & obfuscated identifier mapping), and verification standard.
3. Run live `gh issue list --repo 1337isnot1337/alpoge-lean-deobfuscated --state open --limit 50` and `gh pr list --repo 1337isnot1337/alpoge-lean-deobfuscated --state open --limit 30`.
4. Confirm whether **`Guides/ArtinHolomorphy.md` Passages 1–2** (`P.M30959:15-58` meromorphic normal form & removable singularities; `P.M71019:22-149` + `P.M50667:102-109` Brauer-induced critical-line character-order positivity criterion in `project-zeros`) are still unclaimed.
   - If unclaimed: open ONE crisp `apros`-styled claim issue on `1337isnot1337/alpoge-lean-deobfuscated` claiming `Guides/ArtinHolomorphy.md` Passages 1–2 (`P.M30959`, `P.M71019`, `P.M50667`).
   - If already claimed, pivot cleanly to unclaimed **`Guides/VojtaConjecture.md`** (`P.M44786:26-47`, `P.M11458:197-234`), open the claim issue for that instead, and note the pivot.

## Step 2 — Full Exact Mathematical Deobfuscation & Line-Anchored Translation
For the claimed passages (target: `Guides/ArtinHolomorphy.md` Passages 1–2):
1. Read `P.M30959`, `P.M71019`, `P.M50667`, and every transitively called obfuscated definition/lemma needed (always in `<= 450L` slices!) so 100% of mathematical objects, hypotheses, constants, and proof steps are verified directly from Lean source (ZERO guessing!).
2. Integrate a publication-grade deobfuscated mathematical exposition directly into `Guides/ArtinHolomorphy.md` (plus any companion dictionary/glossary entries expected by `CONTRIBUTING.md`), including:
   - Exact obfuscated-identifier → mathematical-meaning table (`symbol`, `file:line`, `exact Lean signature`, `mathematical meaning`)
   - Exact theorem statements matching every Lean hypothesis with zero strengthening or weakening
   - Step-by-step proof walk-through anchored to exact `file:line` citations in the obfuscated Lean source
   - Honest explicit disclosure of any remaining un-inspected upstream dependencies or subtle edge conditions
3. Write a small standalone verification script `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_alpoge_dec14_2026/verify_artin_citations.py` (`0` bare `assert`s, `3x -I` byte-identical) that mechanically verifies EVERY `file:line` and EVERY obfuscated identifier cited in your edited Markdown actually exists at that exact file & line in `/var/tmp/alpoge_artin_strike`.
4. Run any repo-native non-Lean check scripts and `$HOME/.local/bin/aletheia audit-check` on the modified files (`0` host paths, `0` internal IDs, `0` secrets).
5. Commit cleanly on a dedicated feature branch (`feat/translate-artin-passages-1-2`) in `/var/tmp/alpoge_artin_strike`. **STOP right before `gh pr create`** so we run a 60s blinded verification pass before opening the live PR!

## Step 3 — Time-Management & Receipt
By latest `11 minutes` elapsed (`660s` of `900s` timeout), ensure the commit is finalized cleanly on the feature branch, `verify_artin_citations.py` passes `3x -I` with `0` mismatches, and write a compact `<= 24`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alpoge_artin_strike2_receipt.txt` containing:
- Claim issue URL + number opened on `1337isnot1337/alpoge-lean-deobfuscated`
- Exact branch name, commit SHA, modified file paths, and diff stat
- Exact count of Lean files/identifiers/line-citations verified (`verify_artin_citations.py` `3x -I` count & SHA-256)
- Key mathematical summary of what Passages 1–2 prove inside the obfuscated Artin holomorphy proof
- Any mathematical convergences noticed with our own work (`Foundation-0/{math0,continuum,ground0}`)
- `aletheia audit-check` result & readiness for 60s blinded RO check -> live PR
