# Frontier Math Collaboration Strike 1 — `1337isnot1337/alpoge-lean-deobfuscated` (`Guides/ERH.md` Passages 1–2)

You are collaborating directly on our friend's public repository `1337isnot1337/alpoge-lean-deobfuscated` (Apache-2.0; PI explicitly requested immediate cross-pollination and help).

## Strict Guardrails
- **K-06 RAM safety:** Do NOT run `lake build` on this host (`MemAvailable < 12 GiB`). Work strictly by reading the exact Lean source files, repo guides, and Python verification scripts.
- **Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST** before writing any GitHub issue or prose (direct, causally dense register; zero stock intros/filler; zero internal IDs like `LPI-*`/`SOP-*`/`P669`/`Track *`; zero `[REDACTED_SECRET:unix_home_path]` host paths; zero AI/model hype).
- Do NOT touch `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/` or `/var/tmp/math0_*`. Work exclusively inside `/var/tmp/alpoge_erh_strike/` and write your summary receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alpoge_erh_strike1_receipt.txt`.

## Step 1 — Live Non-Collision Check & Claim Issue (`CONTRIBUTING.md`)
1. Clone `https://github.com/1337isnot1337/alpoge-lean-deobfuscated` cleanly into `/var/tmp/alpoge_erh_strike`.
2. Read `CONTRIBUTING.md`, `README.md`, `Guides/ERH.md`, `Guides/ArtinHolomorphy.md`, and one already-checked guide (e.g. `Guides/RationalAbc.md` or another checked guide in `Guides/`) to match the repo's exact structure, citation format (`file:line` & obfuscated identifier mapping), and quality standard.
3. Run live `gh issue list --repo 1337isnot1337/alpoge-lean-deobfuscated --state open --limit 50` and `gh pr list --repo 1337isnot1337/alpoge-lean-deobfuscated --state open --limit 30`.
4. Confirm whether **`Guides/ERH.md` Passages 1–2** (`P.M66326:14-30 -> P.M14558 -> P.M56340`; `P.M42408:52-73 -> P.M97673` in `project-zeros`) are still unclaimed.
   - If unclaimed: open ONE crisp `apros`-styled claim issue on `1337isnot1337/alpoge-lean-deobfuscated` stating clearly that we are translating `Guides/ERH.md` Passages 1–2 (`P.M66326`/`P.M14558`/`P.M56340` and `P.M42408`/`P.M97673`) and linking our upcoming PR.
   - If `Guides/ERH.md` Passages 1–2 were just claimed by someone else, pivot seamlessly to unclaimed **`Guides/ArtinHolomorphy.md` Passages 1–2** (`P.M30959:15-58`; `P.M71019:22-149` + `P.M50667:102-109`), open the claim issue for that instead, and note the pivot clearly.

## Step 2 — Full Exact Mathematical Deobfuscation & Line-Anchored Translation
For the claimed passages (target: `Guides/ERH.md` Passages 1–2 on `project-zeros`):
1. Read EVERY referenced Lean source file (`P.M66326`, `P.M14558`, `P.M56340`, `P.M42408`, `P.M97673`) in full AND trace every transitively called obfuscated definition, constant, structure, and theorem needed so that **100% of mathematical objects, hypotheses, constants, norms, test functions, prime sums, and proof steps are verified directly from Lean source** (ZERO guessing, ZERO hand-waving!).
2. Produce a crystal-clear, publication-grade deobfuscated mathematical exposition integrated directly into the repo's exact target file(s) (`Guides/ERH.md`, plus any companion `Edition/` or dictionary/glossary entries expected by `CONTRIBUTING.md`), including:
   - Exact obfuscated-identifier → mathematical-meaning dictionary table (`symbol`, `file:line`, `exact Lean type/signature`, `mathematical meaning`)
   - Exact mathematical theorem statements matching the Lean hypotheses **without strengthening or weakening a single condition**
   - Step-by-step proof walk-through anchored to exact `file:line` citations in the obfuscated Lean proof (`P.M66326` → `P.M14558` → `P.M56340` one-sided smoothed Frobenius prime-sum upper bound; `P.M42408` → `P.M97673` weighted $L^1$ exponential integrability → zero-free half-plane)
   - Honest list of any subtle edge-cases, technical hypotheses, or un-inspected upstream dependencies explicitly flagged (never hidden!).
3. Write a small standalone verification script `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_alpoge_dec14_2026/verify_erh_citations.py` (`0` bare `assert`s, `3x -I` byte-identical) that mechanically verifies EVERY `file:line` and EVERY obfuscated Lean identifier cited in your edited Markdown actually exists at that exact file & line in `/var/tmp/alpoge_erh_strike`!
4. Run any repo-native lint/format/check scripts in `/var/tmp/alpoge_erh_strike` (without running `lake build`) and run `$HOME/.local/bin/aletheia audit-check` on the modified files (`0` host paths, `0` internal IDs, `0` secrets).
5. Commit your changes cleanly on a dedicated feature branch (e.g. `feat/translate-erh-passages-1-2`) in `/var/tmp/alpoge_erh_strike`. **STOP right before `gh pr create`** so we can run a 60-second independent blinded cross-family verification pass before opening the live PR on our collaborator's repository!

## Step 3 — Time-Management & Receipt
By latest `11 minutes` elapsed (`660s` of `900s` timeout), ensure the commit is finalized cleanly on the feature branch, `verify_erh_citations.py` passes `3x -I` with `0` mismatches, and write a compact `<= 24`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alpoge_erh_strike1_receipt.txt` containing:
- Claim issue URL + number opened on `1337isnot1337/alpoge-lean-deobfuscated`
- Exact branch name, commit SHA, modified file paths, and diff stat in `/var/tmp/alpoge_erh_strike`
- Exact count of Lean files/identifiers/line-citations verified (`verify_erh_citations.py` `3x -I` count & SHA-256)
- Key mathematical summary of what Passages 1–2 actually prove (exact constants/operators/method discovered inside the obfuscated ERH proof!)
- Any unexpected mathematical convergences noticed with our own work (`Foundation-0/{math0,continuum,ground0}`)
- `aletheia audit-check` result & readiness for 60s blinded RO check -> live PR
