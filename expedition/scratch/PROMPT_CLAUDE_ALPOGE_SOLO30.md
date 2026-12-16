# Solo PR #30 (`1337isnot1337/alpoge-lean-deobfuscated`, `28/28` Merged + `#462` Open!)

You are in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/alpoge_solo30` (synced to `origin/main` `6478e36f`). `origin` = `1337isnot1337/alpoge-lean-deobfuscated`, `fork` = `ahrazzle/alpoge-lean-deobfuscated`. Notice `Arithmetic_part10of14.tar.gz` and `Arithmetic_part4of14.tar.gz` are already cached here (NEVER commit any `.tar.gz`!).

## Step 1 — Pick a Collision-Free High-Value Guide Target
1. First fetch latest `origin/main` (`git fetch -q origin main && git reset -q --hard origin/main`) AND run `gh pr list --repo 1337isnot1337/alpoge-lean-deobfuscated --state open --limit 30 --json number,title,files` to see EVERY file currently touched by open PRs (including our own `#462` on `Guides/HeightConjecture.md`!).
2. Choose the shortest guide NOT touched by any open PR from:
   - `Guides/EffectiveFaltings.md` (`134L`)
   - `Guides/SharpMordellConjecture.md` (`142L`)
   - `Guides/VojtaConjecture.md` (`145L`)
   - `Guides/ShafarevichVarieties.md` (`146L`)
   - `Guides/EffectiveMordell.md` (`147L`)
   - `Guides/ClassGroupsAndFields.md` (`151L`)
3. Read `Guides/<Target>.md` completely to match exact house style and pick ONE genuinely high-value un-explained proof step or bridge lemma in the guide's original MIT archive source that merits a crisp `+35` to `+55` line `### ...` subsection.

## Step 2 — Verify Original MIT Source & Reading-Edition Line Numbers (Strict Conventions!)
1. **Cache `inventory.py` outputs ONCE** (each call takes ~20–30s; NEVER call it twice on the same module!):
   ```bash
   python3 scripts/inventory.py --read . <project-XX> <Module> | cat -n > /tmp/solo30_src1.txt
   ```
   (Download any needed archive part only if missing, and NEVER `git add` any `.tar.gz`!)
2. **CRITICAL LINE-NUMBER RULE:** Every `P.Mxxxxx` and `Statements.*` line citation in `Guides/*.md` MUST be the **ORIGINAL MIT archive line number** from `inventory.py --read ... | cat -n` (NEVER shifted `Edition/` line numbers!). Reading-edition counterparts MUST be verified with `python3 scripts/edition.py --line` and linked as `Edition/...lean#La-Lb`.
3. **CRITICAL NOTATION RULE:** ZERO raw obfuscated identifiers (`w...`/`v...`) inside LaTeX math mode (`$...$` / `$$...$$`); use clean mathematical notation in equations, and sparingly backtick exact original Lean names only in prose where grounding a concrete step.
4. **Prose Style (`apros`):** Crisp, restrained, mathematically faithful exposition matching the existing guide voice (author: Ahraz Arifuddin; direct technical sentences, zero hype/filler, zero AI/model/CLI mentions, zero internal IDs).
5. **Scope:** Surgical single-subsection addition (`+35` to `+55` lines, `-0` deletions unless fixing a verified typo). Do NOT run `lake build` (repo targets Lean `v4.34.1`).

## Step 3 — Deterministic Check, Clean Push to `fork`, & Open PR
1. Run `python3 scripts/check.py` -> MUST exit `0`!
2. Run `git status` and `git diff --stat` -> MUST show ONLY the single modified `Guides/<Target>.md` tracked change (remove any `/tmp/solo30_*.txt`; NEVER stage `*.tar.gz`).
3. Create branch `git checkout -b docs/<short-slug>`, commit cleanly (NO `Co-Authored-By`, NO AI/model names, concise imperative commit message matching recent `main` style).
4. Push ONLY to **`fork`**: `git push -q -u fork docs/<short-slug>` (NEVER `--force-with-lease`).
5. Open PR against `1337isnot1337/alpoge-lean-deobfuscated`:
   ```bash
   gh pr create --repo 1337isnot1337/alpoge-lean-deobfuscated --head ahrazzle:docs/<short-slug> --base main --title "<concise title matching repo style>" --body-file - <<'EOF'
   ...
   EOF
   ```
6. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/v0_alpoge_solo30_receipt.txt`:
   ```
   PR_URL=<url>
   COMMIT_SHA=<full 40-char sha>
   TARGET_FILE=Guides/<Target>.md
   DIFF_STAT=<+X/-Y>
   CHECK_PY=RC0
   ```
