# VIBE-FIX-MATH0-PR517 · Fix P1 Verifier Binding Defect on Foundation-0/math0#517 (Fang-Huang fh3644)

## Root Defect Caught by Meta-Audit
Read the `fh3644` section of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra95_opus55_batch5/ASTRA95_BATCH5_FULL_REPORT.md` and the corresponding check in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra95_opus55_batch5/verify_batch5_meta_audit.py`.

Summary of the P1 defect on `Foundation-0/math0#517`:
- Both Fang-Huang verifiers accepted three mislabeled witness substitutions (the 8-vertex example accepted as 7-vertex, and two panel/component label swaps).
- The original mathematical disproof itself remains sound, so this is a surgical checker-hardening + mutation-coverage repair on the live PR branch of `Foundation-0/math0#517` (or a clean follow-up commit/PR if `#517` is already merged — check `gh pr view 517 -R Foundation-0/math0 --json state,headRefName` first!).

## Step-by-Step Execution
1. Inspect `gh pr view 517 -R Foundation-0/math0 --json state,headRefName,url,title`.
   - If `#517` is `OPEN`: shallow-clone `Foundation-0/math0` into `/dev/shm/fix_math0_pr517`, check out its exact head branch `headRefName`, apply the surgical fix, and push to that PR branch + post a concise, honest comment on `#517` explaining the tightened checker bindings.
   - If `#517` is already `MERGED`: shallow-clone `main` into `/dev/shm/fix_math0_pr517`, create branch `fix/fh3644-checker-witness-bindings`, apply the fix, push, and open a clean follow-up PR referencing `#517`.
2. Harden BOTH verifiers in the `fh3644` bundle so they strictly bind:
   - Exact seven-point host and mask rule (rejecting the 8-vertex substitution!)
   - Exact panel identities and long component labels (rejecting both label swaps!)
   - Add explicit regression/mutation cases testing all 3 mislabeled witness substitutions and confirming BOTH verifiers reject them deterministically (`rc != 0` / semantic failure, zero crash-as-kill!).
3. Regenerate any `R4_RECEIPT.json` and `SHA256SUMS.txt` in that study folder cleanly, then verify under `PYTHONDONTWRITEBYTECODE=1`:
   - Full 3-mode `-I -B`, `-I -O -B`, `-I -B -W error` replay (byte-identical stdout, empty stderr)
   - 100% mutation kill rate (`0` survivors)
   - `sha256sum -c SHA256SUMS.txt` 100% OK
   - `PYCACHE=0`
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and run `verify_apros_gate.py --dupes --strict` (`0/0`) on any modified markdown and on the live PR comment / follow-up PR title+body (staged AND fetched back live!).
   - Zero internal IDs (`LPI-*`, `SOP-*`, `ASTRA-*`, `OPUS-*`, `P1`, `Batch 5`), zero `/home/` paths, zero em/en dashes (`—`/`–`), zero `@`-mentions.
   - Git author/committer: `shahid arifuddin <shahid@askaconsult.com>`, zero `Co-Authored-By` trailers.
4. Clean up `/dev/shm/fix_math0_pr517`.

## Deliverable
Write a crisp `<=20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/FIX_MATH0_PR517_RECEIPT.md` listing PR URL, commit SHA, exact 3 mislabeled-witness regressions now rejected by both checkers, 3-mode replay + `SHA256SUMS.txt` + `apros 0/0` + `PYCACHE=0`.
