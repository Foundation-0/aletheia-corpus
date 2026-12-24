# Brief: Finish Erdős #311 Palomar Submission Package + Forum/Post Drafts (Resume Fast!)

ALETHEIA-SCOPE: pure-math
Work as a SINGLE agent — do NOT spawn background subagents!
Git author/committer: `Ahraz Arifuddin <shahid@askaconsult.com>`. Never force-push. Never add `Co-Authored-By`.

## Mandatory Writing Gate (SOP-24)
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` before writing `README.md`, submission sheet, or forum/post drafts.

## Context & Fast-Resume Hints
The previous run timed out while staging `/tmp/math0_palomar_311`. DO NOT waste time re-discovering Palomar schema or re-downloading Mathlib from scratch!
1. **Use our already-verified `#1082` Palomar package as the exact reference template** (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/palomar_packages/erdos-1082-record/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PALOMAR_ERDOS_1082_SUBMISSION_SHEET.md` — already validated against `palomar/strassen-converse` & `palomar/barba-dyadic`!).
2. **Reuse any existing `.lake` cache on disk**! Check `/tmp/math0_palomar_311`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_311_astra/`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/peel_311_astra/`, and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_records_311_1082/studies/erdos-311-unit-fraction-barrier/` FIRST! If a pre-built `.lake` directory exists for the exact same Lean 4.33.1 Mathlib toolchain, copy/reuse it so `lake build` finishes in seconds instead of rebuilding Mathlib!
3. **CRITICAL PRIOR-ART DEDUP RULE:** Do **NOT** claim Erdős `#317` upper density $\le 6\alpha$ as newly discovered here (`#317` is already in open `Foundation-0/math0#165`). Keep this package laser-focused on Erdős `#311`:
   - $\liminf_{N\to\infty} (-\log \delta(N))/N < \mathbf{0.81272134509199892}$ (655-record product, beating Dec 2026 `isitsolved 2612.01445` $(\sqrt{25849}-73)/108 \approx 0.8127429817$ by `~2.164e-5`),
   - 17-digit-tight six-form architectural dual barrier `0.8127213450919989`,
   - Converse $-\log \delta(N) \ge (1-o(1)) N/b(N)$ and frequent lower density $\ge 3/5$,
   - 72 Lean 4.33.1 theorems with `0 sorry` (`Challenge.lean` + `Solution.lean` cleanly aligned, standard axioms only).

## Exact Steps
1. Inspect what is already built in `/tmp/math0_palomar_311` and check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/palomar_packages/erdos-1082-record/` to match the exact clean Palomar branch layout (dedicated branch `palomar/erdos-311-record` on `Foundation-0/math0`, NO PR to `main`!).
2. Assemble the clean `#311` Palomar package (`Challenge.lean`, `Solution.lean`, `formalization.yaml` with valid Palomar schema enums and honest provenance + prior-manuscript metadata matching `#1082`, `lakefile.*`, `lean-toolchain`, exact Python reproduction verifier(s), `README.md` in `apros` prose, `SHA256SUMS`).
3. Verify ALL gates:
   - `lake build` RC=0, `0 sorry` in `Solution.lean`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
   - `$HOME/.local/bin/leanchecker --fresh` RC=0!
   - Python exact verifier(s): `3/3` R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s, `0` floats in exact core, `PYCACHE=0`).
   - `sha256sum -c SHA256SUMS` RC=0!
   - `$HOME/.local/bin/aletheia audit-check <pkg_dir> --safety-scan` PASS!
   - Hygiene: `0` internal IDs (`Track S*`, `SOP-*`, `EXP-*`, `LPI-*`, `V2`, `v2`, `AUDIT-*`, `CS-*`), `0` `[REDACTED_SECRET:unix_home_path]` paths in repo files, `0` `Co-Authored-By`, `0` `#317` overclaiming!
4. Commit (`Ahraz Arifuddin <shahid@askaconsult.com>`) and push NON-FORCE to `Foundation-0/math0` branch `palomar/erdos-311-record`.
5. Export clean local copy (no `.git`/`.lake`/`__pycache__`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/palomar_packages/erdos-311-record/`.
6. Write:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PALOMAR_ERDOS_311_SUBMISSION_SHEET.md` (every exact copy-paste field for `submit.palomar-registry.org`, referencing exact pushed commit SHA!),
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/DRAFT_FORUM_AND_POST_ERDOS_311.md` (`apros` voice: draft comment for `https://www.erdosproblems.com/forum/thread/311` + short X / announcement draft — DO NOT post externally!),
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/palomar_erdos311_receipt.txt` (`<=20L` with `BRANCH`, `COMMIT_SHA`, `LOCAL_PKG_DIR`, `SUBMISSION_SHEET`, `DRAFT_POSTS_FILE`, `LAKE_BUILD_RC`, `LEANCHECKER_RC`, `R4_PARITY`, `SHA256SUMS_RC`, `AUDIT_CHECK`, `HYGIENE_LEAKS`, `TMP_CLEANED`).
7. Clean up `/tmp/math0_palomar_311`.
