# Task: Fast Technical, Build, `sorry`/Axiom & Edge-Case Audit of `1337isnot1337/bsd-further`

You are running on `vibe/mistral-5-0-nano` to perform a rapid, exact technical & formal-verification audit of `https://github.com/1337isnot1337/bsd-further`.

## Instructions
1. Clone `https://github.com/1337isnot1337/bsd-further.git` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/repo_nano`.
2. Inspect `README.md`, `lean-toolchain`, `lakefile.*`, all branches (`git branch -r`), recent commits (`git log --all --oneline -n 20`), open PRs & issues (`gh pr list --repo 1337isnot1337/bsd-further --state all --limit 15`, `gh issue list --repo 1337isnot1337/bsd-further --state open --limit 15`).
3. Scan EVERY `.lean` file in the repo for:
   - `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `TODO`, `FIXME` (exact `file:line`);
   - Exact theorem signatures and statement fidelity (flag any vacuous hypotheses, `p = 2` or bad-reduction edge cases, or unstated non-degeneracy assumptions);
   - Whether it uses Mathlib (check `lake-manifest.json` / `lakefile.*`) or Pure-`Init` Lean — do NOT download a multi-GB Mathlib cache locally if it uses Mathlib (just note whether Mathlib is required so we know whether to build off-host via cloud or locally!).
4. Cross-check against our local Strong BSD (`scratch/lpi180_fable_bsd_cr/RECEIPT.md`) and `Sym^2 E` (`scratch/lpi178_pingpong/pp_fork_join_sym2_tate/STAGE_S2_VERIFY_DEEPSEEK.md`) verified theorems to identify the **3 cleanest, highest-leverage, immediately actionable PR modules or `sorry`-closures** that fit `1337isnot1337/bsd-further`'s exact style.

Write the full audit to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/NANO_AUDIT_MAP.md` and a crisp `<= 25`-line summary receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/RECEIPT_NANO.md`.
