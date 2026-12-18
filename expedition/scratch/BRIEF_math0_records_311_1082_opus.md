ALETHEIA-SCOPE: pure-math

# Task: Package & Push Flagship Verified Records PR (`#311` `< 0.81272134509199892` & `#1082` Unconditional `D(P) > 79n/234`) to `Foundation-0/math0`

**IMPORTANT:** Work as a SINGLE agent — do **NOT** spawn background subagents!

## Objective
Package our two flagship, independently cross-verified record improvements into a clean, self-contained PR on **`Foundation-0/math0`** on branch `feat/erdos-311-1082-records` (branched from `origin/main`).
Keep all files strictly inside `studies/erdos-open-progress/erdos-311/` and `studies/erdos-open-progress/erdos-1082/` (do **NOT** touch `studies/erdos-open-progress/README.md` and do **NOT** edit `#173` yet — we will do one unified `#173` refresh once all three Wave 2 PRs are live so there are zero edit races!).

## Source Investigations (Both Passed Independent Adversarial Review with 0 Critical Gaps)
1. **Erdős Problem `#311` (and `#317` companion partial unlock):**
   - Primary source: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/peel_311_astra/` (plus baseline `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_311_astra/` for the original 23 Lean theorems and converse `-log delta(N) >= (1-o(1)) N/b(N)`!)
   - Receipts & audit context (DO NOT copy audit files or mention vendor names into the repo — read only to make sure all scope notes are accurate!): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/peel_311_astra_receipt.txt`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_311_astra_receipt.txt`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/v2_audit_peel_311_receipt.txt`.
   - **Core audited claims to present clearly & honestly:**
     - $\liminf_{N\to\infty}\frac{-\log\delta(N)}{N} < \mathbf{0.81272134509199892}$ (655-record product; exact method optimum `0.812721345091998919348...`, strictly improving the Dec 2026 `isitsolved 2612.01445` v2 bound $(\sqrt{25849}-73)/108 \approx 0.8127429817$ by `~2.164e-5`).
     - Exact six-form architectural dual barrier `0.8127213450919989` (7-word dual certificate, slacks $\ge 1.70\times 10^{-17}$, explicitly scoped to the six-form relaxation, not a lower bound on $c_*$).
     - Converse lower bound $-\log\delta(N) \ge (1 - o(1)) N / b(N)$ and grid converse.
     - Frequent-large-$\delta$ theorem: upper density $\{R_n \ge 1-\alpha\} \le 4\alpha$ ($\alpha < 1/6$) $\implies$ lower density $\{\delta(n) > e^{-0.9n}\} \ge 3/5$.
     - Companion partial unlock on **Erdős `#317`** (lcm-threshold variant only — explicitly scoped as partial, not a full resolution of `#317`): upper density $\le 6\alpha$ for $0 \le \alpha < 1/8$.
     - Include all clean `0 sorry` Lean 4.33.1 modules (baseline 23 theorems + 49 new theorems = 72 theorems, `leanchecker --fresh` RC=0, standard axioms only) and both exact-rational Python oracles (`3/3` R4 parity).
2. **Erdős Problem `#1082` (Unconditional `D(P) > 79n/234`):**
   - Primary source: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/peel_1082_astra/` (incorporating the self-contained successive-deletion proof, exact `36/107` scalar ceiling, `106/315` affine inequality, all 4 minor-gap fixes including hyperbola $n=8$ and expanded two-circle Section 5 torsion descent, and Lean 4.36.0 `Init`-only files with relative paths; also pull clean concentric-circle / hyperbola / lens-exclusion notes from `full_solve_1082_astra/` & `full_solve_1082/` as needed so the folder is 100% self-contained!).
   - Note: omit or clearly separate `NEIGHBORS.md` if it is conditional/unreviewed so every headline theorem in `erdos-1082/README.md` is strictly verified. Also be honest about Bhowmick's HAL preprint (state only what is verified without uncheckable quotes, and note our `79/234` proof is completely unconditional and does NOT depend on any unrefereed preprint!).
   - Include clean Lean 4.36.0 `Init`-only modules (`0 sorry`, `leanchecker --fresh` RC=0, relative paths) and `rational.py` / `integer.py` + `replay.sh` (`3/3` R4 parity, `166/166` negative controls).

## Mandatory Hygiene, Style & Verification Rules
1. **MANDATORY `apros` (`SOP-24`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` AND `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` before writing `README.md` files and the PR description!
2. **Work in an isolated fresh clone** at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_records_311_1082` (`git clone --depth 5 https://github.com/Foundation-0/math0.git`, checkout `-b feat/erdos-311-1082-records origin/main`).
3. **Strict Public Hygiene (Scan EVERY file before committing!):**
   - Author: `Ahraz Arifuddin <shahid@askaconsult.com>`. Never force-push.
   - **ZERO** internal IDs (`SOP-*`, `LPI-*`, `EXP-*`, `Track S*`, `CS-*`, `AUDIT-*`, `KG-*`, `Wave 1/2`, `V2`), **ZERO** host paths (`[REDACTED_SECRET:unix_home_path]`, `shahid`), **ZERO** vendor/model/CLI names (`claude`, `codex`, `astra`, `gemini`, `devin`, `qwen`, `openai`, `anthropic`, `fusion`, `opus`), **ZERO** `Co-Authored-By`, **ZERO** `__pycache__`, **ZERO** `.lake/` caches, **ZERO** compiled ELF binaries, **ZERO** files > 5 MB, **ZERO** `sorry`!
   - Re-verify `3/3` R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on the packaged Python oracles in BOTH `erdos-311/` and `erdos-1082/`, `0` floats in exact cores, `0` bare `assert`s.
4. Commit cleanly, push non-force (`git push -u origin feat/erdos-311-1082-records`), and open the PR on `Foundation-0/math0` (`gh pr create`).
5. Write a compact <=20-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_records_311_1082_receipt.txt` with `PR_URL`, `COMMIT_SHA`, `BRANCH`, `PROBLEMS_PACKAGED`, `LEAN_FILES_INCLUDED`, `R4_VERIFIED_SCRIPTS`, `HYGIENE_LEAKS=0`, `PYCACHE=0`, `CLEANUP_OK=YES`.
