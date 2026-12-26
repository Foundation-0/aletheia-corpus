# Brief: Core Org Convergence — `Foundation-0/ground0` Theorem Accrual, Stranded PR Audit & `SOP-15` Breakthrough Trackers

**Role:** Core Repo Convergence & Theorem Accrual Engineer (`gemini-4-neon-xhigh`)
**Constraints:**
- `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `python3 -I -B`, `< 500 MiB` peak RSS.
- **MANDATORY `SOP-24` (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting any PR body, issue comment, or public README/doc!
- **SOP-11b Build-in-Public:** Push cleanly to our org repos (`Foundation-0`, `Moissanite-Labs`), ONE consolidated PR per repo (update existing open PR in place if appropriate), `0` secrets, `0` `/home/<user>` paths, `0` internal IDs (`LPI-*`, `SOP-*`, `B18–B25`, `EXP-Q*`, `AUDIT-*`) in public text, `WEIGHTS=0`, exact `3x -I -B` verification.

## Tasks

### 1. Accrue Wave-4/5 Verified Theorems into `Foundation-0/ground0`
PI standing directive: *"all new theorems should keep accruing to the foundation-0/ground0 repo"*.
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/ground0` (or clone/fetch `Foundation-0/ground0`), check `gh pr list -R Foundation-0/ground0` and its existing structure/schema/CI/tests/Lean checks.
2. Read the exact verified receipts (all `< 35L`) and their corresponding repo commits:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B25_INCENTRE_SPHERE_COVER_DEC12.md` (`Foundation-0/incentre-lattices#121`, `15ea5092`: Split four-cube antipodal sphere cover $L \ge 34961521/63245986 > 11/20 > 67/130$, sharp algebraic endpoint $1 - 1/\sqrt{5}$, 4D `1,179,648` & 8D `2,359,296` exact rational certificates, `C_8 = 29/40`, plus honest $m=6,8$ & repetition obstructions).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B21_PCWSC_ROBUST_CUT_RANK_DEC12.md` (`Moissanite-Labs/pc-wsc#12`, `23e1d4e`: Exact rational $\kappa^*$ modular-wrap thresholds, `0` violations of robust cut-rank $Y = Z + G + E$ ($G \in 2^q\mathbb{Z}$), live `SmolLM2-135M` 2-bit KV `-65.0%` KL win & honest 2.5-bpw weight obstruction).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B19_HISTORIA_W3_DEC12.md` (`Foundation-0/hist0ria#6`, `1baa646c`: 1877 Zolotarev `Z10` rational whitening minimax cert beating Newton-Schulz `3.15x` / `eigh` `1.51x`, 1812 Gauss LNS32 Viterbi zero-underflow cert + softmax obstruction, collapsed Padé `tanh`).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B18_SILIQUANT_BEAT_IMATRIX_DEC12.md` (`Moissanite-Labs/siliquant#153`, `1670cef`: Matched-byte `PC-WSC-W` dominance over `llama.cpp + imatrix` across 210 projections of `SmolLM2-135M`).
3. Fold these verified theorems, exact rational invariants, primary-source links, and honest obstructions cleanly into `Foundation-0/ground0` matching the repo's exact registry/verification format. Run ALL existing repo checks + `3x -I -B` determinism + `aletheia audit-check` (`PASS`), push 1 clean branch/PR to `Foundation-0/ground0`, and wait for CI green!

### 2. Update `SOP-15` Breakthrough Tracker Issues Across Core Repos
Check for existing open Breakthrough Tracker issues (create one if missing) on:
- `Foundation-0/incentre-lattices` (log PR `#121` split four-cube $L \ge 34961521/63245986 \to 1 - 1/\sqrt{5}$ + cross-repo link to `ground0` & `pc-wsc`)
- `Moissanite-Labs/pc-wsc` (log PR `#12` robust cut-rank modular wrap `-65.0%` KV KL + cross-repo link)
- `Moissanite-Labs/siliquant` (log PR `#153` live `llama.cpp` matched-byte win over `imatrix`)
- `Foundation-0/hist0ria` (log PR `#6` Wave 3 `Z10` whitening + LNS32 Viterbi + collapsed Padé)
Post concise, factual `apros`-polished comments (`0` internal IDs, `0` host paths).

### 3. Audit & Report Stranded `APPROVED` / Review-Pending Core PRs
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_CORE_BRAID_DEC12.md` (`22L`) and check the current open PR state across `Moissanite-Labs` and `Foundation-0` repos flagged there (do NOT force-merge anything without checking CI/reviews; list exact `READY_TO_MERGE` vs `CHANGES_REQUESTED` status, and if any small non-overlapping CI/review fix on an open PR in `ground0` is needed, fix it cleanly).

## Final Receipt
1. Write compact `<= 28`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_GROUND0_ACCRUAL_DEC12.md` (PR URL, commit SHA, CI status, Tracker comment URLs, stranded PR table).
2. Final turn: call `post_message` (`<= 8` lines, `<= 1,500 B`, `[done]` with receipt path + key URLs) AND `swarm_wait(since=<head>)` in the SAME final turn.
