# Pure-Neon Strike: Local Lean 4.36.0 Verification, SOP-27 Peel, and `Foundation-0/math0` PR for Erdős #1157 Exact Three-Edge Extremal Thresholds (`cloud1`)

## Strict Rules
- **Pure-Neon Local Execution:** Do NOT invoke external CLIs (`codex`, `vibe`, `hermes`, `claude`, `opencode`, `qwen`, `devin`, `muse`, `commandcode`). Use only built-in tools, Python (`python3 -I -B`), and native Lean 4.36.0 (`$HOME/.local/bin/lean`, `$HOME/.local/bin/leanchecker`).
- **Zero Leaks & `apros` Prose:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing public `README.md`, `PR_BODY.md`, and `HEADLINER_ENTRY.json`. Zero `[REDACTED_SECRET:unix_home_path]` paths, zero internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `cloud1`), zero model/CLI/vendor names, zero `Co-Authored-By` trailers. Author/committer: `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.
- **Zero 3rd-Party Pushes (`SOP-23`):** Stage our `Foundation-0/math0` PR locally ONLY (do NOT push).

## Input
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud1_erdos_combinatorics/PART1_LEAN.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud1_erdos_combinatorics/PART2_PYTHON.md`
- Working output dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud1_erdos_combinatorics/verified/`

## Tasks
1. **Extract & Independently Kernel-Verify Locally:**
   - Extract the Pure-Init Lean file to `verified/Erdos1157ThreeEdgeThresholds.lean` and Python oracle to `verified/verify_erdos1157_thresholds.py`.
   - Compile natively with `$HOME/.local/bin/lean -DwarningAsError=true` (generate `.olean`) and run `$HOME/.local/bin/leanchecker -v` + `--fresh`. Confirm `#print axioms` lies strictly within `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`.
   - Run `3× R4` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verified/verify_erdos1157_thresholds.py`, confirming 0 AST `Assert` nodes and all negative controls rejected.
2. **Mathematical Rigor Audit & SOP-27 Peel:**
   - Verify the exact complementation bridge $P(v,w,u) = \operatorname{ex}_{v-w}(v, \mathcal{F}(v-u-1, 3; v-w))$, the general inequality $12v \ge b(5w - L(b,w,u))$ where $L(b,w,u) = \lfloor ((b-1)(b-2)u + 2w)/4 \rfloor$, and the infinite exact thresholds $V_7(t) = 23 + 35t$, $V_8(t) = 24 + 38t$ strictly beating the published generalised second Johnson bound (arXiv:2410.22607).
   - Peel the mechanism (SOP-27): write `verified/SOP27_PEEL.md` checking whether the same block-splitting double count generalizes to $V_9(t)$ or $r \ge 4$ edges! If a quick exact bonus theorem ($V_9(t)$ or exact threshold) drops out cleanly in Lean 4.36.0, include it!
3. **Stage Clean `Foundation-0/math0` PR (ONLY IF VERIFIED_PASS; Do NOT Push):**
   - Clone `Foundation-0/math0` (`--depth 1`) to `/tmp/pr_math0_erdos1157_thresholds`, create branch `feat/erdos-1157-exact-three-edge-thresholds`.
   - Place verified Lean file, Python oracle, and `apros`-voiced `README.md` under `studies/erdos-1157-three-edge-thresholds/`.
   - Write `verified/PR_BODY.md` and `verified/HEADLINER_ENTRY.json` (valid JSON matching `math0#200` `site/records.json` `headliners` schema, placeholder `url`, `apros` prose).
   - Run zero-leak grep across staged dir + PR body + headliner JSON. Commit as `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`. Do NOT push.
4. **Finish Protocol (SOP-17):**
   - Write compact `verified/FINDINGS.md` (`<=30L`, verdict, exact formulas, `leanchecker -v` & `3× R4` receipts, SHA-256 hashes, branch & commit SHA).
   - Call `post_message` (`<=8L`/`<=1500B` `[done]` with `FINDINGS.md` path, SHA-256, verdict, commit SHA) AND `swarm_wait` in the same final turn.
