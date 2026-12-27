# Async VLSI RTL & Formal Defect Closure: `Foundation-0/silic0n#14` (`D1`–`D6`)

You are the lead hardware verification and asynchronous VLSI engineer closing six concrete peer-audit findings (`D1`–`D6`) on pull request `#14` of `Foundation-0/silic0n`.

## Workspace & Isolation
- Work exclusively inside a fresh clone in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_silic0n_pr14_fix/silic0n_repo` (do NOT touch any other checkout of `silic0n` on disk).
- Clone `Foundation-0/silic0n` and check out PR `#14`'s branch cleanly via `gh pr checkout 14` (or `git fetch origin pull/14/head` + push to the PR's head branch on `origin`).

## Step 1: Fetch the Live Peer Audit Comment
Run:
```bash
gh api repos/Foundation-0/silic0n/issues/comments/8107043435 --jq .body
```
Also inspect the current PR `#14` body and file list via `gh pr view 14` so you see every single claim and artifact in context.

## Step 2: Diagnose and Fix ALL 6 Defects (`D1`–`D6`) Rigorously
Do not patch symptoms — fix root causes in the RTL, formal/exact verification scripts, Yosys synthesis/netlist checks, mutation tests, and prose/README/PR documentation:
- **`D1`** (shared strobe claim): Fix the RTL or tighten the exact architectural claim and testbench so strobe semantics match the actual synthesized hardware with zero ambiguity.
- **`D2`** (missing constant-weight condition): Add the missing formal/exact constant-weight invariant check and prove/verify it across every codeword and transition.
- **`D3`** (Frontier B): Fix the Frontier B gap or boundary condition identified by the peer audit and add an explicit regression check.
- **`D4`** (`Sparse LWC-12` dominates `FPF-11`): Reconcile the Pareto/dominance analysis honestly — if `Sparse LWC-12` strictly dominates `FPF-11` under the stated metric, update the tables, prose, and formal dominance theorem honestly rather than hiding or mislabeling it (or clearly state the exact regime/metric where each wins, backed by exact rational verification).
- **`D5` (CRITICAL — `32/128` RTL flips assert `valid_o=1` with `25` silent wrong outputs!):** This is the highest-priority hardware safety defect. Find why single-bit/codeword flips in the RTL still assert `valid_o=1` and emit corrupted payloads silently. Redesign the dual-rail / completion-detection / constant-weight validity logic in the Verilog/SystemVerilog RTL so that EVERY illegal / single-bit-corrupted input state is rejected (`valid_o=0`, ZERO silent wrong outputs across all `128` or exhaustive single-bit/double-bit fault injections!), and verify with both an exact simulator/truth-table check and Yosys gate-level verification!
- **`D6`** (`19/223` surviving RTL mutants): Strengthen the testbench / fault-injection suite (and remove dead/redundant RTL logic if mutants survive due to unreachable gates) to kill the surviving mutants and report exact mutant kill counts transparently.

## Step 3: Full Verification (Exact + Yosys + 3-Mode R4 + SHA256SUMS)
- Run Yosys synthesis/equivalence/gate-count checks (check available `yosys` / `iverilog` / `verilator` in PATH) on the repaired RTL.
- Run all Python verification scripts in 3-mode R4 parity (`PYTHONDONTWRITEBYTECODE=1`):
  - `python3 -I -B ...`
  - `python3 -I -O -B ...`
  - `python3 -I -B -W error ...`
  Zero bare `assert`s, exit 0, empty stderr, identical deterministic stdout SHA-256 across all 3 modes.
- Regenerate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` passes 100%.
- Ensure zero host home paths (`[REDACTED_SECRET:unix_home_path]`), zero secrets, zero `__pycache__`, zero untracked scratch artifacts in the commit.

## Step 4: Push, Update PR `#14`, and Post `apros`-Verified Reply
- Commit with a clean descriptive message and push to PR `#14`'s head branch.
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/clean-writing.md` if needed) before drafting any public GitHub text.
- Write a crisp, honest technical reply addressing `D1`–`D6` point by point with exact before/after numbers, commit SHA, and SHA-256 receipts (zero em-dashes, zero internal workflow IDs, British/Raz technical prose, and check whether the PR thread already has `> Automated posting by agentic team with human oversight.` so we follow once-per-thread discipline).
- Gate the draft reply AND any updated PR body/README through:
  `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict <draft_file>`
  until it reports `0/0` PASS.
- Post the reply to `Foundation-0/silic0n#14` via `gh pr comment 14 --body-file ...`, then read the live comment back via `gh api` and run `verify_apros_gate.py --dupes --strict` on the live read-back too!

## Step 5: Write Compact Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_silic0n_pr14_fix/FINDINGS.md` (`<=30` lines) with:
- Commit SHA pushed to `Foundation-0/silic0n#14`
- Live comment URL
- Exact before/after results for `D1`–`D6` (especially `D5` silent-wrong count `25 -> 0` and `D6` mutant kill rate)
- Yosys gate counts, `3× R4` SHA-256, `SHA256SUMS` count, and live `apros` `0/0` status.
