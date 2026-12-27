# Async VLSI RTL & Formal Defect Closure (R2 Finish): `Foundation-0/silic0n#14` (`D1`–`D6`)

Your R1 work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_silic0n_pr14_fix/silic0n_repo` already updated `async_codec_ref.sv`, `verify_async_vlsi_interconnect.py`, `async_codec_netlist.json`, and added `verify_codec_faults.py` & `yosys_check.py`, right before timing out on `RuntimeError: unknown cell $_DLATCH_N_open`!

## Fast, Root-Cause R2 Completion Steps
Work exclusively inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_silic0n_pr14_fix/silic0n_repo` (keep `PYTHONDONTWRITEBYTECODE=1`, and delete `studies/async-vlsi-interconnect/__pycache__/` before committing!).

1. **Inspect R1 Changes & Fix `$_DLATCH_N_open` Root Cause:**
   - Run `git status` and inspect why Yosys emitted `$_DLATCH_N_open` (or why `verify_codec_faults.py` / `yosys_check.py` threw `RuntimeError: unknown cell $_DLATCH_N_open`).
   - Remember: in dual-rail / asynchronous completion RTL, check whether `$_DLATCH_N_open` is an intentional C-element / Muller latch vs an unintended combinational latch from a missing `else` branch!
     - If unintended latch: fix the combinational RTL so it is purely glitch-free/latch-free where intended!
     - If intentional Muller C-element / latch: implement exact `$_DLATCH_N_open` semantics (and its fault/mutant models!) cleanly in the gate-level verifier!
2. **Confirm ALL 6 Peer-Audit Defects (`D1`–`D6` from `gh api repos/Foundation-0/silic0n/issues/comments/8107043435 --jq .body`) Are Closed at the Root:**
   - `D1` (shared strobe claim): RTL + docs/README strictly match synthesized hardware.
   - `D2` (missing constant-weight condition): exact constant-weight check added and verified across all codewords.
   - `D3` (Frontier B): fixed and regression-tested.
   - `D4` (`Sparse LWC-12` dominates `FPF-11`): dominance table, prose, and exact rational verification updated honestly.
   - `D5` (CRITICAL — `32/128` RTL flips asserted `valid_o=1` with `25` silent wrong outputs): verify **`0` silent wrong outputs** (`valid_o=0` on every illegal / single-bit-corrupted input!) across exhaustive fault injection AND gate-level Yosys netlist!
   - `D6` (`19/223` surviving RTL mutants): verify strengthened testbench / dead-gate cleanup and report exact before/after mutant kill counts transparently (aim for `100%` kill rate on reachable gates, documenting any algebraically equivalent mutants explicitly!).
3. **Full Verification & Hygiene:**
   - Run Yosys synthesis/netlist check and all verification scripts in 3-mode R4 parity (`PYTHONDONTWRITEBYTECODE=1`, `-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s, exit 0, empty stderr, identical deterministic stdout SHA-256).
   - Remove `__pycache__` and any temporary files; check whether `verify_codec_faults.py` / `yosys_check.py` belong in the PR (include if clean & referenced in `SHA256SUMS`, or remove if scratch).
   - Regenerate `SHA256SUMS` and confirm `sha256sum -c SHA256SUMS` passes 100%.
   - Confirm ZERO `[REDACTED_SECRET:unix_home_path]` host paths, ZERO secrets, ZERO `__pycache__`.
4. **Commit, Push, and Post `apros`-Gated Reply on `Foundation-0/silic0n#14`:**
   - Commit cleanly and push to PR `#14`'s head branch (`git push`).
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
   - Draft a crisp technical reply addressing `D1`–`D6` point-by-point with exact commit SHA, before/after counts (`D5`: `25 -> 0` silent wrong; `D6`: exact mutant kills), Yosys gate count, and `3× R4` stdout SHA-256. Check once-per-thread footer discipline on PR `#14` (`> Automated posting by agentic team with human oversight.` ONLY if not already posted by our account in `#14`).
   - Gate draft (and any edited README/PR text) via:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict`
     until `0 failure(s), 0 warning(s)`!
   - Post via `gh pr comment 14 --repo Foundation-0/silic0n --body-file <draft>`, read back live via `gh api`, and verify `verify_apros_gate.py --dupes --strict` returns `0/0` PASS on the live read-back!
5. **Write Receipt:**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_silic0n_pr14_fix/FINDINGS.md` (`<=30` lines) with commit SHA, live comment URL, exact `D1`–`D6` closure numbers, Yosys gate counts, `3× R4` SHA-256, `SHA256SUMS` count, and live `apros 0/0` PASS.
