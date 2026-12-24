ALETHEIA-SCOPE: pure-lean

# LPI-302B Follow-Up: Independent Audit of Erdős #642 & #616 Collisions + SOP-27 Why-Peel

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi302_math_repos_sweep/`

## Background (Read First)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi302_math_repos_sweep/RECEIPT_LPI302B_REPOS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi302_math_repos_sweep/MATH_REPOS_DELTA_REPORT.md`
- Our earlier `#616` Why-Peel in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/SOP27_WHY_PEEL_LPI297.md`

## Tasks (Complete in <= 330 seconds)
1. **Audit `dumbjack/erdos-642-lean` (and compare against `shubhamphal/erdos-642` if publicly accessible):**
   - Shallow-clone `https://github.com/dumbjack/erdos-642-lean.git` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi302_math_repos_sweep/tmp_642/` (remove `tmp_642` when done!).
   - Inspect `Targets.lean` and the main proof files: verify the exact Lean theorem statement matches Erdős Problem `#642` (cycle with more vertices than chords: $f(n) \ne O(n)$, e.g. $f(n) \gg n \log n$ or $n \log\log n$? Record the exact asymptotic growth proved!).
   - Check `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `partial`, and check whether `lake build` + `#print axioms` works quickly (if Mathlib cache builds in <90s, run `lake build` + `#print axioms`; if it would require downloading a huge uncached Mathlib, DO NOT burn 5 minutes compiling Mathlib from scratch — instead perform a deep mathematical & Lean-syntax inspection of the exact proof steps, check `lakefile` / `lean-toolchain` vs local cached Mathlib toolchains, and tag honestly whether kernel-reproduced or statically-audited!).
   - Check whether our `Foundation-0/math0` repo has any active `#642` work so we know our exact status on `#642` (`CLOSED_UPSTREAM` vs `STILL_OPEN`).
2. **Audit `Javilop/erdos-616-local-transversals` (`10^-5` vs `10^-8` vs our `5t <= r+4`):**
   - Shallow-clone `https://github.com/Javilop/erdos-616-local-transversals.git` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi302_math_repos_sweep/tmp_616/` (remove `tmp_616` when done!).
   - Inspect BOTH the Lean formalization (`nearCore` and the explicit `K` hypothesis) AND the written proof of `K`-existence in the unrestricted case!
   - Answer rigorously:
     (a) Is the written proof of `K`-existence valid, or does it contain a subtle gap/circularity/hidden constant bug?
     (b) Why did Javilop get $5 + 10^{-5}$ while `1337isnot1337` got $5 + 10^{-8}$ (1000x difference!)? Is it genuinely a cleaner stability/charging constant, or a missing error term?
     (c) Compute the exact integer crossover $r^*$ where $\lceil(r+2)/(5+10^{-5})\rceil$ first beats our `Foundation-0/math0#188` bound $\lfloor(r+4)/5\rfloor$!
3. **Exact-Q Verifier (`verify_lpi302b_collisions.py`):**
   - Standalone R4-clean (`0` bare asserts, identical stdout across `-I -B`, `-I -O -B`, `-I -B -W error`, >=4 tamper rejections) verifying all exact integer crossovers (`#616`: $5t \le r+4$ vs $5+10^{-5}$ vs $5+10^{-8}$ vs $3/16$ lower bound) and any finite combinatorial/counting identities from the `#642` / `#616` proofs.
4. **Mandatory SOP-27 Why-Peel + T1–T4 False-Bedrock Sieve + 5-Lens Neighbor Excavation (`SOP27_WHY_PEEL_LPI302B.md`):**
   - Peel BOTH `#642` (why did $f(n)=O(n)$ fail? What exact extremal graph obstruction breaks linear edge density for chord-light cycles, and what true bedrock remains open?) AND `#616` (why do stability arguments around $1/5$ jump by orders of magnitude from $10^{-28} \to 10^{-8} \to 10^{-5}$ without ever approaching $3/16$? T1–T4 sieve + `U-1..U-5` unlocks!).
5. **Remove `tmp_642/` and `tmp_616/`**, and write **`RECEIPT_LPI302B_AUDIT.md`** (<= 22 lines) with:
   - Exact `#642` verdict (statement fidelity, exact growth bound proved, kernel vs static status, impact on our 14 targets),
   - Exact `#616` verdict (`K`-existence written proof audit, $10^{-5}$ vs $10^{-8}$ mechanism, exact integer crossover $r^*$),
   - R4 3-mode verifier stdout SHA-256 & tamper count,
   - SHA-256 of `SOP27_WHY_PEEL_LPI302B.md` & `verify_lpi302b_collisions.py`.
