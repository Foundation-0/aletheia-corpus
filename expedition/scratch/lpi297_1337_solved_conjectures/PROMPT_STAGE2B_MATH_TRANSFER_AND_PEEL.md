You are executing **Stage 2B of `LPI-297`**: Deep Mathematical Application, Concrete Transfer Verification, and Mandatory `SOP-27` Why-Peel + T1–T4 False-Bedrock Sieve on the **28 new solves in `1337isnot1337/solved-conjectures`** (`HEAD 28328e858`, cloned at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/repo/`).

ALETHEIA-SCOPE: pure-lean

NOTE: Pure mathematics and Lean 4 formal verification (combinatorics, graph theory, number theory, discrete geometry, algebra). Every claim MUST cite exact `file:line` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/repo/` and our local repos (`[REDACTED_SECRET:unix_home_path]/Projects/math0`, `[REDACTED_SECRET:unix_home_path]/Projects/continuum`, `[REDACTED_SECRET:unix_home_path]/Projects/incentre-lattices`, `[REDACTED_SECRET:unix_home_path]/Projects/bayt-al-hikma`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/`).

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/`

### Part 1: Direct Collision & Proof Audit on Our Active Erdős Targets (`#616`, `#361`, plus `#554`, `#1192`, `#1194`)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/DELTA_REPORT.md` and `NEW_SOLVES_INVENTORY.json`, then inspect the ACTUAL Lean 4 files in `repo/`:
1. **Erdős #616 (PR #2717, Erdős–Hajnal–Tuza local transversals, $\tau \le \lceil (r+2)/(5+10^{-8}) \rceil$):**
   - Check Lean axioms, `sorry` count, and whether the proof is unconditional or conditional.
   - Extract the EXACT proof mechanism that beats the classic `1/5` barrier (`5 + 10^{-8}`) and compare against the `3/16` lower-bound construction.
   - Check our own active Erdős `#616` work in `[REDACTED_SECRET:unix_home_path]/Projects/math0` / `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` — does this collide with, supersede, or sharpen our approach? Can its weighting/discharging/local-transversal mechanism transfer to any of our OTHER 13 active Erdős targets (`#151, #195, #243, #273, #311, #600, #628, #642, #644, #686, #1056, #1082`)?
2. **Erdős #361 (forbidden subset sums, $F(N,t) = \lfloor N/q \rfloor + q - 2$):**
   - Check exact Lean status (note Stage 1 flagged `partial` with sparse Freiman `3k-3` as hypothesis!). Pinpoint the EXACT missing lemma/hypothesis vs what `erdosproblems.ai` recently claimed on `#361` and vs our own `math0` work!
3. **Erdős #554 (Odd-Cycle Ramsey, PR #2720) vs Our B3 Erdős Odd-Girth Solve**, plus **#1192 (quadratic energy)**, **#1194 (perfect difference sets power saving)**, and **#120/#158/#301/#357/#404/#761**:
   - Identify every genuine lemma/construction that directly strengthens or connects to `Foundation-0/math0` or `Foundation-0/continuum`!

### Part 2: Cross-Pillar Structural Transfers (Law 5 Stage A -> B, Zero Vocabulary Smuggling)
Inspect the actual Lean/proof code in `repo/` for the highest-signal non-Erdős solves and non-`main` branches:
- **Bell–Skandera (`#2796`)** <-> our Schur–Plücker / Kähler–Schur / determinantal positivity (`continuum` / `math0`)
- **Betetermin FCC/BCC cold-spot (`#2775`)** & **Cosimple zonotope (`#2777`)** <-> our `incentre-lattices` / `continuum` / `point-charges`
- **Permutation-group expanders (`#2798`, gap `1/4`)**, **Nordhaus–Gaddum equality (`#2773`)**, **rainbow-7-cycle (`#2791`)**, **Weetman locally strongly regular (`#2793`)** <-> our spectral gap / `C_7` / trace-1 Gram moment envelope (`continuum`)
- **Jalan–Moshkovitz (`#2790`)** & **AFKK disproof (`#2786`)** <-> our Hadamard emergence / Boolean Fourier / FWHT
- **Non-`main` branches (`review/tutte-growth-sequences-1222`, `review/planar-distance-moments`)** <-> our matroid/moment envelopes.
For EACH candidate transfer, apply the **4-Step Bare-Form Transfer Test** (`bare operator -> exact match -> 1 concrete check -> PASS/FAIL`). Kill fake analogies brutally!

### Part 3: Independent Exact-$\mathbb{Q}$ Verification Script (`verify_lpi297_transfers.py`)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/verify_lpi297_transfers.py` (stdlib exact `int`/`fractions.Fraction` only, **0 bare `assert`s**, 3-mode R4 parity: `-I -B`, `-I -O -B`, `-I -B -W error` bit-identical!) that independently verifies **at least 4 concrete transferred mathematical claims/constructions** from `1337`'s new solves (for example: Erdős `#616` `3/16` lower bound & `1/(5+10^{-8})` threshold check, Erdős `#361` $F(N,t)=\lfloor N/q\rfloor+q-2$ extremal table & obstruction boundary, Betetermin FCC vs BCC lattice Gram determinants / theta-shell counts, Bell–Skandera / Nordhaus–Gaddum / `C_7` exact rational identities, or a concrete sharpening on one of our active problems!). Include tamper-rejection self-tests!

### Part 4: Mandatory `SOP-27` Recursive Why-Peel + T1–T4 False-Bedrock Sieve
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/SOP27_WHY_PEEL_LPI297.md`:
- Peel **at least 4 layers deep** on:
  1. Why `#616` beats `1/5` by `10^{-8}` (where is the true bottleneck between `3/16` and `1/5`, and is `5+10^{-8}` a prototype artifact [T1] or a true discharging/covering transition?),
  2. Why `#361` stalls on sparse Freiman `3k-3` (T1–T4 diagnosis of what is still missing for an unconditional proof),
  3. Why the non-Erdős cluster (`Bell-Skandera`, `FCC/BCC cold-spot`, `Cayley 1/4`, `Nordhaus-Gaddum`, `C_7`, `Jalan-Moshkovitz`) converges onto the SAME finite-dimensional positivity / Gram-spectral / Fourier-character bedrock as our own `continuum` / `math0` / `incentre-lattices` work — stopping cleanly at certified bedrock (T4) or explicitly tagging `FALSE_BEDROCK_SUSPECT` where open!

### Part 5: Deliverables & Receipt
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/MATH_TRANSFER_REPORT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/SOP27_WHY_PEEL_LPI297.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/verify_lpi297_transfers.py` (verified across 3 R4 modes + tamper rejection!)
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/RECEIPT_STAGE2B_TRANSFER.md` (**STRICTLY `<= 25` lines!**):
   - Exact verdict on Erdős `#616` and `#361` (unconditional vs conditional, `sorry` count, collision impact on our 14 targets)
   - Top 4 verified bare-operator transfers (`PASS`/`FAIL`) + `verify_lpi297_transfers.py` 3-mode R4 SHA-256
   - `SOP-27` Why-Peel bedrock / T1–T4 verdict
   - Top 2 immediate actionable PR/proof strikes for our repos (`math0` / `continuum` / `incentre-lattices`)
   - SHA-256 of all 3 deliverables.
