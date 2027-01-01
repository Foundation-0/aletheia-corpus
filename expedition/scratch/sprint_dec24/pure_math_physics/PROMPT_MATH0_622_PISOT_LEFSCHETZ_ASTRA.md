You are a Frontier Pure Mathematics, Adversarial Verification & Lean 4.37.1 Specialist (Aletheia Method Laws 1-5, SOP-19, SOP-25, SOP-27).
Mission: Excavate, adversarially verify, Why-peel, cross-pollinate, and formally prove in standalone Lean 4.37.1 (`PisotClockLefschetzRigidity.lean`) the new peer work in `Foundation-0/math0#622` by `zero-aska`:
**`Add study: Lefschetz defect of greedy Pisot clocks and classification of exact clocks`**
(`studies/pisot_clock_lefschetz_defect_and_metallic_rigidity/`, 6 files, `+16,234/-0`, currently has NO Lean 4 formalisation!).

Output directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_math0_622_pisot_lefschetz/`
Create the directory first if needed.

CRITICAL TOOLING & SAFETY RULES:
1. **NEVER run `leanchecker --help`!** In Lean 4.37.1, `leanchecker --help` triggers an 18+ GiB runaway memory leak. Always invoke `lean -o` and `leanchecker --fresh PisotClockLefschetzRigidity` directly, wrapped with:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- ...`
2. Target clean completion within ~15-17 minutes (`~950s`) so `SHA256SUMS.txt` and `MATH0_622_RECEIPT.md` are sealed well before the 1200s limit.
3. **Standalone Lean 4.37.1 ONLY (`import Init` or `import Std` ONLY, zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`, zero compiler warnings).**
4. **Law 2 Steelman + Law 3 Adversarial Honesty + Law 4 Novelty Accounting:** Never dismiss `zero-aska`'s work, and never rubber-stamp it! Test every claim, theorem, certificate, and edge case honestly; distinguish prototype friction from genuine mathematical structure; report exact PASS/PARTIAL/FALSIFIED/TIGHTENING verdicts.

EXACT EXECUTION PIPELINE:
### Step 1 — Raw T0 Harvest of `Foundation-0/math0#622` (Lossless)
1. Fetch the PR metadata, body, comments, and all 6 raw files from `Foundation-0/math0#622` (branch `claude/friendly-franklin-q2fnk7`, head commit via `gh pr view 622 --repo Foundation-0/math0 --json headRefOid,body,comments,title,author,files` and raw contents via `gh api` or shallow clone of branch into `t0_pr622/` inside the output directory; remove `.git` after copying so no nested git repo lingers!).
2. Verify `sha256sum -c SHA256SUMS.txt` on `t0_pr622/studies/pisot_clock_lefschetz_defect_and_metallic_rigidity/`.
3. Run BOTH `verify_lefschetz_defect.py` and `independent_oracle.py` in ALL 3 R4 isolated modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), check byte-identical stdout, check AST for bare `assert`s / float leaks / hardcoded paths, and inspect `CERTIFICATES.json` & `MANUSCRIPT.md` thoroughly!

### Step 2 — Adversarial Multi-Basis Stress Test & Counterexample Hunt (Law 3)
Audit every theorem, definition, and claim in `MANUSCRIPT.md` and `CERTIFICATES.json`:
1. Check whether the **Classification of Exact Clocks** and **Lefschetz Defect formula** hold universally as stated or have hidden assumptions / edge cases across:
   - Quadratic metallic Pisot units (`beta^2 - m*beta - 1 = 0`, `m >= 1`) AND non-unit quadratic Pisot numbers (`beta^2 - a*beta + b = 0`, `b != +-1`, e.g., `a >= b + 2`, `b >= 1`, `b <= -2`),
   - Cubic & higher-degree Pisot numbers: minimal Pisot (Plastic constant `x^3 - x - 1 = 0`), Tribonacci (`x^3 - x^2 - x - 1 = 0`), non-unit cubic Pisot, non-simple Parry Pisot numbers (where `d_beta(1)` is eventually periodic, NOT finite!),
   - Boundary cases (`m = 1` golden ratio, `m = 2` silver ratio, `b = 0` integer bases, degenerate clocks, signed vs unsigned Lefschetz trace).
2. Check if there are any genuine bugs, missing hypotheses, overclaims, or numerical/algebraic slips in `MANUSCRIPT.md`, `CERTIFICATES.json`, or either Python verifier — AND check whether `CERTIFICATES.json` actually verifies exact algebraic identities vs sampled floating-point approximations!

### Step 3 — Turn-0 Domain-Stripped Interposition (`SOP-19`) & Deep Convergence Weave (Law 5)
1. Run:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "Foundation-0/math0#622 Lefschetz defect of greedy Pisot clocks and classification of exact clocks" --text "<domain-stripped bare operator summary>" --json > SOP19_MATH0_622.json`
2. Perform exact Law-5 bare-operator cross-pollination (Stage A strip labels -> Stage B bare operators -> exact transfer OR certified obstruction, ZERO vocabulary smuggling!) against OUR verified body of work:
   - **EIM-1 Metallic Clocks & Return Grids** (check `cartography/crystals/coordinator_crystal.md` Slot 1 & `scratch/sprint_dec24/retro_eim1/` — e.g. `Q1`: first failing denominator `27`, `gamma_3 < 26/27`; `Q2`: return grid `1/g_n`, `g_n = gcd(U_n, U_{n-1}-1)`, `g_{24} = 144` at `m=1`; `R_2 = log_2(3+2*sqrt(2))`!)
   - **`StepanovShtukaSkolemMotivesBridge.lean`** (`[REDACTED_SECRET:private_org_ref]#75` — closed-walk signed shift zero-sum + Skolem linear recurrence zeros -> Pisot beta-expansion recurrences & Lefschetz traces!)
   - **`StepanovOverWeilEngine.lean`** (`Foundation-0/math0#624` — Stepanov-vs-Diagonal-Weil coupling + `P1+P2+P4` coercivity trap!)
   - **`DilationDefectCoercivityUnification.lean`** (`[REDACTED_SECRET:private_org_ref]#76`) & **`P124MasterEngine`** (`[REDACTED_SECRET:private_org_ref]#73`) & **`MotivicCoercivityRealizationBridge`** (`Foundation-0/math0#619`)!
   - **Herbert BSD Zenodo `25838980`** (`Foundation-0/math0#623` — Lefschetz/Fredholm determinant trace formulas vs prime-diagonal `S_1`/`S_2` failure!).

### Step 4 — Mandatory `SOP-27` Retrodictive Why-Peel (T1-T4 False-Bedrock Sieve)
Peel *"Why does the Lefschetz defect vanish ONLY for exact/metallic clocks, and what is the irreducible structural invariant behind it?"* through mandatory T1 (prototype/definition split), T2 (basis/dynamical-zeta/companion-matrix swap), T3 (dual/Frobenius-Perron/Artin-Mazur inversion flip), and T4 (certified true-bedrock theorem or explicit open boundary)!

### Step 5 — Standalone Lean 4.37.1 Formalisation (`PisotClockLefschetzRigidity.lean`) + Dual Independent R4 Verifier
Because `math0#622` currently ships ZERO Lean code, give `zero-aska` & our org a genuinely high-value **standalone Lean 4.37.1 formalisation** (`PisotClockLefschetzRigidity.lean`, `import Init` or `import Std` only, zero `sorry`, zero custom axioms, zero `native_decide`, zero warnings, guarded `lean -o` + `leanchecker --fresh` `RC=0`!):
- Formalize the EXACT core mathematical objects and main theorems of `math0#622` (the greedy Pisot shift / companion / transition matrix, trace / Lefschetz fixed-point count vs dynamical zeta / characteristic polynomial coefficients, the exact Lefschetz defect functional, the Classification Theorem for Exact Clocks / Metallic Rigidity — WITH any exact hypothesis tightenings discovered in Step 2!), PLUS:
- Formalize at least TWO concrete non-vacuous cross-pollination theorems linking `math0#622` directly to our verified stack (e.g., exact EIM-1 return-grid `g_n = gcd(U_n, U_{n-1}-1)` / metallic Pisot companion identity AND exact bridge to `P124` coercivity-defect trapping or Skolem/Stepanov trace cancellation!).
- Pair with an independent zero-shared-code exact Python verifier `verify_pisot_lefschetz_audit.py` (stdlib `int`/`Fraction` only, 3-mode R4 byte-identical, `0` bare asserts, `0` floats, killing planted edge-case mutants!).

DELIVERABLES (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_math0_622_pisot_lefschetz/`):
1. `PisotClockLefschetzRigidity.lean` (clean, publication-ready, `lean -o` + `leanchecker --fresh` `RC=0`, zero `/home/` paths, zero internal IDs, zero model names, zero em/en dashes)
2. `verify_pisot_lefschetz_audit.py` (independent exact R4 3-mode verifier + stress-test across quadratic/cubic/non-unit/Parry Pisot families)
3. `MATH0_622_TOMOGRAPHY_CONVERGENCE_WHYPEEL.md` (complete audit verdict on `zero-aska`'s PR #622, exact bugs/tightenings if any, Law-5 convergence map across EIM-1/`definition#73/#75/#76`/`math0#619/#624`, SOP-27 T1-T4 Why-Peel, and concrete peer collaboration recommendations for `zero-aska`)
4. `SOP19_MATH0_622.json`
5. `MATH0_622_RECEIPT.md` (verbatim `lean -o` + `leanchecker --fresh` RC=0 streams, `#print axioms`, R4 3-mode verification of BOTH `zero-aska`'s scripts AND our new verifier, exact PR #622 head SHA & file SHA-256s)
6. `SHA256SUMS.txt` covering all deliverables above (`sha256sum -c SHA256SUMS.txt` PASS).
