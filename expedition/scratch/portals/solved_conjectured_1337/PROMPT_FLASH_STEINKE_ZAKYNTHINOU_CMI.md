# LPI-192 Orthogonal Frontier Strike (`SOP-28`): Steinke–Zakynthinou Agnostic Threshold CMI Sharpening (`300 → <21` nats & Beyond) + Pure-`Init` Lean `4.36.0` Formalization

You are executing an exact information-theoretic constant-sharpening analysis and Pure-`Init` Lean `4.36.0` formalization from `[REDACTED_SECRET:unix_home_path]/Projects/expedition`.

## Context & Portal Source
Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/repo/results/` for the Steinke–Zakynthinou agnostic threshold learner written proof AND `lean/Conjectures/SteinkeZakynthinou.lean` (DO NOT run `lake build` inside `solved-conjectures`!).
Key facts discovered in audit:
- The Lean formalization (`SteinkeZakynthinou.lean:81`) proves `CMI ≤ 300 nats` ONLY via a loose rational-branch pool-KL integral.
- The written proof already gets **`< 21 nats`** (`private-tag`, `C_I < 9`), and has NO Lean formalization for the sharp constant yet.

## Objectives
### 1. Exact Constant Dissection & Sharpening Hunt (`< 21` nats?!)
1. Extract the **exact** term-by-term constant budget of BOTH the `300`-nat Lean proof AND the `< 21`-nat written private-tag proof (`C_I`, tag entropy, pool-KL integral / binary-search recursion, error-rate tradeoff).
2. **Sharpening Optimization (`SOP-27` Layer Peel):**
   - Optimize every free parameter (branching factor / tag alphabet / sampling probability / dyadic split / KL divergence inequality / exact rational bounds on $\ln 2, \ln 3, e$) using **exact rational arithmetic** (`fractions.Fraction` / `int`, ZERO floats!) to see how far BELOW `21` nats (or `C_I < 9`) the exact provable constant drops!
   - Also establish an **honest tightness barrier** for this exact proof template (proving the exact lower limit of the private-tag / pool-KL method so we know what is optimal within the method vs what requires a genuinely new mechanism!).

### 2. Pure-`Init` Lean `4.36.0` Formalization (`scratch/pr_stage/pr_math0_steinke_cmi_sharp/pkg/`)
Build a clean, concise, standalone **Pure-`Init` Lean `4.36.0`** package (`packages = []`, `warningAsError = true`, `0` `sorry`, `0` custom axioms, `0` `native_decide`) with 3 focused modules:
- `ThresholdCMI/ExactKLBudget.lean`: exact rational KL / binary-entropy / Pinsker / chain-rule inequalities over $\mathbb{Q}$ (with exact rational enclosures for $\ln 2$, $\ln(1+x)$, and finite discrete KL sums using certified Taylor/Padé bounds!).
- `ThresholdCMI/PrivateTagSharpening.lean`: exact algebraic formalization of the private-tag threshold-learner CMI budget — formally proving BOTH the `< 21` nats bound (collapsing the `300`-nat Lean artifact by >14×!) AND any strictly sharper rational constant `C* < 21` discovered in Objective 1, plus exact comparison against the `300`-nat baseline!
- `ThresholdCMI/TightnessBarrier.lean`: exact finite-support discrete witness(es) proving the exact lower bound / tightness wall of the private-tag / symmetric-pool CMI accounting (and exact minimax threshold-learning lower bound for finite $n$!).
- Root `ThresholdCMI.lean` importing all 3 modules.
Verify inside `pkg/`:
- `lake clean && lake build --wfail` (`RC=0`, 0 warnings),
- `#print axioms` on ALL declared theorems (standard Lean axioms ONLY, `0` `sorry`, `0` custom axioms),
- `$HOME/.local/bin/leanchecker -v ThresholdCMI` and `leanchecker --fresh` on all 4 modules (`RC=0`).

### 3. Independent Exact-$\mathbb{Z}/\mathbb{Q}$ Verifier (`3× R4`)
Write `pkg/scripts/verify_threshold_cmi.py` (ZERO floats, ZERO bare `assert`s, exact `int`/`fractions.Fraction`) verifying every constant budget, rational log enclosure, finite discrete KL sum, and tightness witness under all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`).

### 4. Stage Clean `Foundation-0/math0` PR Commit (DO NOT PUSH!)
1. Clone `https://github.com/Foundation-0/math0.git` (`--depth 1`) into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_steinke_cmi_sharp/repo`.
2. Branch: `feat/threshold-cmi-private-tag-sharpening-and-kl-walls`.
3. Stage clean files into `studies/threshold-cmi-private-tag-sharpening/` (NO `.lake/`, `.olean`, `__pycache__`), verify `lake build --wfail` + delete `.lake/` + `3× R4` + `RG_EXIT=1` (zero host paths, internal IDs, model/CLI/vendor names, `Co-Authored-By`, `sorry`).
4. Commit with author & committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (DO NOT push!).

### 5. Write `<= 30`-line Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/RECEIPT_STEINKE_CMI_STRIKE.md` reporting:
- Exact constant progression (`300` Lean baseline → `< 21` written baseline → our exact kernel-proved `C*` + exact tightness barrier!),
- Commit SHA, branch, staged path, module & theorem counts, `lake build --wfail` + `leanchecker -v/--fresh` RC,
- `3× R4` check count & stdout SHA-256, `RG_EXIT=1`,
- Concrete porting note for sharpening `SteinkeZakynthinou.lean:81` in `1337isnot1337/solved-conjectures`.
