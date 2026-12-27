# Findings

Each row gives an exact condition, a rational example and the theorem (file and line under `lean/BioThreshold/`). `R` is the number of new cases caused by one case. Doses are group size times coverage. Cooperators gain `a` and parasites `b > a` from catalysis; `P` is the share of cooperators.

| Question | Exact answer | Example | Theorem |
|---|---|---|---|
| When does an infection die out in a network of groups? | Iff some positive weighting of the cases falls in every generation. If none does, some group of cases at least replaces itself | hub with three leaves: factor `3/5` or `2` per generation | `subcritical_iff_extinct` (`Spectral.lean:264`), `dichotomy` (`Spectral.lean:186`) |
| How much uniform immunization stops it? | More than `1 - 1/R` | `R = 109/19`: more than `90/109` | `uniform_threshold` (`Spectral.lean:342`) |
| When is targeting cheaper, with contacts split by activity? | Iff two groups differ in transmission removed per dose | hub of size 1, rest of size 9: `91/100` doses, uniform needs over `900/109` | `uniform_optimal_iff` (`Immunize.lean:269`) |
| Which budget can no allocation beat? | A sum over pairs of witness vectors; exact for a hub with leaves if the hub is cheap enough | same groups: `9/10`; nine leaves: `8/9`, uniform `20/3` | `dose_floor` (`Immunize.lean:91`), `star_minimum_dose` (`Immunize.lean:382`) |
| Where does infection without immunity settle? | At 0 iff `R <= 1`, otherwise at `1 - 1/R` | `b = 1/2`, `g = 1/5`: `3/5` | `sis_threshold` (`SIS.lean:147`), `sis_endemic` (`SIS.lean:135`) |
| How far below `h = 1/R` do susceptibles end? | By more than `h I/(h+I)`, with `I` the peak | `h = 1/2`: peak at least `33673/200000` at step 19, end at most `184789/1000000` | `overshoot` (`SIR.lean:436`) |
| Can a temporary measure avoid ending below `h`? | No, if infection remains when it stops | any schedule of finite length | `temporary_policy_wall` (`SIR.lean:528`) |
| Is the peak the best step for one isolation of 3/4 of cases? | Not always; each example is proved against all other steps | peak 10, best 10; peak 19, best 18 | `timing_before_peak_claim` (`Suite/Epidemic.lean:134`) |
| When is the best sequence lost to mutation? | Iff `Q A <= a` (`Q` chance of a perfect copy, `A` and `a` fitness) | 100 sites, `A/a = 4`: kept at fidelity `99/100`, lost at `49/50` | `eigen_threshold` (`Quasispecies.lean:161`) |
| How sharp is the loss with back mutation? | Explicit floor before, explicit ceiling after | 40 sites, `A/a = 10`: `19/20` to `47/50` costs a factor above `40000` | `collapse_forty_claim` (`Suite/Selection.lean:68`) |
| Longest genome that can be kept | Largest `L` with `q^L > a/A`; a longer one needs better copying | `A/a = 10`: 229 sites at `99/100`, 44 at `19/20` | `length_ceiling` (`Quasispecies.lean:189`), `longer_needs_fidelity` (`Quasispecies.lean:231`) |
| Largest catalytic set that sustains itself from food | Unique; found by at most one pruning round per reaction | five reactions: a ring of three remains | `maxRaf_unique` (`RAF.lean:204`), `maxRaf_empty_iff` (`RAF.lean:213`) |
| Can cooperators survive better served parasites in one pool? | No: parasites per cooperator grow at least linearly | 1 among 99, `a = 1`, `b = 2`: at least `99199/19701` after 1000 rounds | `mix_ratio_linear` (`Hypercycle.lean:80`), `cooperators_vanish` (`Hypercycle.lean:133`) |
| When do compartments reverse this? | Iff their variance exceeds `(b-a)P^2(1-P)/(a(1-P)+bP)` | `a = 1`, `b = 2`, limit `1/12`: variance `4/25` lifts `1/2` to `91/159`, `1/100` drops it to `38/87` | `variance_threshold` (`Hypercycle.lean:343`), `rescue_iff` (`Hypercycle.lean:210`) |
| With `N` random founders each? | Iff `(N-1)(b-a)P < a` | 3 founders: `1/10` to `7/58`; 20: `1/2` to `61/139` | `founder_rescue_iff` (`Hypercycle.lean:497`) |
| Does acceptance prove the claim? | Yes, for all 18 kinds | 51 accepted, 109 rejected as predicted | `sound` (first at `Checker.lean:62`) |

**Lean.** 535 named theorems: 324 of theory, 211 on certificates. Core library only, no build warnings. The full kernel replay passes. Only `propext`, `Classical.choice` and `Quot.sound` are used. Record: `lean_replay.txt`.

**Python.** Three modes exit 0 with an empty error stream and identical output. 20,581 exact checks on small cases pass, all 63 fault tags occur, and 36 malformed inputs are refused. Record: `receipt.json`.

**Novelty.** N0 (known): the thresholds for spread, herd immunity, mutation, catalytic sets and group selection. N1 (known parts, newly combined): one machine-checked development in exact fractions with certificates. No literature search stands behind the N1 tag, and no new principle is claimed.

**Limits.** Time runs in discrete steps, populations are fractions, and epidemic rates are at most 1 per step. Best timing is proved per example only. The Python checker is tested against the Lean one but not verified. Nothing was fitted to data.
