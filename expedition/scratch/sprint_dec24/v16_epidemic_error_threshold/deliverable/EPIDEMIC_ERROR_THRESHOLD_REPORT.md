# Exact thresholds for epidemics, mutation and cooperation

Infections, gene sequences and cooperating molecules all multiply, and something always works against them: recovery, copying errors, parasites. In each case a sharp line separates loss from survival. This report states where the line lies in simple standard models, gives examples in exact fractions, and names the machine-checked theorem behind each statement.

Locations such as `SIR.lean:436` are file and line under `lean/BioThreshold/`.

## Method

**No eigenvalues.** The usual threshold for spread in a network is the largest eigenvalue of a matrix, which is often irrational. The proofs use witness vectors instead. A witness is a list of fractions that anyone can check by multiplication, and one of the two kinds of witness always exists.

**No rounding without a bound.** All numbers are fractions. In long epidemic runs the exact fractions double in length at every step, so those runs are enclosed between decimals rounded down and rounded up. The enclosure itself is proved correct (`Encl.orbit`, `Bracket.lean:89`).

**Limits in time.** "Vanishes" means that the value falls below every positive number and stays there. "Settles at" means that the distance vanishes.

## 1. Spread between groups

`K[i][j]` is the expected number of new cases in group `i` caused by one case in group `j`. A weighting is a positive number per group.

| Statement | Theorem |
|---|---|
| If a weighting `v` satisfies `vK <= g v`, the weighted number of cases after `t` generations is at most `g^t` times the start | `extinction` (`Spectral.lean:104`) |
| If a profile `w` satisfies `Kw >= l w` with `l > 1`, cases grow at least like `l^t`, without bound in every group of the profile | `outbreak` (`Spectral.lean:118`), `outbreak_diverges` (`Spectral.lean:132`) |
| Either a weighting strictly falls or some nonzero profile at least reproduces itself, and never both | `dichotomy` (`Spectral.lean:186`), `not_both` (`Spectral.lean:176`) |
| A strictly falling weighting exists iff every infection vanishes | `subcritical_iff_extinct` (`Spectral.lean:264`) |

The third row makes the method complete: for every nonnegative matrix of fractions one of the two witnesses exists, and it consists of fractions as well. The proof removes one group at a time and hands its infections to the others.

## 2. Immunization

A coverage `p[i]` is the immune share of group `i`. It multiplies row `i` of `K` by `1 - p[i]`. The cost in doses is the size of each group times its coverage, added up. "Control" means that infection dies out in what is left.

| Statement | Theorem |
|---|---|
| With an exact positive left eigenvector for `R`, uniform coverage controls iff `p > 1 - 1/R` | `uniform_threshold` (`Spectral.lean:342`) |
| Without one, an upper and a lower witness still bracket the threshold | `uniform_threshold_bracket` (`Spectral.lean:356`) |
| If contacts split by activity, `K[i][j] = a[i] b[j]`, control is one linear inequality in the coverages | `mixing_controls_iff` (`Immunize.lean:128`) |
| In that case, for `R > 1`, uniform coverage is cheapest iff every dose removes the same amount of transmission; otherwise some targeted plan is strictly cheaper | `uniform_optimal_iff` (`Immunize.lean:269`), `targeted_beats_uniform` (`Immunize.lean:191`) |
| Pairs of nonnegative vectors `a`, `b` with `a[i] b[j] <= K[i][j]` give a lower bound on the doses of every plan that controls, in any network | `dose_floor` (`Immunize.lean:91`) |
| For a hub with leaves and a cheap enough hub, the bound `c0 (1 - 1/S)` is exact: no plan reaches it, plans on the hub alone come as close as desired | `star_minimum_dose` (`Immunize.lean:382`), `hubOnly_controls_iff` (`Immunize.lean:360`) |

In the last row `c0` is the size of the hub and `S` is the number of cases one hub case causes among hubs two generations later.

| Example | Targeted | No plan below | Uniform needs more than |
|---|---|---|---|
| Two groups, sizes 1 and 9, activity 10 to 1, `R = 109/19` | `91/100` | `9/10` | `900/109` |
| Three groups, sizes 1, 4, 15 | `188/75` | `37/15` | `10840/777` |
| Two towns with little travel, sizes 2 and 5 | `21/5` | `23/6` | `14/3` |
| Hub and nine leaves, all of size 1 | close to `8/9` | `8/9` | `20/3` |

## 3. Infection without lasting immunity

For one group, `x` is the infected share, `b` the transmission rate and `g` the recovery rate. The next value is `(1-g)x + b(1-x)x`, and `R = b/g`.

| Statement | Theorem |
|---|---|
| Shares stay between 0 and 1 | `sis_box` (`SIS.lean:23`) |
| The infection vanishes from every start iff `R <= 1` | `sis_threshold` (`SIS.lean:147`) |
| For `R > 1` every positive start settles at `1 - 1/R`, at a stated geometric rate | `sis_endemic` (`SIS.lean:135`), `sis_endemic_rate` (`SIS.lean:89`) |
| For several groups with an exact left eigenvector, the infection vanishes from every start iff `R <= 1` | `hsis_threshold` (`SIS.lean:396`) |

Example: `b = 1/2` and `g = 1/5` give `3/5`. The result for several groups includes the critical value `R = 1`. It assumes that every group also transmits within itself, and that recovery plus incoming transmission is at most 1 in each group.

## 4. Infection with lasting immunity

`S`, `I` and `C` are the susceptible, infected and recovered shares. One step moves `bSI` from `S` to `I` and `gI` from `I` to `C`. The herd immunity level is `h = g/b = 1/R`.

| Statement | Theorem |
|---|---|
| `S + I + C` never changes, for any schedule of transmission rates | `policy_total` (`SIR.lean:36`) |
| `S` falls strictly while anyone is infected | `s_step_lt` (`SIR.lean:86`) |
| The largest `I` occurs at the first step where `S <= h` | `Crossing.peak` (`SIR.lean:331`) |
| `I + (S-h)^2/(2S)` never falls; `I + (S-h)^2/(2h)` rises only by a small stated amount per step | `lower_step` (`SIR.lean:178`), `upper_step` (`SIR.lean:210`) |
| If `S > h` at the start, `S` ends below `h - h I/(h+I)`, with `I` the peak | `overshoot` (`SIR.lean:436`) |
| If transmission is changed for a finite time and infection remains, `S` still ends strictly below `h` | `temporary_policy_wall` (`SIR.lean:528`) |

The overshoot is forced because the peak is positive: when `S` reaches `h`, people are still infected and keep infecting others.

| `b`, `g`, first cases | `h` | Peak step | Peak | Final `S` |
|---|---|---|---|---|
| `1/2`, `1/4`, `1/100` | `1/2` | 19 | `33673/200000` to `84183/500000` | `46197/250000` to `184789/1000000` |
| `3/5`, `1/5`, `1/100` | `1/3` | 15 | `328523/1000000` to `82131/250000` | `46041/1000000` to `23021/500000` |
| `4/5`, `2/5`, `1/50` | `1/2` | 10 | `36127/200000` to `45159/250000` | `34207/200000` to `42759/250000` |

In the first row `S` ends at least `315211/1000000` below the herd immunity level.

**When to intervene once.** Suppose 3/4 of current cases can be isolated at one step. The sum `I + (S-h)^2/(2S)` then drops by the number of cases removed, so it drops most at the peak (`isolation_best_at_peak`, `SIR.lean:584`). That does not settle which step leaves the most people uninfected.

Each row below is proved against every other step, however late. The guaranteed share is a lower bound on `S` at all later times; every other step ends below it.

| `b`, `g`, first cases | Peak step | Best step | Guaranteed share |
|---|---|---|---|
| `4/5`, `2/5`, `1/50` | 10 | 10 | `1553/5000` |
| `1/2`, `1/4`, `1/100` | 19 | 18 | `3189/10000` |
| `2/5`, `1/5`, `1/100` | 23 | 23 | `801/2500` |

The second row shows that the peak is not always the best moment.

## 5. Mutation and selection

The best sequence has fitness `A`, all others have fitness `a < A`. A site is copied correctly with probability `q`, so a sequence of `L` sites is copied perfectly with probability `Q = q^L`.

| Statement | Theorem |
|---|---|
| Without back mutation, the share of the best sequence settles at `(QA - a)/(A - a)` if `QA > a` | `eigen_persists` (`Quasispecies.lean:152`) |
| It vanishes from every start iff `QA <= a` | `eigen_threshold` (`Quasispecies.lean:161`) |
| With back mutation the share stays above every level below `(QA - a)/(A - a)` in the long run if `QA > a` | `master_persists` (`Quasispecies.lean:327`) |
| For `QA <= a` it ends below every level above `X`, for `X` with `(A-a)X^2 >= a B` and `(A-a)X <= a`, where `B` bounds back mutation | `master_collapses` (`Quasispecies.lean:346`) |
| Grouping all `2^L` sequences by their distance from the best one gives an exact model with `L + 1` classes | `lumping` (`Shell.lean:218`), `group_wstep` (`Shell.lean:381`) |
| Without selection, the only equilibrium gives all sequences the same share | `flat_equilibrium_uniform` (`Shell.lean:160`) |
| `q^L > a/A` holds iff `L` is at most a fixed ceiling, which exists for every `q < 1` | `length_ceiling` (`Quasispecies.lean:189`), `exists_length_ceiling` (`Quasispecies.lean:215`) |
| A sequence longer than the ceiling needs a strictly better `q` | `longer_needs_fidelity` (`Quasispecies.lean:231`) |

**A sharp drop.** Take 40 sites, `A = 10` and `a = 1`. At fidelity `19/20` the best sequence keeps about 3.2 percent of the population. At `47/50` its share ends below any level above `721439/1000000000000`. The ratio of the two bounds is above `40000` (`collapse_forty_claim`, `Suite/Selection.lean:68`).

**Length ceilings without logarithms.** For `A/a = 10` the longest sequence that can be kept has 44 sites at `q = 19/20`, 229 at `99/100` and 2301 at `999/1000`. Each number is certified by two powers: the condition holds at the ceiling and fails one site later.

## 6. Catalytic networks

A reaction has reactants, products and catalysts. A set of reactions sustains itself if every reactant can be built from food by the set, and every reaction has a catalyst that is food or can be built the same way. The usual name is RAF set.

| Statement | Theorem |
|---|---|
| Removing unsupported reactions again and again stops after at most as many rounds as there are reactions | `pruneN_stable` (`RAF.lean:161`) |
| What remains is empty or the unique largest set that sustains itself | `maxRaf_isRaf` (`RAF.lean:197`), `maxRaf_unique` (`RAF.lean:204`) |
| It is empty iff every nonempty subset has a reaction with a missing reactant or no available catalyst | `maxRaf_empty_iff` (`RAF.lean:213`) |
| A list of closed molecule sets that removes all reactions stage by stage proves that nothing remains | `no_raf_of_peel` (`RAF.lean:286`) |

Example: in a network of five reactions, three form a ring and remain. If the catalyst of the third is replaced by a molecule that nothing produces, the whole ring fails, and three stages prove it.

## 7. Cooperators and parasites

Cooperators help everyone replicate. The help is proportional to their share `P`. It speeds up cooperators by `a` and parasites by `b > a`; parasites give nothing back.

| Statement | Theorem |
|---|---|
| In one pool the number of parasites per cooperator grows at least linearly, without bound | `mix_ratio_linear` (`Hypercycle.lean:80`), `mix_ratio_diverges` (`Hypercycle.lean:119`) |
| The share of cooperators vanishes | `cooperators_vanish` (`Hypercycle.lean:133`) |
| In a cycle of helpers of any length, a better served parasite gains on its host in every round | `cycle_parasite_gains` (`Hypercycle.lean:33`) |
| For any compartments, mean growth times the change in `P` equals the covariance of growth and share minus the loss inside (Price equation) | `price` (`Hypercycle.lean:187`) |
| So `P` rises iff that covariance exceeds the loss inside | `rescue_iff` (`Hypercycle.lean:210`), `rescue_iff_abs` (`Hypercycle.lean:235`) |
| Under this growth law, `P` rises iff the variance between compartments exceeds `(b-a)P^2(1-P)/(a(1-P)+bP)` | `variance_threshold` (`Hypercycle.lean:343`) |
| With `N` random founders per compartment, `P` rises iff `(N-1)(b-a)P < a` | `founder_rescue_iff` (`Hypercycle.lean:497`) |
| A level `m` with `(N-1)(b-a)m <= a` is a floor for all later cycles | `founder_persists` (`Hypercycle.lean:564`) |

| Compartments (equal size), `P = 1/2` | `a`, `b` | Variance | Limit | `P` after one cycle |
|---|---|---|---|---|
| shares `9/10` and `1/10` | 1, 2 | `4/25` | `1/12` | `91/159`, rises |
| shares `3/5` and `2/5` | 1, 2 | `1/100` | `1/12` | `38/87`, falls |
| shares `3/4` and `1/4` | 1, `5/3` | `1/16` | `1/16` | `1/2`, unchanged |

In the first row cooperators lose ground inside both compartments and still gain overall, because the compartment with more of them grows faster. This is Simpson's paradox. With random founders and `a = 1`, `b = 2`, three founders lift `1/10` to `7/58`, while twenty founders lower `1/2` to `61/139`.

## 8. Certificates

A certificate states one claim about one example. Two checkers read it: one in Python, one in Lean. For each kind, the theorem `sound` in `Checker.lean` proves that an empty list of faults implies the claim.

| Kind | Claim | Valid | Altered | `sound` |
|---|---|---|---|---|
| `extinction` | weighted cases shrink by a given factor per generation | 3 | 4 | line 62 |
| `outbreak` | a profile grows by a given factor, and the network is not under control | 3 | 5 | line 92 |
| `uniform` | a uniform coverage threshold is sharp | 3 | 5 | line 121 |
| `targeted` | a plan controls, no plan costs less than the floor, uniform coverage costs more | 3 | 14 | line 178 |
| `star` | the exact dose floor for a hub with leaves | 2 | 9 | line 225 |
| `sis` | extinction or the endemic level, one group | 3 | 4 | line 282 |
| `network` | extinction or not, several groups | 3 | 6 | line 324 |
| `sir` | step and size of the peak, final share of susceptibles | 3 | 7 | line 386 |
| `timing` | one isolation step beats all others | 3 | 7 | line 452 |
| `master` | the best sequence is kept at a given level or lost | 3 | 4 | line 511 |
| `length` | the longest sequence that can be kept | 3 | 4 | line 544 |
| `collapse` | a small loss of fidelity costs a given factor | 2 | 7 | line 708 |
| `raf` | the largest set that sustains itself | 3 | 5 | line 784 |
| `obstruction` | no set sustains itself | 2 | 3 | line 812 |
| `parasite` | takeover in one pool, with a bound after a number of rounds | 3 | 3 | line 844 |
| `cells` | both rescue conditions for given compartments | 4 | 10 | line 892 |
| `price` | the covariance balance for given compartments | 2 | 6 | line 932 |
| `founder` | rise or fall with random founders, and a lasting floor | 3 | 6 | line 976 |

Lean recomputes the verdict of all 160 certificates, faults included, and the results equal those of the Python checker. The Python checker also refuses 36 malformed inputs, for 13 different reasons. The checkers can report 63 different faults in 107 combinations of kind and fault. All 107 occur in the altered certificates, 70 of them alone.

## 9. Verification record

| Check | Result |
|---|---|
| Theorems | 535: 324 of theory and 211 on certificates (51 verdicts and 51 claims for valid ones, 109 verdicts for altered ones) |
| Build | from an empty build directory, no warnings, core library only |
| Kernel replay | every declaration of the logic rechecked from an empty environment, no errors |
| Axioms | `propext`, `Classical.choice` and `Quot.sound` at most, for each of the 535 theorems and all 3,087 constants of the project. The compiler also adds 22 copies of definitions to run code; they are outside the logic, and no theorem mentions them |
| Python modes | `-I -B`, `-I -O -B` and `-I -B -W error`: exit 0, empty error stream, identical output |
| Exact tests on small cases | 20,581: 3,988 on immunization, 1,242 on epidemics, 1,591 on mutation, 12,400 on catalytic networks, 1,360 on cooperation |

The tests compare the theorems with direct computation, for example the distance model with all sequences of up to 5 sites, and the pruning result with all subsets of 400 small catalytic networks.

## 10. What is known, what is new

**N0 (known).** Spread thresholds from matrix bounds (Perron, Frobenius, Collatz, Wielandt), epidemic models (Kermack and McKendrick, 1927), the herd immunity level, targeted immunization and overshoot, the error threshold (Eigen, 1971), hypercycles and their parasites (Eigen and Schuster), RAF sets (Hordijk and Steel, 2004), and the covariance equation (Price, 1970).

**N1 (known parts, newly combined).** One machine-checked development of these thresholds in discrete time and exact fractions, using only the core library, with one certificate format and two checkers. The tag rests on what the authors know, since no full literature search was made. No new principle is claimed.

## 11. Limits

| Topic | Not covered |
|---|---|
| Time and chance | Continuous time and random fluctuations in small populations. Founding is random, but only its average over many compartments is described |
| Rates | Epidemic rates are constant (except in the statements on interventions) and at most 1 per step |
| Exact thresholds in networks | `uniform_threshold` and `hsis_threshold` need an exact eigenvector in fractions; without it only one-sided conditions are proved, which may leave a gap |
| Dose floors | Proved exact only for a hub with leaves and a cheap enough hub. The other examples leave a gap: `9/10` to `91/100`, `37/15` to `188/75`, and `23/6` to `21/5` |
| Best timing | Proved for the three examples, for one isolation of a fixed share. There is no general rule here |
| After the error threshold | The share of the best sequence is bounded by a small number. An equal share for all sequences is proved only without selection |
| Trust | The Python checker is compared with the Lean checker on 160 certificates; it is not verified itself. The Lean result relies on the Lean kernel |
| Data | No parameter was estimated from data, so the numbers are examples and not advice |
