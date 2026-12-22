# LPI-285: Bees Algorithm x ACO x Verge (`Verge-BeeACO`)

## Verdict: PARTIAL

- **Theorems hold.** Soundness (Theorem 1) and an exact basin-escape separation (Theorem 2) are proved below. The self-test makes 5,729 exact checks, and all pass.
- **Strict dominance is falsified.** On held-out seeds the braid significantly beats *both* parents only on Suite C. On A it beats MMAS but not Bees. On B it beats only random search.
- **It never significantly loses.** No comparison in either Holm family has the braid significantly worse, so no destructive interference was detected. On Suite B the pheromone layer trends harmful (section 5).
- **Plain hill-climbing is the uncomfortable baseline.** `verge_greedy_local`, a restarting descent over oracle-blamed swaps, is not significantly beaten on any suite. It solves 19/20 on Suite C, against 17/20 for the braid.
- **Two of seven component contrasts survive Holm:** exact oracle coupling and neighbourhood shrinking, both inside the braid and both on Suite C only.

## 1. Bare operators

State: candidate `x` in a product of finite sets; exact defect `d(x)` in the nonnegative integers, zero iff certified.

| Operator | Bare form | Memory lives on | What it cannot do |
|---|---|---|---|
| HCF / MMAS | `tau_i <- (1-rho) tau_i + rho e_{x_i}`, clamped below | (component, value) | Leave a saturated basin except by a clamp-probability jump |
| ACS local evaporation | `tau_e <- (1-xi) tau_e + xi tau_0` per step | edge | Not implemented here; LPI-284B found it decorative on all suites |
| Physarum | `D <- D + mu(abs(Q) - D)`, `Q = g / sum g`, `g = D / L^4` | edge | On a chain of parallel bundles the Kirchhoff solve collapses to this closed form (checked exactly), so it is one more simplex update |
| Waggle allocation | `e` sites x `nep`, `m-e` sites x `nsp`, `ns-m` uniform scouts | site | Reuse a good part of a bad site |
| Neighbourhood shrink | `ngh <- max(1, alpha ngh)` | site | Move far once shrunk |
| Abandonment | stagnation >= `stlim`: discard site, redeploy | site | Keep the parts that were already right |
| Anti-pheromone + archive | shrink `tau_{i,c_i}` on the dead centre's blamed components; tabu the centre | component + site | |
| Exact oracle | `x -> (d, blame, closed)` | none | |

- `blame_i`: the exact computation implicates component `i` in the current defect.
- `closed_i`: component `i` belongs to a separable subsystem that is *exactly* solved.
- **Complementarity in one line:** abandonment is a *site-wide* reset and pheromone is *per-component* retention. Together they give a **partial restart**: resample only what is not closed.

**Shrink rule.** The brief shrinks when a basin "improves or refines". The code shrinks on every foraging cycle, which covers both. As I recall, the published algorithm shrinks only on *non*-improvement; I did not check this against the paper.

## 2. Theorem 1 (soundness, zero-relaxation invariance)

**Statement.** Let `Gate(I, c)` be the exact checker for instance `I` and certificate `c`. For every solver policy, parameter setting, random tape, pheromone state and guidance oracle (even a false one), any certificate the engine returns satisfies `Gate(I, c) = 1`. The set of acceptable certificates `{c : Gate(I, c) = 1}` does not depend on the solver.

**Proof.** `Run.__call__` is the only code that assigns `cert`, and it does so only on the branch where `gate(problem, payload)` returned true. `gate` is a deterministic function of the immutable instance and the payload; pheromone, site and RNG state are not arguments. It recomputes everything from raw instance data in `int`/`Fraction`, rejects floats, and derives the DI-1 rule footprint from the steps themselves rather than from a declaration. So the output satisfies `Gate`, and the acceptable set is a function of `I` alone. QED

**This is soundness, not completeness.** A run may end with no certificate, and that says nothing about infeasibility.

| Suite | What the gate recomputes |
|---|---|
| A | `p_b = sum d_k l_k^2` by coefficient expansion, `d_k > 0`, at most 2 squares |
| B | `A v = 0` exactly, weight <= 3, independence by RREF, count = target |
| C | Partition of `{1..N}`, then every triangle of `K_{N+1}`, not only Schur triples |
| Trap family | LDL^T on an explicit integer matrix per block |

**Checks: 4,001 soundness + 22 tamper.** They include:
- guidance-zero iff gate-accepts, exhaustively on small instances;
- all 14 solvers re-verified;
- poisoned pheromone (0, 1e300, 1e-300) and a lying oracle, whose false claims the gate refused;
- 1e-12 perturbations, float weights, negative weights, rank-3 substitutes and rule inflation.

Separately, the PSD decision agrees with the shipped `verge.lakatos.exact_psd_or_refute_all` on 400/400 random matrices.

## 3. Theorem 2 (exact basin-escape separation)

**Family G(K, s), s >= 4.** `K` blocks of `s` bits with a hidden target. Let `w` be the number of correct bits in a block, and let `theta` be the largest `t` with `P(Bin(s,1/2) >= t) >= 1/s`; then `theta > s/2`. The block defect is

`d(s) = 0`, `d(w) = s+1-w` for `theta <= w < s` (narrow basin), `d(w) = 2+w` for `w < theta` (wide trap, bottom at `w = 0`).

The total defect is the sum. Each block is realised as an integer symmetric matrix whose exact LDL^T negative index is `d(w)`. This is a planted encoding, not a natural problem.

### (a) ACO without abandonment is exponential: K = 1, n = s

*Model:* one ant, best-so-far HCF update, clamp `1/n`, any fixed `rho` in `[1/n, 1]`.

**Claim:** `E[T] >= (1 - 2^-n) (n/2)^n`.

**Proof.** The first sample is the trap bottom with probability `2^-n`. Only the target has smaller defect, so the best-so-far then stays fixed until the target is sampled. After `t` updates each wrong-to-right bit has probability `max(1/n, (1-rho)^t / 2)`. The chance of hitting the target before saturation is at most `eps = 2^-n x/(1-x)` with `x = (1-rho)^n <= 1/e`, so `eps <= 2^-n`. After saturation the wait is geometric with mean exactly `n^n`. Multiply. QED

For `rho = 1` the full chain is solved exactly: 6,654,769,157 expected evaluations at n = 10, against 148 for restarting Bees.

### (b) Bees with whole-site restarts is exponential: fixed s, K blocks

*Model:* any number of sites, any recruitment rule, uniform scouts, radius-1 non-worsening foragers.

**Claim:** `E[T] >= (B^-K - 1)/2` with `B = P(Bin(s,1/2) >= theta-1) < 1`.

**Proof.** One flip changes one block. From `w < theta-1` an upward flip raises the defect, so it is never accepted. A site can therefore succeed only if *every* block of its scout starts at `w >= theta-1`, which has probability `B^K`. At most `t` scouts exist after `t` evaluations, so `P(T <= t) <= t B^K`. Summing the tail gives the bound. QED

### (c) The braid is polynomial in both regimes

*Model:* the same radius-1 site with `stlim = 2s` evaluations, but on abandonment only non-closed blocks are resampled.

**Claim:** `E[T] = K(E_1 - 1) + 1 <= K (6/5) s (2s^2 + 2s + 1)`.

**Proof.** Each evaluation is charged to one block. An epoch visits each weight at most once, with at most `2s` evaluations at each, plus one scout. A scout lands in the narrow basin with probability at least `1/s`. From there, false abandonment has probability at most `sum_k (1-k/s)^(2s) <= sum_k e^(-2k) <= sum_k 7^-k = 1/6`. Apply the renewal identity per block; blocks share only the first scout. QED

| s = 8 | K=1 | K=4 | K=8 | K=16 | K=32 |
|---|---|---|---|---|---|
| Bees lower bound | 0 | 28 | 1,647 | 5,433,532 | 59,046,551,776,135 |
| BeeACO exact mean | 126 | 503 | 1,005 | 2,010 | 4,020 |

At K <= 4 the Bees bound is too weak to show a gap.

**Checks: 1,089 exact.** They cover the full bitstring lumping, the harmonic equations at every (bitstring, stagnation) state for s = 4 and 5, and every inequality above.

### What Theorem 2 does not say

1. **The brief's Bees claim is false as literally stated.** "Winning support decomposes into separable sub-blocks" is not enough: on additive blocks *without* traps, elitist Bees costs `n H_n`. The exponential cost needs a trap in each block.
2. **At K = 1 the braid *is* restarting Bees.** The ACO part contributes nothing in regime I.
3. **The proof uses only abandonment and closed-component retention.** Shrinking, anti-pheromone and graded pheromone are not needed. A Bees variant with per-block abandonment would match the bound, so the active ingredient is the partial restart, not anything specific to ants.
4. **The models are idealised.** The shipped engine uses larger radii, several sites and pheromone-guided sampling, and its running time is not covered. MMAS with trail restarts also falls outside (a).

## 4. Benchmark

**Protocol.** 20 held-out paired seeds; 4,000 oracle calls per run for every solver, repeats charged. The score is evaluations used if solved, otherwise budget plus a normalised best defect. Tests are exact paired sign flips over all 2^20 vectors, Holm-corrected (`m/(B+1)` with `B+1 = 2^20`).

**Tuning.** Pilot seeds 1000-1009 set hardness and tuned the baselines' `stlim`, `rho` and `mu`. The braid inherited those values. Suite A was made easier after a first pilot in which almost nothing was solved.

| Suite | Problem | Planted? |
|---|---|---|
| A | Rational Gram rounding: 2 sextic blocks, 6 parameters on a 17-point grid; certificate = PSD of rank <= 2 | yes |
| B | One column per slot (16 slots, 5 choices), maximise exact nullity; dense weight-4 decoys against sparse weight-3 syzygies | yes |
| C | 4-colour {1..32} with sum-free classes, i.e. the translation quotient of triangle-free 4-edge-colourings of K_33 | no |
| D | Suite C evaluated at a keyed SHA-256 image of `x`: same defect law, no structure | null |

| Solver | A solved / median | B solved / median | C solved / median | D median best defect | s per run A/B/C/D |
|---|---|---|---|---|---|
| `random_uniform` | 0/20 · 4952.5 | 0/20 · 6000 | 0/20 · 5473 | 7 | 0.10 / 2.67 / 0.18 / 0.21 |
| `verge_greedy_local` | 6/20 · 4101 | 6/20 · 4750 | 19/20 · 770.5 | 7 | 0.04 / 1.77 / 0.02 / 0.13 |
| `aco_mmas_hcf` | 3/20 · 4298.5 | 1/20 · 5000 | 1/20 · 4321.5 | 7 | 0.08 / 0.84 / 0.26 / 0.29 |
| `aco_physarum` | 0/20 · 4267 | 0/20 · 5000 | 2/20 · 4222 | 7 | 0.15 / 1.83 / 0.31 / 0.42 |
| `bees_canonical` | 6/20 · 4125.5 | 8/20 · 4500 | 9/20 · 4210 | 7 | 0.06 / 1.77 / 0.10 / 0.13 |
| `bees_no_abandon` | 3/20 · 4245.5 | 3/20 · 4500 | 8/20 · 4210 | 7 | 0.05 / 1.69 / 0.11 / 0.09 |
| `bees_no_shrink` | 3/20 · 4200 | 4/20 · 4500 | 1/20 · 4222 | 7 | 0.10 / 2.36 / 0.16 / 0.20 |
| `verge_bee_aco_full` | 11/20 · 2747.5 | 3/20 · 4500 | 17/20 · 1044 | 7 | 0.09 / 0.83 / 0.06 / 0.30 |
| `verge_bee_aco_no_antipher` | 7/20 · 4085 | 3/20 · 5000 | 13/20 · 1034.5 | 7 | 0.11 / 0.87 / 0.08 / 0.30 |
| `braid_no_pheromone` *(suppl.)* | 7/20 · 4123 | 7/20 · 4500 | 19/20 · 847 | 6.5 | 0.12 / 1.67 / 0.05 / 0.28 |
| `braid_no_oracle_coupling` *(suppl.)* | 6/20 · 4161 | 1/20 · 5000 | 4/20 · 4222 | 7 | 0.06 / 1.57 / 0.15 / 0.15 |
| `braid_no_abandon` *(suppl.)* | 8/20 · 4132 | 2/20 · 4750 | 10/20 · 3080 | 7 | 0.10 / 0.88 / 0.10 / 0.27 |
| `braid_no_shrink` *(suppl.)* | 11/20 · 3646 | 2/20 · 4500 | 5/20 · 4222 | 6.5 | 0.12 / 1.11 / 0.15 / 0.27 |
| `aco_mmas_restart` *(suppl.)* | 3/20 · 4198.5 | 5/20 · 4500 | 0/20 · 5333 | 7 | 0.11 / 1.96 / 0.28 / 0.31 |

The last five rows are supplementary solvers beyond the nine requested. They are needed to attribute effects inside the braid. `braid_no_pheromone` removes **both** `tau` and closed-component retention, because the engine only retains components when pheromone is on. Its rows test the two together and cannot separate them.

### Holm family 1 (m = 40)

Each cell shows wins-losses, Holm p and the call for the first-named solver.

| First vs second | A | B | C | D |
|---|---|---|---|---|
| `verge_bee_aco_full` vs `random_uniform` | 20-0, 7.6e-05 **better** | 20-0, 7.6e-05 **better** | 20-0, 7.6e-05 **better** | 6-8, 1 ns |
| `verge_bee_aco_full` vs `verge_greedy_local` | 15-4, 0.084 ns | 10-7, 1 ns | 9-11, 1 ns | 9-6, 1 ns |
| `verge_bee_aco_full` vs `aco_mmas_hcf` | 20-0, 7.6e-05 **better** | 13-2, 1 ns | 19-0, 0.00014 **better** | 3-9, 1 ns |
| `verge_bee_aco_full` vs `aco_physarum` | 17-3, 0.0081 **better** | 12-1, 0.057 ns | 18-0, 0.00027 **better** | 5-9, 1 ns |
| `verge_bee_aco_full` vs `bees_canonical` | 15-5, 1 ns | 3-10, 1 ns | 17-2, 0.0098 **better** | 10-5, 1 ns |
| `verge_bee_aco_full` vs `bees_no_abandon` | 18-1, 0.092 ns | 8-5, 1 ns | 17-0, 0.0005 **better** | 9-6, 1 ns |
| `verge_bee_aco_full` vs `bees_no_shrink` | 17-1, 0.0024 **better** | 7-6, 1 ns | 18-0, 0.00027 **better** | 4-9, 1 ns |
| `verge_bee_aco_full` vs `verge_bee_aco_no_antipher` | 12-6, 1 ns | 10-6, 1 ns | 12-7, 1 ns | 4-7, 1 ns |
| `bees_canonical` vs `bees_no_abandon` | 15-4, 1 ns | 12-3, 1 ns | 7-8, 1 ns | 7-7, 1 ns |
| `bees_canonical` vs `bees_no_shrink` | 16-4, 0.25 ns | 11-2, 0.8 ns | 12-1, 0.15 ns | 3-11, 0.33 ns |

### Holm family 2 (m = 20, supplementary)

| First vs second | A | B | C | D |
|---|---|---|---|---|
| `verge_bee_aco_full` vs `braid_no_pheromone` | 16-3, 1 ns | 3-8, 1 ns | 9-11, 1 ns | 6-8, 1 ns |
| `verge_bee_aco_full` vs `braid_no_oracle_coupling` | 16-3, 0.31 ns | 12-4, 1 ns | 16-1, 0.00058 **better** | 7-8, 1 ns |
| `verge_bee_aco_full` vs `braid_no_abandon` | 13-3, 1 ns | 11-4, 1 ns | 12-7, 1 ns | 9-6, 1 ns |
| `verge_bee_aco_full` vs `braid_no_shrink` | 12-6, 1 ns | 10-3, 0.97 ns | 16-3, 0.019 **better** | 4-10, 0.97 ns |
| `verge_bee_aco_full` vs `aco_mmas_restart` | 18-2, 0.047 **better** | 6-8, 1 ns | 20-0, 3.8e-05 **better** | 4-9, 1 ns |

### Component verdicts

| Component | Verdict | Better on | Worse on | Holm p (A / B / C / D) |
|---|---|---|---|---|
| anti_pheromone + archive (in braid) | `DECORATIVE_KILL` | none | none | 1 / 1 / 1 / 1 |
| component_pheromone (in braid) | `DECORATIVE_KILL` | none | none | 1 / 1 / 1 / 1 |
| exact_oracle_coupling (in braid) | `SURVIVES_HOLM` | C | none | 0.31 / 1 / 0.00058 / 1 |
| neighbourhood_shrink (in braid) | `SURVIVES_HOLM` | C | none | 1 / 0.97 / 0.019 / 0.97 |
| neighbourhood_shrink (in pure Bees) | `DECORATIVE_KILL` | none | none | 0.25 / 0.8 / 0.15 / 0.33 |
| site_abandonment (in braid) | `DECORATIVE_KILL` | none | none | 1 / 1 / 1 / 1 |
| site_abandonment (in pure Bees) | `DECORATIVE_KILL` | none | none | 1 / 1 / 1 / 1 |

`DECORATIVE_KILL` means no significant benefit was detected with 20 seeds. It does not prove the effect is zero.

### Null control and destructive interference

- **Suite D:** none of the 15 comparisons is significant, so there is no sign of spurious signal.
- **Destructive interference:** none significant on any suite.

### Bridge to Theorem 2 (descriptive, no tests; budget 6,000)

| Solver | G(1,24) solved / median | G(16,8) solved / median |
|---|---|---|
| `random_uniform` | 0/20 · 7846 | 0/20 · 10337 |
| `verge_greedy_local` | 20/20 · 640 | 0/20 · 7428 |
| `aco_mmas_hcf` | 13/20 · 319.5 | 0/20 · 7156 |
| `aco_physarum` | 0/20 · 6923 | 0/20 · 10265 |
| `bees_canonical` | 20/20 · 271.5 | 0/20 · 7228 |
| `bees_no_abandon` | 14/20 · 276.5 | 0/20 · 7170 |
| `bees_no_shrink` | 20/20 · 816.5 | 0/20 · 8981.5 |
| `verge_bee_aco_full` | 20/20 · 208 | 13/20 · 4321 |
| `verge_bee_aco_no_antipher` | 19/20 · 237.5 | 2/20 · 7012 |
| `braid_no_pheromone` | 20/20 · 206 | 0/20 · 7012 |
| `braid_no_oracle_coupling` | 15/20 · 275.5 | 0/20 · 7228.5 |
| `braid_no_abandon` | 15/20 · 270 | 0/20 · 7006 |
| `braid_no_shrink` | 18/20 · 1015.5 | 20/20 · 2967 |
| `aco_mmas_restart` | 20/20 · 312.5 | 0/20 · 7018 |

- **G(16,8) matches the theory:** both parents solve 0/20 and the braid 13/20. Removing pheromone, oracle coupling or abandonment gives 0/20, and removing anti-pheromone gives 2/20.
- **Shrinking hurts there:** without it the braid solves 20/20.
- **G(1,24) shows lock-in:** MMAS and no-abandon Bees are fast when lucky and stuck otherwise (13/20 and 14/20).

## 5. Limits

- **Suite B trend against pheromone (exploratory).** On 40 fresh seeds (2000-2039) the braid solved 13/40 and 9/40 at `stlim` 10 and 20. Without pheromone it solved 25/40 and 19/40, and plain Bees 15/40 and 19/40. The raw p-values for braid vs no-pheromone are 0.032 and 0.071, uncorrected and post hoc. Treat the pheromone layer (`tau` plus retention) as suspect on decoy-rich syzygy search; this data cannot say which half is responsible.
- **Pilot optimism.** The braid solved 7/10 Suite B pilot instances at `stlim = 10` but 3/20 held out at the inherited 20. The fresh seeds show no clear `stlim` effect, so the pilot was mostly luck.
- **Power.** Scores are bimodal (solved or not), which weakens a mean-difference test. Several A contrasts (e.g. 15-4 vs greedy, Holm 0.084) are suggestive only.
- **`aco_mmas_restart` is badly configured on C.** Its 30-iteration restart window is too short for `rho = 0.03`, so it behaves like random search. Do not read that row as evidence against restarts.
- **Oracle information differs by design.** Only the greedy baseline and the braid see `blame`; the parents see the scalar defect. Part of the braid's edge is information, which is what the oracle-coupling ablation shows.
- **Scale.** Instances are small, and Suites A and B are planted.

## 6. Hooks for the Neon convergence synthesis

| Hook | Status | Use |
|---|---|---|
| `gate(problem, payload)` | proved | Single exit for certificates; keep search state out of its signature |
| `closed` vector + partial restart | proved on G(K,s); never isolated from `tau` empirically | First candidate, but ablate it on its own before merging |
| `blame`-directed foraging | survives Holm (C) | Merge; plain greedy already uses it and is not significantly beaten |
| Radius shrink | survives (C), hurts on G(16,8) | Keep switchable per problem |
| Graded pheromone `tau` (tested jointly with retention) | killed on A-C; trends harmful on B; needed in the G(16,8) bridge | Off by default outside separable-trap problems |
| Centre-level anti-pheromone | killed on A-C; helps in the bridge | Prefer orbit-level deposits |

**Agreement with LPI-284B** (its receipt, read after my held-out run):
- *Consistent:* graded HCF pheromone is unreliable in both. It survives on one of their suites and is borderline destructive on another.
- *Different:* their anti-pheromone survives on several suites. Theirs is deposited on a whole symmetry **orbit** of failures; mine is deposited on one dead centre. That suggests, but does not establish, that quotienting is what makes repulsion pay.
- *Same warning:* a simple non-ACO method matches the braid in both studies: orbit enumeration there, blamed greedy here.

**Recommended next test:** greedy + `blame` + `closed` partial restart + orbit tabu, with no pheromone, against this braid. If it ties, drop the ant layer.

## 7. Reproduce

```bash
python3 -I -B verge_bees_aco_proto.py --self-test
python3 -I -B verge_bees_aco_proto.py --cross-check-verge [REDACTED_SECRET:unix_home_path]/Projects/verge
python3 -I -B bench_verge_bees_aco.py --pilot
python3 -I -B bench_verge_bees_aco.py             # about 1 minute on 16 cores
```

The benchmark's deterministic section reproduced bit-for-bit in a second full run under `-O`. Wall-clock times are stored separately and will vary.
