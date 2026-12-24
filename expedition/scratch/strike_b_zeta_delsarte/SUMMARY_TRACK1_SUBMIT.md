# Simple or double zeta zeros
The live record was 130144/133253 before submission and 130144/133253 at 2026-12-24T00:26:29+00:00.
The candidate gives 1821503/1864813 (97.6775151181%). Its gain over the prior record is 26516187/248491926689, about 0.0106708445 percentage points.
Under the challenge RH foundation, the asymptotic bound covers (T, 2T] and (0, T]. Double zeros count twice.

Submission `ahrazzle-simple-or-double-four-powers` passed the CLI dry run. Job `68f64105-603b-4111-80db-38000b9f50b9` returned **queued**.
[Account dashboard](https://www.riemannzeta.fun/dashboard) · [Job details after completion](https://www.riemannzeta.fun/dashboard?attempt=68f64105-603b-4111-80db-38000b9f50b9#attempt)
No public evidence URL was returned. [Challenge board](https://www.riemannzeta.fun/challenges/simple-or-double)

Lean 4.35.0 compiled the submitted file. `leanchecker --fresh` returned RC=0 for the full proof and the separate arithmetic certificate.
All four target declarations matched. `check-export.sh`, nanoda 0.4.32 and `leanchecker --from-export` returned RC=0.
nanoda_bin checked 219,777 declarations with no errors.
The submitted file has SHA-256 `fac5a046a9c6a4b3186e41b4272765908ff86e21ca3eff13b5ebd2b447ed5a1a`.
No proof placeholders. The linked export uses only `propext`, `Classical.choice` and `Quot.sound`.
Local evidence is in `live/single.log`, `live/fresh.log`, `live/export.log` and `live/check.log`.

The earlier two powers already used their best parameter. The fourth power improves the response at the same window and weight.
Projecting x⁴ onto the first three powers gives a cubic coefficient of 2. The final weight on x³ is t/16 − 2(t/32) = 0 for every t.
After removing the contributions of x, x² and x⁴, the cubic has squared length 1/4320 but zero remaining response.

[Foundation-0/math0 pull request](https://github.com/Foundation-0/math0/pull/319)

Receipt proof digest `6d3db1cb357b02204778e9514d254722c5a229ae40d3c2f2c74a611699e78742`.
