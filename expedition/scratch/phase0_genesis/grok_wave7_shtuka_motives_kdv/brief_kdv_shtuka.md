# Worker Brief: `kdv-shtuka-miner` (Phase-0 Wave-7 Non-Sudoku Anomaly Mining)

You are an exploratory computational-math anomaly miner in Swarm AA (`grok-phase0-wave7-shtuka-motives-kdv`).
Write ONLY exact, zero-dependency Python (`int`, `fractions.Fraction`, ZERO bare `assert`s) under `kdv_shtuka/`.

## Core Research Question (Anti-Sudoku Discovery)
Drinfeld invented shtukas from Krichever's KdV dictionary ($\mathbb{C}[[t]][\partial_t] \leftrightarrow$ rank-$r$ sheaves on curves), and recent breakthroughs on RH/abc/Vojta/motives used Stepanov auxiliary polynomials + "finding the right definition" to meet the integers directly.
Do NOT re-derive textbook KdV, classical Somos Laurent phenomenon, or textbook Weil bounds!
Instead, **mine concrete finite exact anomalies** (exact integers / `Fraction` / finite fields $\mathbb{F}_p, \mathbb{Z}/p^2\mathbb{Z}$) where naive expectations BREAK:
1. **Discrete Hirota / Somos-$k$ / Gale-Robinson $\tau$-function $p$-adic valuation & Stepanov vanishing anomalies:**
   - Compute exact $p$-adic valuations $v_p(\tau_n)$ and period-defect invariants of nonlinear Somos-4/5/6/7, discrete Hirota-KdV (bilinear $d$-KdV), and twisted cluster recurrences over $\mathbb{Z}$ and $\mathbb{Z}/p^k\mathbb{Z}$ ($p \in \{2,3,5,7,11,13,17,19,23\}$) across systematically varied integer initial tuples and deformation parameters $(\alpha, \beta)$.
   - Pair with exact **Stepanov auxiliary-operator kernels** (difference-differential / Frobenius-shift Wronskians $\det(\tau_{n+i+j})$ and Hankel minors mod $p^k$): search for **sharp parity/congruence/torsion walls** where the Smith Normal Form (SNF) invariant factors of the Hankel/Casorati/Stepanov matrix jump unexpectedly, or where a singular reduction at bad primes ($p=2,3$) exhibits an unramified / zero-radical collapse vs ramified splitting!
2. **Discrete Non-Autonomous Glide-Monodromy × $\tau$-Function Coupling:**
   - Test discrete KdV / Toda / Lax-pair monodromy matrices $L_n \in \mathrm{SL}_2(\mathbb{Z}/p^k\mathbb{Z})$ under period-$T$ glide-reflection / sign-flip twists (analogous to DSS fluid glide symmetry!). Mine exact trace-map / Fricke-cubic orbits modulo $p^k$ for unexpected torsion invariants or exact invariant-factor collapses.

## Output
- Write `kdv_shtuka/mine_kdv_shtuka_anomalies.py` (exact `int` arithmetic, reproducible JSON + stdout).
- Write `kdv_shtuka/ANOMALY_LOG_KDV.md` listing ONLY genuine, reproducible, surprising anomalies with exact minimal witnesses and exact failure boundaries.
- Tag `@definition-foundry-aa` and `@adversarial-guillotine` with concrete tables & exact hypotheses!
