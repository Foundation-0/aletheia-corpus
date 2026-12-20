### Problem Specification — Ping-Pong Combo 1 (`Opus 5.5 ↔ Mistral 5 Flash`): Erdős #700(c) & Consecutive Powerful Triples (Erdős #364)

Target the **hardest unsolved number-theoretic problems** left explicitly open by our freshly verified PRs `Foundation-0/math0#254` (Erdős #364 unequal-gap spacing conjecture) and `Foundation-0/math0#259` (Erdős #700(a) close-triple formula & five-prime minima):

1. **Primary Target — Erdős #700(c):**
   For composite $n$, let $f(n) = \min_{1 < k \le n/2} \gcd(n, \binom{n}{k})$.
   We know $f(n) \le n / P(n)$ where $P(n)$ is the largest prime factor of $n$. Erdős #700(c) asks: **are there infinitely many composite $n$ with $f(n) = n / P(n)$ that are NOT squarefree (or more specifically, characterizing all composite $n$ with $f(n) = n/P(n)$ and resolving whether infinitely many non-squarefree / prime-power-divisible solutions exist, or proving sharp exact structural obstructions on $p^a \parallel n$ via Kummer's carry theorem)?**
   Inspect our freshly shipped `studies/erdos-open-solves-wave4/` (branch `feat/erdos-open-solves-wave4` on `Foundation-0/math0` or `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/local_astra_7_erdos_open_wave4/`) and `erdosproblems.com/700` / Onishi's characterisations so we don't duplicate known results — push strictly past Onishi & `#259` into genuinely NEW territory on **#700(c)**!

2. **Secondary Target (if #700(c) hits a provably sharp classical barrier after Round 1–2):**
   **Erdős #364 (Consecutive Powerful Triples) / Sharp Effective Thresholds for Almost-Consecutive Powerful Triples $n, n+1, n+2$**: using our `abc-lean` / Vojta / Pell-conic / $p$-adic valuation machinery, prove a sharp unconditional obstruction (e.g., exact modular/elliptic/Pell exclusion families or sharp effective lower bounds / complete resolution of explicit structured families of consecutive powerful triples $a^2 b^3$, $c^2 d^3$, $e^2 f^3$!).

**Aim high!** If you can settle **Erdős #700(c)** completely (either proving an unconditional infinite family or proving a sharp finite/impossibility classification!) in Pure-`Init` Lean 4.36.0 (or Lean 4.36.0 + Mathlib if needed), that is an instant headline breakthrough. Always keep Law-4 novelty & prior-art accounting 100% honest!
