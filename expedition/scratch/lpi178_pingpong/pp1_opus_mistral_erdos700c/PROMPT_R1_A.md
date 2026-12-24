You are participating in a live 4-round multi-model mathematical Ping-Pong collaboration on `Foundation-0/math0`.

### Problem Specification — Ping-Pong Combo 1 (`Opus 5.5 ↔ Mistral 5 Flash`): Erdős #700(c) & Consecutive Powerful Triples (Erdős #364)

Target the **hardest unsolved number-theoretic problems** left explicitly open by our freshly verified PRs `Foundation-0/math0#254` (Erdős #364 unequal-gap spacing conjecture) and `Foundation-0/math0#259` (Erdős #700(a) close-triple formula & five-prime minima):

1. **Primary Target — Erdős #700(c):**
   For composite $n$, let $f(n) = \min_{1 < k \le n/2} \gcd(n, \binom{n}{k})$.
   We know $f(n) \le n / P(n)$ where $P(n)$ is the largest prime factor of $n$. Erdős #700(c) asks: **are there infinitely many composite $n$ with $f(n) = n / P(n)$ that are NOT squarefree (or more specifically, characterizing all composite $n$ with $f(n) = n/P(n)$ and resolving whether infinitely many non-squarefree / prime-power-divisible solutions exist, or proving sharp exact structural obstructions on $p^a \parallel n$ via Kummer's carry theorem)?**
   Inspect our freshly shipped `studies/erdos-open-solves-wave4/` (branch `feat/erdos-open-solves-wave4` on `Foundation-0/math0` or `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/local_astra_7_erdos_open_wave4/`) and `erdosproblems.com/700` / Onishi's characterisations so we don't duplicate known results — push strictly past Onishi & `#259` into genuinely NEW territory on **#700(c)**!

2. **Secondary Target (if #700(c) hits a provably sharp classical barrier after Round 1–2):**
   **Erdős #364 (Consecutive Powerful Triples) / Sharp Effective Thresholds for Almost-Consecutive Powerful Triples $n, n+1, n+2$**: using our `abc-lean` / Vojta / Pell-conic / $p$-adic valuation machinery, prove a sharp unconditional obstruction (e.g., exact modular/elliptic/Pell exclusion families or sharp effective lower bounds / complete resolution of explicit structured families of consecutive powerful triples $a^2 b^3$, $c^2 d^3$, $e^2 f^3$!).

**Aim high!** If you can settle **Erdős #700(c)** completely (either proving an unconditional infinite family or proving a sharp finite/impossibility classification!) in Pure-`Init` Lean 4.36.0 (or Lean 4.36.0 + Mathlib if needed), that is an instant headline breakthrough. Always keep Law-4 novelty & prior-art accounting 100% honest!


### Shared Ping-Pong State
- Shared working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp1_opus_mistral_erdos700c`
- Prior round logs:
- (None yet — you are opening Round 1.)
- Target on-disk PR staging directory (NEVER `/tmp`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_pp1_opus_mistral_erdos700c`
- Target git branch: `feat/pp1-erdos700c-consecutive-powerful`
- Write your round output file to: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp1_opus_mistral_erdos700c/ROUND1_A.md`

### Your Role: Round 1 (Model A — Initial Deep Attack & Bottleneck Isolation)
1. Read the problem specification carefully and inspect any relevant existing files in `[REDACTED_SECRET:unix_home_path]/Projects/math0` or `Foundation-0/math0`.
2. Perform deep mathematical exploration (use Python exact `int`/`Fraction` experiments freely in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp1_opus_mistral_erdos700c/scratch_r1/` to test conjectures, locate exact formulas, and hunt counterexamples!).
3. Write a crisp, technically dense report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp1_opus_mistral_erdos700c/ROUND1_A.md` containing:
   - Your sharpest target theorem / open-problem resolution strategy (exact formula / algebraic operator).
   - Full proof architecture broken into explicit lemmas.
   - **The exact sharpest bottleneck lemma(s) or potential gap(s)** you want your Round-2 partner (B) to attack, stress-test, or unlock with an orthogonal perspective.
   - Any working prototype Lean 4.36.0 skeleton or exact Python evidence saved in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp1_opus_mistral_erdos700c/work/`.
4. Do NOT commit or push yet — focus on maximum mathematical depth and giving your partner concrete, falsifiable claims to push back on.
