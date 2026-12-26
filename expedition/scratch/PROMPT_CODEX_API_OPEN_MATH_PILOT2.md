# Anthropic API Instrument #1 — Pilot 2: 3-Stage Pareto Open-Math Discovery Cascade on 6 Unsolved Frontier Problems (`--max-usd 10.00`)

You are building and running **Pilot 2** of our **Anthropic API Instrument #1 (3-Stage Pareto Open-Math Discovery Cascade: Haiku/Sonnet Batch Fan-Out -> Zero-Cost Exact-Z/Q Deterministic Oracle Filter -> Opus Deep Proof Synthesis on ONLY Oracle-Passing Survivors)**, strictly targeting **100% pure mathematics** (ZERO ML, RL, inference, quantization, or neural-network topics!).

## Ground Truth & Existing Harness on Disk (Inspect First!)
Reuse the proven API key loading, model IDs, pricing ledger, crash-safe `STATE.json`, and Batch API mechanics from Pilot 1:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/api_open_math_cascade/MODELS.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/api_open_math_cascade/open_math_cascade.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/api_open_math_cascade/oracle_filter.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/api_open_math_cascade/SPEND_LEDGER.jsonl`

Write ALL Pilot 2 files and outputs to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/api_open_math_cascade_p2/`.
Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`).
**STRICT CONSTRAINTS:**
1. **Hard budget cap:** `--max-usd 10.00` (check spend BEFORE every API call; never exceed `$10.00`, target `$4–$8` total using 50%-off Batch API + prompt caching!).
2. **Crash-safe resumability:** Persist `STATE.json` and `SPEND_LEDGER.jsonl` after EVERY batch submission / poll / stage completion so zero duplicate batches can EVER be submitted! Never re-submit an active batch ID!
3. **ZERO ML/RL/neural/quantization content** anywhere in any prompt sent to the Anthropic API (`100%` pure mathematics only!).
4. **ZERO `lake build` or heavy RAM workloads** (keep RAM < 500 MiB). NEVER leak the Anthropic API key into logs, receipts, stdout, or files!

## The 6 Unsolved Open-Math Targets (Directly Leveraging Our Unique Theorem Edge)

Build a fresh Stage-1 Batch fan-out (`6` problems × `12` diverse mathematical angles = `72` structured JSON proposals using Haiku/Sonnet via Anthropic Message Batches API, 50% discount) where EVERY proposal MUST output a **concrete, falsifiable exact-$\mathbb{Z}/\mathbb{Q}$ mathematical object** (explicit rational coordinates/weights, explicit polynomial/matrix witness, explicit algebraic identity/SOS decomposition, or explicit finite automaton/code/covering construction) that Stage 2's deterministic Python/`Fraction`/`SymPy` oracle tests with **ZERO LLM trust**:

1. **P1 (`M_2^{convex}(5)` All-`\alpha > 0` & `M_2^{convex}(4)` Below `\alpha = 11.354`):**
   - Known from our `math0#134` & `math0#137`: `M_2^{convex}(4) \ge 3` for `\alpha \ge 12484029160831/2^{40} \approx 11.354` (open feasible set, no witness found `\le 10`), while `6` movable / `8` fixed convex planar sites achieve `3` strict minima for ALL `\alpha > 0` via sextic KMS extrema.
   - **Open Target:** (a) Find an exact-$\mathbb{Q}$ strictly convex **pentagon (`N = 5`)** with positive charges `q_1..q_5 > 0` achieving `>= 3` strict local minima at **`\alpha = 1` (Coulomb!)** or **`\alpha = 2`** (or arbitrary small `\alpha > 0`), OR (b) push `M_2^{convex}(4) \ge 3` strictly below **`\alpha = 10`** (ideally `\alpha \le 6` or `\alpha = 2` or `1`!) with exact-$\mathbb{Q}$ Krawczyk certification!
2. **P2 (Tao ISP Fixed-Link Sharp Constant `c^*(M) < 2/(3M)` & Odd-Dimension `D^*(2k+1)` Exact Law):**
   - Known from our `frontier_tao_beyond_companion`: variable links hit sharp `(D-2)/r^M -> 2/4^M`; fixed links reach every `c > 2/(3M)`; odd-dimension exact minimums just below `\varepsilon = 1/2` are `D^*(3,5,7) = (12, 38, 146)` (`D^* - 2 = 10, 36, 144`).
   - **Open Target:** (a) Construct an explicit exact-$\mathbb{Q}$ fixed-link nilpotent/cyclic contraction beating `2/(3M)` (e.g., `c < 2/(3M)` at `M = 2, 3, 4` with exact Gram positivity `(2\varepsilon)^2 I - Y^\top Y \succ 0` in `Fraction`!), OR (b) derive & verify the exact phase-transition / dimension law for `d = 9` (`D^*(9)` just below `\varepsilon = 1/2` — testing whether `D^* - 2` follows `9 * 4^{k-2} = 576` -> `578` or deviates!).
3. **P3 (Cerny Connected-Swaps Sharp Upper Bound `n(n+1)/2 - 2` & `n = 7` Extremal Check):**
   - Known from our `portal_1337_dec16_wave`: for connected swap generators + 1 singular letter, exhaustive search on `n = 3..6` gives exact max reset length `4, 8, 13, 19 = n(n+1)/2 - 2 < (n-1)^2`, attained by path+end-merge for `n <= 14`.
   - **Open Target:** Either (a) discover a concrete `n = 7` connected-swap automaton with shortest reset word `> 26` (`7*8/2 - 2 = 26`, falsifying the `n(n+1)/2 - 2` conjecture!), OR (b) discover an exact inductive invariant / Lyapunov potential proving `rt(A) <= n(n+1)/2 - 2` for ALL `n >= 3` (verified exhaustively on `n = 3..6` + randomized hard `n = 7, 8` families!).
4. **P4 (Trifference 4th-Moment Constant Inside `[55/18, 10/3]` & Higher-Moment / Krawtchouk Sharpening):**
   - Known from our `portal_1337_dec16_wave`: tight row lemma `sum_{y != x} rho^d <= 2 rho` sharpens the 4th-moment constant from `9 -> 10/3` (and `5 -> 219/50`), with optimal constant bracketed in `[55/18, 10/3 + o(1)]`.
   - **Open Target:** Find an exact symbolic/rational weighted-moment or Cauchy-Schwarz/SOS refinement strictly beating `10/3` (moving down toward `55/18 = 3.0555...`!) OR proving an exact algebraic lower bound showing why `10/3` (or an explicit intermediate rational) is sharp for the 4th-moment family!
5. **P5 (Track 1A `p`-Adic Inert Wall `m = 5^h - 1` & General Odd-`p` Lifting Classification):**
   - Known from `autopeel_queue3` (`track1a_inert_q21_probe`): `(s=5, p=743)` lifts while `m = 5^h - 1` hits a universal `mod N^2` obstruction for all `s >= 3`.
   - **Open Target:** Discover and verify in exact-$\mathbb{Z}$ (`mod p^2`, `mod N^2`) new lifting primes `(s, p)` across `s \in \{3, 4, 5, 6, 7\}` and/or generalize the exact `m = q^h - 1` `mod N^2` inert-wall obstruction theorem across odd primes `q \in \{3, 5, 7, 11\}`!
6. **P6 (Exact-$\mathbb{Q}$ Triangle/Tetrahedron 3D Isotropic Centre Algebraic Locus & Super-Harmonic Gap):**
   - Known from `math0#134`: in `D = 3`, the isotropic centre is DISTINCT from the incenter (`\lambda_0 = (\sqrt{13}-3)/2 \ne \sqrt{3}/(3+\sqrt{3})`) and isotropy has codimension `(D-2)(D+1)/2 = 2`, creating a Super-Harmonic No-Minimum Gap `\alpha_{crit} > (D-2)/2`.
   - **Open Target:** Compute the exact closed-form algebraic curve/point of the 3D isotropic centre for general 1-parameter families of tetrahedra (e.g., regular-base triangular pyramids of height `h` and `D_2d` disphenoids) and find the exact algebraic threshold `\alpha_{crit}(h)` where the interior minimum disappears!

## Stage 2 (Deterministic Exact-Z/Q Oracle) & Stage 3 (Opus Deep Proof Synthesis)
1. **Stage 2 (`oracle_filter_p2.py`):** Run strictly deterministic exact-$\mathbb{Z}/\mathbb{Q}$ (`Fraction`/`SymPy`/exact BFS for Cerny/exact Gram Cholesky for Tao/exact Krawczyk for Riesz) checks on ALL Stage-1 Batch outputs! Score every proposal: `PASS_EXACT` / `PARTIAL` / `FAIL` (0 LLM judgment!).
2. **Stage 3 (Opus Synthesis):** Send ONLY top `PASS_EXACT` / high-leverage `PARTIAL` survivors (capped at `<= 12` survivors, keeping total spend cleanly under `--max-usd 10.00`!) to Opus for deep exact proof synthesis + counterexample tightening.
3. **Standalone Verification & Auto-Peel Hygiene:**
   - Write a clean zero-shared-code exact-$\mathbb{Z}/\mathbb{Q}$ verifier `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/api_open_math_cascade_p2/verify_pilot2_survivors.py` (`0` bare `assert`s, `3× -I PASS`, cert `PILOT2_SURVIVORS_CERT.json`).
   - Write a full `SOP-27` Why-Peel (`L0->L5`) + `LPI-95` Neighbor Excavation (`U-1..U-5`) treatise `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/api_open_math_cascade_p2/SOP27_WHY_PEEL_API_OPEN_MATH_PILOT2.md` covering every verified `N1` survivor (so `K-15` is automatically satisfied!).
   - Run `$HOME/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/api_open_math_cascade_p2` (`PASS`, `PYCACHE=0`, `0` secrets/key leaks!).
   - Write a concise final receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/api_open_math_pilot2_receipt.txt` (`<= 25` lines) listing exact USD spend (`Stage 1`, `Stage 3`, `Total USD`), batch IDs, Stage-1/2/3 funnel counts, exact verified `N1` breakthroughs per target P1..P6, `VERIFY_3X_I`, `CERT_SHA256`, `AUDIT_CHECK`, and Law-4 tags.
