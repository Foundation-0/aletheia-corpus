# Auto-SOP25 × SOP27 Why-Peel: Quad-Ridge XOR (`strike_quad_ridge_xor/`)

You are an independent adversarial auditor running **SOP-25 (Expectation-Mismatch Inversion) + SOP-27 (Recursive "Why?" Peeling with T1–T4 Sieve)** on:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike_quad_ridge_xor/`
- Inspect `SUMMARY_QUAD_RIDGE_XOR.md`, `MATH.md`, `PROTOCOL.md`, `STAGE1_VERDICT.json`, and the `.py` implementation files (read-only! Do NOT edit existing files or launch GPU jobs).

## The Three Massive Surprises to Peel to T1–T4 Bedrock
1. **Surprise 1 — Fixed-State `100.00%` vs Live `14.44%` (`d=64`, `8×8` XOR):**
   - At `d=64` fixed state (single phase, no decay), `Lin-Ridge` hit the 2-line XOR wall (`47.36%` / `13.36%`) while **`Quad-Ridge` achieved `100.00%` / `100.00%`** (and `G2` gauge invariance had `0/313,344` flips under `3x` gain + `det=-1` reflection!).
   - Yet in the **live `L=2049..4095`** test with RoPE + decay, `Quad-Ridge` collapsed to **`51.50%` (`2×2`) / `14.44%` (`8×8`)**!
   - **Peel:** Inspect the exact code (`file:line`) for how RoPE and multi-scale decay interact with the quadratic lift `(P_1 k) ⊙ (P_2 k)`. Quantify cleanly (via a small exact CPU check if helpful, saved only as a tiny scratch check or run via `-c` / script without touching existing files):
     - How much of the `100% -> 14.44%` collapse is **RoPE phase-beating on the quadratic channel** (rotating `k` by `R_t` before Hadamard product mixes frequencies `w_i ± w_j` so `t_query != t_write` destroys key matching!)?
     - How much is **decay attenuation** across `dt = 2049..4095` (`gamma^16..gamma^32`) or **rank-deficiency / random projection dimension `D`**?
     - Crucially: if the **quadratic binding head runs with NoPE (`R_t = I`) + slow decay (`gamma = 0.995` or `1.0`)** while fast linear heads keep RoPE (`gamma = 0.25, 0.70`), does live `L=2049..4095` XOR accuracy recover `~100%`?
2. **Surprise 2 — Decoy Trap (`Quad shuffled = 39–42%` / `12.3%`, `Quad deranged = 35–37%` / `12.5%`, vs `Quad cross-episode = 0.29–0.42%`):**
   - Why did within-table `Quad shuffled` AND even `Quad deranged` (zero fixed points!) STILL score `34.86%–36.62%` on `2×2` and `12.50%` on `8×8`, while `Quad cross-episode` dropped cleanly to `0.29–0.42%`?
   - Explain the exact linear-algebra / marginal-expectation reason (when only `4` or `64` values appear in the table, a linear readout projects onto the row/column mean subspace `v_row + v_col` -> `1/2` or `1/8` chance among table values even under derangement!) — and specify the exact mathematically valid counterfactual decoy for composite-binding tables!
3. **Surprise 3 — CPython Held-Out BPB (`Quad 2.893` vs `Lin 2.747` at `L=2048`, and `Window + Quad` Hybrid with RoPE on both branches `1/3` wins):**
   - Inspect exact parameter allocation (`d_in = 32 -> 64` vs `Lin d = 64`, FFN widening, and RoPE-on-quadratic-lift beating!). Separate **T1/T2** (halving `d_in` to `32` + RoPE beating on quadratic channel) from **T3/T4** (whether quadratic keys help or hurt next-byte LM when local attention already handles short-range interactions).

## Deliverable
Write ONE compact, evidence-backed Markdown report (`<=100` lines, exact `file:line` citations, explicit T1–T4 table, and clear Go/No-Go recommendation on whether a minimal **NoPE-Quadratic Slow Head + RoPE-Linear Fast Head** follow-up is worth `$0.05` on L4 or if CPython LM has hit a T4 boundary) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike_quad_ridge_xor/SOP27_WHY_PEEL_QUAD_RIDGE.md`
