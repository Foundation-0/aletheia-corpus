# Phase-1 Unseen-Path Strike — Witt-1-Guided Flip-Escape on DeepMind `(5,5,5)` Rank-96 $\mathbb F_2$

You are GPT-6.3-Astra in pure Phase-1 Discovery Mode (Original Aletheia 5 Laws — zero Lean/PR/apros boilerplate).

## Why This Matters (Fresh Bombshell from Round 4!)
In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_grok47_pisot_witt_fmm/astra_f2.npz` (official DeepMind AlphaTensor `factorizations_f2.npz`):
- **17/20** published $\mathbb F_2$ schemes lift instantly to exact `{-1,0,+1}` $\mathbb Z$ schemes.
- **Exactly 3/20** fail full unrestricted Witt-1 mod-4 lifting:
  1. `(4,4,4)` R47 (`cert=500`, `nullity=139=sym`, **`0` direct Kauers-Moosbauer 2-flips** — infinitesimally rigid isolated vertex!).
  2. `(4,4,5)` R63 (`cert=351`, `29` flip pairs, `+79` excess nullity) — **ESCAPED IN 4 FLIPS (`ASTRA121`)**, killing the 351-cell obstruction and unlocking an exact $\mathbb Z$ rank-63 algorithm!
  3. **`(5,5,5)` R96 (`cert=828`, `rhs=109`, `33` flip pairs, `+100` excess nullity!!)** — DeepMind's published `(5,5,5)` R96 vertex fails mod-4 Witt-1, **JUST LIKE `(4,4,5)` R63 DID, AND HAS EVEN MORE FLIP DEGREES OF FREEDOM (`33` pairs, `+100` excess nullity)!**

Note on world record context: DeepMind AlphaTensor found `R=96` for `5x5x5` ONLY over $\mathbb F_2$ (`R=98` over $\mathbb Z$; later Kauers-Moosbauer/Sedoglavic reached `R=97` over $\mathbb Z$ and `R=94..95` over $\mathbb F_2$). **If a Witt-1-guided $\mathbb F_2$ flip-walk from DeepMind's `(5,5,5)` R96 escapes the 828-cell mod-4 obstruction and lifts to $\mathbb Z$ (or $\mathbb Z/4\mathbb Z$ -> $\mathbb Z$), we either discover a brand-new exact $\mathbb Z$ `5x5x5` Rank-96 (or lower!) scheme OR uncover a deeper flip-component obstruction!**

## Mission (Fast C/Python Bit-Packed Engine — Target <= 5 Minutes, CPU-Only!)
Work directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok47_blitz_lpi482/r96_flip_escape/` (create it).
1. Load `(5,5,5)` R96 from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_grok47_pisot_witt_fmm/astra_f2.npz` (verify `0/15625` $\mathbb F_2$ error and confirm the initial `828`-cell mod-4 obstruction).
2. Build a **blazing-fast C (compiled with `gcc -O3 -march=native`) or bit-packed Python/NumPy** Kauers-Moosbauer flip-graph engine for `(5,5,5)` R96 supporting:
   - Standard 2-term flips (`u_i = u_j => (v_i, w_i), (v_j, w_j) -> (v_i + v_j, w_i), (v_j, w_i + w_j)` across all 3 legs) + optional `reduce` (if any duplicate collapses rank `96 -> 95`!) + optional `Plus-1 -> flip -> Reduce` (`96 -> 97 -> 96` bridges if standard flips stall!),
   - Fast **Witt-1 mod-4 obstruction scorer** (check `Sign-Mod4` and/or full `F + 2Y` Witt-1 solvability — or track `max|S_abc|` / count of `|S_abc|=8` cells as a fast surrogate guiding the walk, calling the exact $\mathbb F_2$ linear Witt-1 solver whenever `max|S_abc| <= 6` or every `K` steps!).
   - **CRITICAL INSIGHT FROM ROUND 4:** In ALL 20 AlphaTensor schemes, the 17 liftable schemes ALL had `max|S_abc| <= 6`, while ALL 3 unliftable schemes had `max|S_abc| == 8`! Test BOTH: (a) minimizing `#(cells with S_abc >= 8)` / `max|S_abc|` via simulated annealing / tabu flip-walk, AND (b) direct exact Witt-1 rank-gap / obstruction testing along the walk!
3. **IF you find ANY Witt-1-consistent `(5,5,5)` R96 (or `R<=96`!) vertex:**
   - Immediately attempt full **augmented Witt-1 -> Witt-2 -> Hensel / exact $\mathbb Z$ synthesis**!
   - Independently verify `0/15625` exact integer matrix multiplication error (`int` arithmetic, ZERO float!) and save the exact integer tensor to `r96_exact_Z_scheme.json`!
4. **IF NO `(5,5,5)` R96 vertex escapes within budget (honest negative result!):**
   - Report exact flip-graph statistics (vertices visited, min `max|S_abc|`, min `#(|S_abc|>=8)`, min `rk(J)`, whether `Plus-1/Reduce` changes the Witt-1 obstruction, whether `(5,5,5)` R96 drops to `R=95` over $\mathbb F_2$!), and diagnose WHY `(4,4,5)` R63 escaped in 4 flips while `(5,5,5)` R96 resisted (or escaped!).
5. Also run a quick 10-second sanity check on `(4,4,5)` R63 (`astra_f2.npz`) confirming our same engine reproduces the 4-flip escape to a Witt-1-consistent / exact $\mathbb Z$ R63!
6. **Write** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok47_blitz_lpi482/r96_flip_escape/R96_FLIP_ESCAPE_REPORT.md` (`<=200` lines, exact numbers, reproducible commands, honest verdict `[SURVIVED]` / `[FALSIFIED]` / `[PARTIAL/FRAGILE]`).
