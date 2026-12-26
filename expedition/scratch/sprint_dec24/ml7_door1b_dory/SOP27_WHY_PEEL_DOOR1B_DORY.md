# SOP-27 Why-Peel & False-Bedrock Sieve: Door 1B (Dory 2.0-4B, `PARTIAL`)

- **Target:** `ml7_door1b_dory/DOOR1B_DORY_REPORT.md` (`results_door1b_dory.json`, `sha256=c7266863f96bc8ca3f0fe7b11df4f4ef6bde84623cc9a2c21fad13fd8ddc29bc`)
- **Surprise / Gate Trip:** `KG-D1B-1 PASS`, `KG-D1B-2 PASS` (`-34.052%` pooled KL vs `W4_RTN`), `KG-D1B-4 PASS` (`12/12` `GEN_12`, `0 B` VRAM exit, `5463 MiB` peak), **but `KG-D1B-3 FAIL`** (`PARTIAL`) because `D1B_CROSS_DAMP` (chosen by minimum pooled KL: `0.074496`) lost pooled NLL to `NULL_UNIF_O` (`2.293788` vs `2.291248`), and `NULL_UNIF_O` landed only `+0.001411` KL above `D1B_CROSS_DAMP` (`+0.001228` above `D1B_O_DAMP`), failing 16-way Holm over `12` evaluation blocks.

## Layer-by-Layer Why-Peel + Four-Test Sieve (T1-T4)

### Layer 1 — Why did `D1B_CROSS_DAMP` lose NLL to `NULL_UNIF_O` while winning KL?
- **T1 (Selection-Metric / Allocation Split):** Selection (`door1b_dory_close.py:940`) picked the arm minimizing pooled KL (`D1B_CROSS_DAMP`: `0.074496` KL vs `D1B_O_DAMP`: `0.074679`, gap `-0.000183`). To chase that `0.000183` KL gain, `D1B_CROSS_DAMP` pulled `6,107` promoted W6 rows OUT of the `4x`-visited looped core (`33,675 -> 27,568`) and placed them into `post`-loop `down_proj` (`1,653 -> 7,759`). That trade hurt pooled NLL by `+0.004173` (`2.289615 -> 2.293788`) and STEM NLL by `+0.006871` (`1.798106 -> 1.804977`).
- By contrast, **`D1B_O_DAMP` (`95.32%` looped `O` rows) beat `NULL_UNIF_O` on BOTH pooled KL (`0.074679 < 0.075907`) and pooled NLL (`2.289615 < 2.291248`)**, plus prose NLL (`2.778561 < 2.781125`) and STEM NLL (`1.798106 < 1.798804`).

### Layer 2 — Why did `NULL_UNIF_O` (`0.075907` KL, `2.291248` NLL) perform so strongly compared to `NULL_WIN_FIXED` (`0.093845`) and `NULL_ISO_CLIP` (`0.147211`)?
- **T2 (Basis / Null-Decompounding Audit):** `NULL_UNIF_O` is NOT a family-agnostic baseline — it ALREADY incorporates TWO of the three active mechanisms:
  1. **Output-family restriction (`O`-only, `0` rows in `W_in`/`up_proj`):** Shifting the exact same `35,328`-row W6 budget from `W_in` (`NULL_WIN_FIXED`, `99.8%` looped, KL `0.093845`) to `O` (`NULL_UNIF_O`, `48.3%` looped, KL `0.075907`) cuts KL by **`-19.11%`** (`p = 0.00024`, `12/12` blocks).
  2. **EB-damped Hessian clipping ($\lambda = 1.0 > 4/7, f_{\min} = 0.84$):** Replacing EB-damped clipping with isotropic clipping (`NULL_ISO_CLIP`, $H=1$) blows up KL by **`+93.9%`** (`0.075907 -> 0.147211`, `+30.3%` WORSE than unclipped `W4_RTN`!).
  3. **Structural loop overlap:** Because `14/29` (`48.3%`) of Dory 2.0-4B's `O` matrices ARE looped (`L14..51`), uniform allocation across `O` already puts `17,052` rows inside the looped core.

### Layer 3 — Why did `12` blocks fail Holm correction on the residual depth-weighting gap (`D1B_O_DAMP` vs `NULL_UNIF_O`)?
- **T3 (Dual / Statistical Power Inversion):** Under a 1-sided exact sign test on `n = 12` blocks, the smallest achievable p-value is $2^{-12} = 0.000244$; for `10/12` wins, $p = 79/4096 = 0.0193$, which after 16-way Holm correction (`8 nulls x 2 metrics`) exceeds `0.05` (`0.1401`–`0.3779`). With `12` blocks, ONLY effects large enough to win `11/12` or `12/12` blocks can pass `KG-D1B-3` simultaneously across all 8 nulls.
- Consequently, Door 1B separates cleanly into:
  - **Tier-1 certified effect (clears 16-way Holm, `12/12`):** Output-projection (`O`) family protection + EB-damped clipping (`-34%` KL vs `W4_RTN`; beats `NULL_WIN_FIXED`, `NULL_ISO_CLIP`, and `5/5` `NULL_RAND_O` on KL).
  - **Tier-2 real but smaller effect (directionally positive on `D1B_O_DAMP`, underpowered vs `NULL_UNIF_O` at `n=12`):** Concentrating `O` bits inside the `4x`-looped core (`95.3%` vs `48.3%`) adds an extra `-1.62%` KL and `-0.00163` NLL over uniform `O`, because `pre`/`post` `O` layers still matter at `W4`.

### Layer 4 — T4 Bedrock Verdict & Actionable Design Transfer (`Dory 2.0-4B CrystalSpec v2`)
- **Bedrock Status (`CERTIFIED_DESIGN_BOUNDARY`):** The true bedrock is a **two-factor hierarchy**: (1) protecting residual-writing `O` projections + EB-damped clipping accounts for `~95%` of the KL reduction; (2) within `O`, looped `4x` layers carry higher leverage per byte (`D1B_O_DAMP` dominates `NULL_UNIF_O` on all 4 NLL/KL columns), while completely abandoning outer `O` leaves a small residual penalty.
- **Direct Transfer to `Dory 2.0-4B CrystalSpec v2` (`build_and_ablate_dory_v2.py`):**
  1. Do NOT use marginal single-row KL selection that steals looped `O` bits for `post` `down_proj`.
  2. Test BOTH `V2_EQ` (`14/14` looped `O` W8 at exact `2.84 GiB` ancestor parity) AND `V2_PARETO_W8` (`29/29` ALL `O` W8, capturing BOTH the macro `O` effect and looped depth without sacrificing pre/post `O`!) AND `V2_PARETO_BF16` (`14/14` looped `O` native BF16 + `3` highest-sensitivity outer `o_proj` W8).
  3. Report Door 1B honestly as `PARTIAL` (`KG-D1B-3` failed vs `NULL_UNIF_O` under 16-way Holm at `n=12`) in all ledgers and model cards (Law 4).
