# `EXP-BRAID-TOURNAMENT-W1` — First Closed-Loop `$0` Tournament of `braid_matcher.py`'s Top 4 Convergences & Dead-End Resurrections (`2026-12-05 UTC`)

> **Governance & Execution Discipline (`#6483`, `SOP-12` / `SOP-20` / `SOP-22b`, `Laws 1-5`, `H4` Zero-Claude):**
> `$0.00` pure Python 3 stdlib + `fractions.Fraction` (`CUDA_VISIBLE_DEVICES=""`, `WEIGHTS=0`, `0` bare `assert`s globally, `0` floats & `0` `ast.Div` across all `26` exact-`Q` oracle/verifier functions, `15` blind seeds `10..14, 20..24, 30..34` + disjoint `cal_seed=99`, `14/14` domain-valid `R5` negative controls, `3x -I` bit-exact parity, `aletheia audit-check PASS`).
> - **SOP-12 Preregistration:** `scratch/PREREG_BRAID_TOURNAMENT_W1.json` (`sha256:a2013575d2f3fbda2ea296c5b7344004d189f76848ad2494ffe11beb509f8d78`)
> - **Tournament Harness:** `scratch/probe_braid_tournament_w1.py` (`sha256:d960cae219204b6bc388c179f5e71f138ba7fb6fdd5c3d30e5e423f38bca2e81`)
> - **Tournament Results JSON:** `scratch/braid_tournament_w1_results.json` (`sha256:e1a850ec335b1a59a5edff6868923fcc4d314a951c277c30341f41bc75d62f39`, `payload_sha256:4172bad4d72d25240e3d640f1fea6a318cf52d7cd1d3ad7c14e1db756cb244db`)
> - **Updated Card Store (`OPERATOR_CARD_V2`):** `cartography/operator_cards.json` (`sha256:d7cecc984023099a347cf89723aa11b7e053824e74a388aac55e0e782216d9a6`, `59` cards, `payload_sha256:025073900290983fd44078cf05925ea415daa590d8c708d148a6ce5ebc734ffe`)
> - **Matcher Engine (Untouched):** `tools/braid_matcher.py` (`sha256:387ac8d80af706c5a46bf9ebbd11036ba1530e7b0467cf97becd2a30e8b6bd14`, `--selftest` `3x -I` `a000ab0f2f0c74d867c061e493044fd2340691a6b276b0911ce1ae17f7246555`, `14/14` R5 PASS)

---

## 1. Executive Verdict & Empirical Precision (`K_promoted / 4 = 2/4 = 1/2`)

| Match | Emitted `braid_matcher.py` Discovery (`EV/cost`) | Exact-`Q` Oracle | 15-Seed Blind Result | Matched Null | Final Verdict |
| :--- | :--- | :---: | :--- | :--- | :---: |
| **Match A (`HT-1`/`KG-1`)** | `P440 Dyadic 2-Way CI -> HALO PacedWhiteCircleGate` (`4686/175`) | **PASS** (`2/1`, `17/1`, `25/1`, swap diff `0/1`, `5/1 ev/s`) | **`15/15`** vs IID Wilson & **`15/15`** vs 1-way ASCollab (`43.33% / 33.17% -> 2.00%` asym false-safe; `98.0% / 98.5%` seq cov; swap diff `0.0037`) | **`100.0%`** safe power + **`75.0%`** API budget savings (`0` reg) | **`PROMOTE`** |
| **Match B (`HT-2`/`KG-2`)** | `DetReduce 127b (P435) -> S174 & MaleCNS S102` (`153/5`, `4806/175`) | **PASS** (`W8_s` `48b` fits; `S174` `2^1000` caught overflow; `S102` `122b/100b` Schur & non-Abelian `[W8_s, W8_s^T]!=0`) | **`15/15`** vs `Float64` & **`15/15`** vs `Kahan` on BOTH `S102` (`14.60 / 11.33 -> 1.00/16`) & bounded `S174` (`13.73 / 10.80 -> 1.00/16`) | `0/1` exact err (`0` reg); **`GALACTIC_BITWIDTH_EXCEEDS_127B`** logged | **`PROMOTE` (Scoped `<2^126`)** |
| **Match C (`HT-3`/`KG-3`)** | `UniversalJerk -> D^3 Brake` (`kill:d3_cold_start_permanent_brake`, `17136/625`) | **PASS** (`Thms 1-8` incl. `E3=2`, `4/16/64`, `d6=0`, Thm 8 `4p^2>0`, `ker(D^3)` blind) | **C1 Sensor PASS `15/15`** (`F1 0.163 -> 0.474` across `1e-3..1e3`); **C2 Resurrection FAIL**: perm `4/15` (`rew 0.7516 < 0.7717`), gated `0/15` (`rew 0.7634`) vs `AdamW` | Raw brake `+7.18%` quad white-noise tax (Thm 8); gated `-1.04%` | **`HONEST_KILL`** |
| **Match D (`HT-4`/`KG-4`)** | `5-Design + Q5 -> Cataglyphis` (`kill:qsa_zero_shot_cataglyphis`, `6747/250`) | **PASS** (`D4` `24` roots `0/1` odd, `12/1` iso 2nd/4th vs `-512` `INT4`; `Q5` `7.06 GiB < 8 GiB`) | **D1 QSA FAIL**: degrades `Q5_NoCat` L2 on **`11/15`** (`1.779 vs 1.639`, `+8.6%`), `6.1%` hard rec; **D2 Nav FAIL**: `2.25 bpw` single-shell `D4` **`9/15`** vs 2b `Z^1` & **`0/15`** vs 4b `Z^1` (`19.84 vs 2.25`) | `0` stationary err (`D2`), severe `11/15` clean-query L2 reg (`D1`) | **`HONEST_KILL`** |

**Key Takeaway on Automated Discovery Precision (`2/4 = 50.0%`):**
- **Both Open-Lock Pairwise Convergences (`Match A`, `Match B`) succeeded `15/15`** with clean mathematical invariants and immediate production value (`HALO Dec-13` `$500` API gating & `MaleCNS S102`/bounded-`S174` bit-exact reductions).
- **Both Automated Dead-End Resurrections (`Match C`, `Match D`) were FALSIFIED (`HONEST_KILL`)** because the mined `HONEST_KILLED` cards in `operator_cards.json` omitted deeper secondary obstructions (`COLD_START_SPIKE_LR_STARVATION` in Match C; `PRETRAINED_BASIS_MISALIGNMENT` and `SINGLE_SHELL_D4_ANGULAR_VARIANCE_WALL` in Match D). Feeding these 4 newly exposed obstructions back into `operator_cards.json` permanently upgrades `braid_matcher.py`'s precision!

---

## 2. Detailed Match Findings

### Match A (`PROMOTE` — Immediate HALO Dec-13 Win)
- **Exact-`Q` Oracle:** Reproduces exact `25x25` variance underestimates (`2/1` symmetric 1-way, `17/1` at `1:16` asymmetry, `25/1` IID), exact `A <-> B` swap invariance (`V_2way(Y) == V_2way(1-Y^T) = 119/2700`, diff `0/1`, while 1-way breaks swap `1/300 != 19/450`), and `PacedWhiteCircleGate` invariants (`<= 5/1 ev/s`, `burst >= 1`, `view="full"`, `role="assistant"` on tool calls, `$500 = 500,000,000` micros).
- **15-Seed Sequential Gating (`600` episodes/regime across geometric checkpoints `8x8 -> 12x12 -> 16x16`):**
  - On the `1:16` asymmetric borderline-unsafe null (`sd_A=0.20, sd_B=1.00, p=0.50`), `Baseline_1Way_ASCollab_Seq` commits **`43.33%`** catastrophic premature false-safe stops (`56.67%` coverage) and `Baseline_IID_Wilson_Seq` commits **`33.17%`** (`66.83%` coverage) even WITH geometric alpha-spending!
  - `Ablation_2Way_FixedAlpha_NoSpend` cuts error to `4.17%`, while **`Candidate_2Way_Pigeonhole_AnytimeGate`** (`Owen 2-way pigeonhole + finite-sample df inflation + alpha_k = 0.05/2^k`) achieves **`2.00%`** false-safe (`98.00%` coverage, **`15/15` wins vs BOTH baselines**), **`1.50%`** on symmetric null (`98.50%` coverage), swap width parity **`0.003655`**, and **`100.0%` detection power + `75.0%` API budget savings** on the matched truly-safe policy regime.
- **HALO Action:** Wire `Candidate_2Way_Pigeonhole_AnytimeGate` directly into `wc-spec`'s `PacedWhiteCircleGate` for Dec-10/13 `$500` API gating.

### Match B (`PROMOTE` Scoped `<2^126` + Boundary Obstructions Exposed)
- **Real Upstream Grounding:** Loaded live pinned `s102_malecns_anchor.json` (`sha256:067638e0...`), verifying real `W8_s` `||W8_s||_F^2 = 145,586,864,588,280` (`48 bits`), split-K sum `26,148,152`, and `S174` `CS-09` `BF16` (`eta_3=3/254 < 9/542`, `eta_4=4/253 > 1/362`).
- **15-Seed Blind Cancellation & `T=200` Rollouts (`16` permutations/seed):**
  - `MaleCNS S102`: `Float64_Direct` **`14.60/16`** unique digests, `Float64_Kahan_Compensated` **`11.33/16`**, **`DetReduce_127b_ExactInt`** **`1.00/16`** (`0/1` exact error, **`15/15` vs Float64 & Kahan**, `0` null regressions).
  - `S174` Bounded Shadow (`<2^126`): `Float64_Direct` **`13.73/16`**, `Float64_Kahan` **`10.80/16`**, **`DetReduce_127b_ExactInt`** **`1.00/16`** (`0/1` exact error, **`15/15` vs Float64 & Kahan**, `0` null regressions).
- **Exact Boundary Walls Discovered:**
  1. `S174` Galactic crossover magnitudes (`williams_23727 = 2^1000`, `1001 bits`) deterministically overflow fixed 127-bit limbs (`ERR_DETREDUCE_127B_OVERFLOW`) -> logged as `GALACTIC_BITWIDTH_EXCEEDS_127B` & hazard `BITWIDTH_127B_OVERFLOW_GALACTIC_SCALE`.
  2. Real `S102` `8->3` exact Schur complement `S_B` requires rational division with max numerator **`122 bits`** and max denominator **`100 bits`**, and real `W8_s` has `[W8_s, W8_s^T] != 0` (`NON_ABELIAN_COMMUTATOR_DRIFT` remains OPEN).

### Match C (`HONEST_KILL` on Resurrection — Scoped Sensor/Brake Split)
- **Exact-`Q` Oracle:** Verified all 8 theorems of `UniversalJerkConservation.lean` (`quad_d3_zero=0`, `c1Kink E3=2`, `sawtooth 4/16/64`, `quintic d6=0`, discrete Euler-Lagrange `-d6`, `[1,2,6,20,70]` Parseval law, Theorem 8 `(q+p)^2 - (q-p)(q+3p) = 4p^2 > 0`, & `ker(D^3)` degree-2 ramp blindness requiring golden-anchor rollback).
- **C1 (Multi-Scale `Phasic D^3` Sensor across `1e-3..1e3`):** **`PASS 15/15`**! Scale-invariant MAD-normalized `UniversalJerk` raises mean F1 from `0.1630` (fixed-threshold raw `D^3`) and `0.0000` (normalized `D^1`, blinded by quadratic curvature) to **`0.4736`** (`2.91x`), winning `15/15` against both while preserving `ker(D^3)` awareness.
- **C2 (Authentic `1A-ii` Tsallis `J_q`-GARL Cold-Start Brake Resurrection):** **`FALSIFIED / HONEST_KILL`**!
  - `Baseline_AdamW`: reward **`0.7717`**, `peak_gnorm = 1.2905`, `quad_null_loss = 0.016391`.
  - `Killed_Permanent_D3_JerkBrake`: reward `0.7580` (`4/15` joint wins), **`+7.18%`** quadratic white-noise null tax (empirically reproducing Theorem 8 `parseval_whitenoise_obstruction`!).
  - `Candidate_Permanent_UnivJerk_NormBrake`: reward `0.7516` (`7/15` reward, `11/15` peak gnorm, **`4/15` joint wins** < `12/15`).
  - `Candidate_PhasicGated_UnivJerk_Brake`: removes quadratic white-noise tax (`-1.04%`), yet STILL trails `AdamW` reward (`0.7634`, **`0/15` joint wins**): braking during rare lucky hard-task spikes (`p < 1/6`) slows cold-start valley escape (`COLD_START_SPIKE_LR_STARVATION`).

### Match D (`HONEST_KILL` — Both Zero-Shot QSA Resurrection & Single-Shell D4 Nav Falsified)
- **Exact-`Q` Oracle:** Confirmed `D4` 24-cell (`24` integer roots) is an exact spherical 5-design (`0/1` odd moments `1, 3, 5`; isotropic `12/1` 2nd & 4th moment ratios vs asymmetric `INT4` `m1=-8, m3=-512`) and `Q5-D4` (`7,577,256,960 B < 8 GiB`) cures `BF16` OOM (`9,618,572,288 B > 8 GiB`).
- **D1 (`kill:qsa_zero_shot_cataglyphis` Resurrection):** **`HONEST_KILL`** — braiding `D4` 5-Design + `Q5` onto zero-shot uncalibrated Cataglyphis `T^4` features **degrades clean-query attention L2 vs `Q5_D4_5Design_NoCataglyphis` on `11/15` blind seeds** (`1.7792` vs `1.6386`, `+8.6%` worse; `Q0 = 1.5777`) and yields only **`6.11%`** hard-distractor recall (`9/15` vs `0%`). Quantization cannot cure **`PRETRAINED_BASIS_MISALIGNMENT`** — learned/tiny-cal projection (`Q4d`) is required.
- **D2 (Quantized *Cataglyphis* `S^3/T^2` Angular Path Integration, `T=500`):** **`HONEST_KILL`** — at strictly matched quantized scale (`2.25 bpw`: 24 roots + 4-bit scale), single-shell `D4` achieves mean homing error `19.84` vs `20.89` for matched 2-bit `Z^1` (only **`9/15` blind wins**, failing `>=12/15`) and loses **`0/15`** to `4.0 bpw` symmetric `Z^1 Q4` (`2.25`, `8.8x` better). Exact cubic-bias cancellation (`0/1`) does NOT eliminate the `60-deg` single-shell Voronoi angular variance random walk (`SINGLE_SHELL_D4_ANGULAR_VARIANCE_WALL`); cumulative navigation requires a multi-shell lattice codebook.

---

## 3. Closed-Loop Feedback Applied to `cartography/operator_cards.json`

Updated `cartography/operator_cards.json` cleanly under strict `OPERATOR_CARD_V2` validation (`58 -> 59` cards, `before_sha: da44c5f4... -> after_sha: d7cecc98...`):
1. **Promoted Operators Recorded:** Annotated `thread:10_p440_cmopd_band_l1_dyadic_ci` + `thread:14_halo_dec13_competition` (`Match A` `15/15`), annotated `thread:09_p434_p435_detreduce_g1g6` + `rag:track_s102_malecns_connectome` + `rag:track_s174_galactic_shadow` (`Match B` `15/15` scoped `<2^126`), and ingested `audit:exp_braid_tournament_w1` exposing verified `KEY_DYADIC_2WAY_ANYTIME_HALO_GATE` & scoped `KEY_UNIVERSAL_JERK_MULTISCALE_SENSOR`.
2. **4 Newly Discovered Obstruction Locks & 3 Hazards Registered (`unresolved_open_walls: 3 -> 7`):**
   - `rag:track_s174_galactic_shadow` += `GALACTIC_BITWIDTH_EXCEEDS_127B` (`UNRESOLVED`, `0` compat keys) + `BITWIDTH_127B_OVERFLOW_GALACTIC_SCALE` hazard on `DetReduce`.
   - `kill:d3_cold_start_permanent_brake` += `COLD_START_SPIKE_LR_STARVATION` (`UNRESOLVED`, `0` compat keys) + `PARSEVAL_WHITENOISE_DRAG_PERMANENT_BRAKE` hazard on `UniversalJerk`.
   - `kill:qsa_zero_shot_cataglyphis` += `PRETRAINED_BASIS_MISALIGNMENT` & `SINGLE_SHELL_D4_ANGULAR_VARIANCE_WALL` (`UNRESOLVED`, `0` compat keys) + `SINGLE_SHELL_D4_ANGULAR_VARIANCE_WALL` hazard on `KEY_D4_E8_BW16_SPHERICAL_5DESIGN`.

---

## 4. Verification Matrix (`14/14` R5, `3x -I` Bit-Exact, `audit-check PASS`)

| Gate | Target / Check | Result | SHA-256 Receipt |
| :--- | :--- | :---: | :--- |
| **`3x -I` Parity (Tournament)** | `probe_braid_tournament_w1.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **PASS (`0` stderr)** | `e1a850ec335b1a59a5edff6868923fcc4d314a951c277c30341f41bc75d62f39` |
| **`3x -I` Parity (Matcher)** | `tools/braid_matcher.py --selftest` (`59` cards post-feedback) | **PASS (`14/14` R5)** | `a000ab0f2f0c74d867c061e493044fd2340691a6b276b0911ce1ae17f7246555` |
| **`R5` Negative Controls + Self-AST** | `14/14` domain-valid controls (`0` bare asserts, `26` exact-`Q` fns w/ `0` floats & `0` `ast.Div`) | **`14/14 PASS`** | `payload:4172bad4d72d25240e3d640f1fea6a318cf52d7cd1d3ad7c14e1db756cb244db` |
| **`aletheia audit-check`** | `--safety-scan --include-host-hygiene` on all generated/modified files | **PASS (`0` leaks/host paths/CRLF)** | Verified pre-handoff |
