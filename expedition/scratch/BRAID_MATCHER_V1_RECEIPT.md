# `EXP-BRAID-MATCHER-V1` Verification Receipt & Newly Discovered Convergences (`2026-12-05 UTC`)

> **Governance & Verification (`#6477` / `#6478`, `SOP-12` / `SOP-19` / `SOP-20` / `SOP-22` / `SOP-22b`, `Laws 1-5`, `H4` Zero-Claude):**
> Pure Python 3 stdlib + exact `fractions.Fraction` (`$0.00` spend, `CUDA_VISIBLE_DEVICES=""`, `WEIGHTS=0`, `0` bare `assert`s, `0` `ast.Div`, `0` IEEE-754 floats, `O_NOFOLLOW` fail-closed I/O, read-only SQLite `?mode=ro&immutable=1`).
> - **SOP-12 Preregistration:** `scratch/PREREG_BRAID_MATCHER_V1.json` (`sha256:82b05b01664fd6dbf91e1ae659ced7a5ec2d35018a7ea091f1cc2fde515b100c`, `aletheia audit-check PASS`)
> - **Engine:** `tools/braid_matcher.py` (`sha256:387ac8d80af706c5a46bf9ebbd11036ba1530e7b0467cf97becd2a30e8b6bd14`, `aletheia audit-check PASS`)
> - **Typed Card Store (`OPERATOR_CARD_V2`):** `cartography/operator_cards.json` (`sha256:da44c5f44516cd2e81f4d18a2e3585d077e042a6033f2afc61755b35b0c07e49`, `58` cards across all `7/7` pillars, payload `b707aa3541985c88...`, `aletheia audit-check PASS`)
> - **Match Report:** `scratch/braid_matcher_report.json` (`sha256:4b38a686587f635dc0c753061d24837550accbf7bde1e6804d091cbb736356b7`, `aletheia audit-check PASS`)
> - **Dead-End Resurrection Report:** `scratch/braid_resurrections.json` (`sha256:d6569ca1d4f4193390088971b7f08c1e1a4411ca39213f3ecaec46764b3711bf`, `aletheia audit-check PASS`)
> - **Top-5 `$0` Unexplored Probe Specs:** `scratch/braid_top5_probes.json` (`sha256:e5f065ad58f0002006f9624892db20d92beaeb886238c3bb9fac858f9f3d441a`, `aletheia audit-check PASS`)
> - **SQLite Non-Destruction Proof:** `cartography/epistemic_rag.sqlite` unchanged pre-/post-mine (`sha256:cecd134a178e6f6c3a6376a2edfd4cd0c9f11c5427362aed9542ea9a598099ea`, `996` nodes / `14,222` edges).

---

## 1. Whole-Expedition Corpus Mining (`--mine-expedition`, `58` Cards, `7/7` Pillars)

| Source (Read-Only) | Mined Cards | Live Ground-Truth Counts |
| :--- | :---: | :--- |
| `cartography/EMERGENT_BRAID_ATLAS_DEC04.md` | `14` | `14/14` Dec-4 active threads verified (`sha256:8028a369...`) |
| `studies/*/*.lean` (Pure-`Init` Lean `4.36.0`) | `11` | `982` theorems/lemmas counted live across `11` proof modules |
| `cartography/epistemic_rag.sqlite` (`?mode=ro&immutable=1`) | `17` | `996` nodes, `14,222` edges (all `7` pillars incl. `bio_connectome` & `historical_heritage`) |
| `cartography/UNLOCK_FRONTIER.md` | `2` | Wave-22 anchors `track:S175d` & `track:S184` (`sha256:bfb7f002...`) |
| `cartography/frontier_portals.md` | `3` | `245` `### Portal` headers counted (`P431`, `P432`, `P433`) |
| `verification/AUDIT_LOG.md` | `11` | `742` audit rows (`436` `KILLED`/`CONDITIONAL`/`PARTIAL` rows) |
| **Total (`OPERATOR_CARD_V2`)** | **`58`** | **All `7/7` expedition pillars covered** |

---

## 2. Convergence Engine Summary (`--match-all`, `--resurrect-kills`, `--query-lock`)

- **Pairwise `LOCK × KEY` Matches:** `126` (`86` newly discovered unexplored cross-pillar)
- **Triplewise Co-Lock Convergences:** `119` (`95` newly discovered unexplored cross-pillar)
- **Transitive `2`-Hop Chains (`A -> B -> C`):** `96` (`51` unexplored cross-pillar)
- **Transitive `3`-Hop Chains (`A -> B -> C -> D`):** `61` (`19` unexplored cross-pillar)
- **State-Space Firewall Rejections:** `5` (zero false matches leaked!)
  1. `ERR_SPACE_FIREWALL_ZERO_SUM_SIMPLEX_VIOLATION`: `KEY_FULL_RANK_D4_QSI` -> `kill:qsi_moe_zero_sum_simplex` (`ZERO_SUM_SIMPLEX_COLLAPSE` on `PROBABILITY_SIMPLEX`) — **REPRODUCED** (`#6468` `KG-3`).
  2. `ERR_SPACE_FIREWALL_H2_KERR_GAIN_FLOOR` (`2` targets): `KEY_FULL_RANK_D4_QSI` -> `kill:qsi_optifab_h2_kerr_ring` & `thread:12_optifab_g3_photonics` (`H2_KERR_GAIN_FLOOR` on `KERR_QUADRATIC`) — **REPRODUCED** (`#6468` `KG-5`).
  3. `ERR_SPACE_FIREWALL_MISMATCH_CAUSAL_DAG` (`2` targets): `KEY_NATIVE_C11_CUDA_FUSED_GEMV` -> `thread:04_bend_hvm2_causal_ir` & `kill:vanilla_bend_hvm2_dense_center2` (`UNAMORTIZED_SCALAR_IC_OVERHEAD` on sparse `CAUSAL_DAG`).
- **Destructive-Interference (`DI`) Flagged Braids:** `134` (deterministically flags `POST_QUENCH_MASKING_DI2` -> `PRE_QUENCH_EXOGENOUS_D3_TAP` on `QSI + D³` and `SHARED_LOOP_BLEED_DI1` -> `ORTHOGONAL_BUS_VS_LOOP_SPLIT_BLEED_ZERO` on `QSI + SiliLoop`).
- **Unresolved Open Locks (`0` compatible keys anywhere):** `6` (including `H2_KERR_GAIN_FLOOR` [killed], `EXPIRING_META_CREDIT_CLIFF`, `HOMOGRAPH_TOKEN_COLLISION`, `UNVERIFIED_SASS_SM120_REGISTER_SPILL`, `ZERO_REWARD_COLLAPSE_STAGE1`).
- **Instant `--query-lock` Latency:** `0.070s` (`70 ms`, well under `< 1s`).

---

## 3. Newly Discovered High-`EV/cost` Unexplored Convergences (Top-5 Ready-to-Run `$0` Probe Specs, `--emit-top-braids 5`)

| Rank | Probe ID (`$0` CPU) | Class | Pillars Bridged | Exact `Q` `EV/cost` | `KEY -> LOCK` Convergence | `DI` Guards |
| :---: | :--- | :--- | :--- | :---: | :--- | :--- |
| **1** | `EXP-BRAID-PROBE-01` | `PAIRWISE` | `pure_math_formal × verification_swarm` | **`153/5`** (`30.6000`) | `thread:09` `KEY_DETREDUCE_127B_EXACT_INT` -> `rag:track_s174_galactic_shadow` (`FLOAT64_PERMUTATION_DRIFT`) | `[]` |
| **2** | `EXP-BRAID-PROBE-02` | `TRIPLEWISE_CO_LOCK` | `pure_math_formal × verification_swarm` | **`28/1`** (`28.0000`) | `thread:09` `127b DetReduce` + `thread:14` `gVisor Oracle-Lock` -> `rag:track_s158_sop_gap_curator` (`FLOAT64_PERMUTATION_DRIFT + PROSE_VS_KERNEL_VERIFICATION_GAP`) | `[]` |
| **3** | `EXP-BRAID-PROBE-03` | `PAIRWISE` | `pure_math_formal × verification_swarm` | **`2761/100`** (`27.6100`) | `thread:14` `KEY_GVISOR_ORACLE_LOCK_CISPO` -> `portal:P433_lluiseriksson_lean_audit` (`PROSE_VS_KERNEL_VERIFICATION_GAP` — `30/40` bare-`assert` `-O` bypass) | `[]` |
| **4** | `EXP-BRAID-PROBE-04` | `PAIRWISE` | `physical_engineering × pure_math_formal` | **`17136/625`** (`27.4176`) | `study:universal_jerk_conservation_lean` `KEY_LEAN_UNIVERSAL_JERK_CONSERVATION` -> `kill:d3_cold_start_permanent_brake` (`STATIC_TONIC_SWITCH_LAG`) | `QUAD_NULLSPACE_BLINDNESS` |
| **5** | `EXP-BRAID-PROBE-05` | `TRIPLEWISE_CO_LOCK` | `architecture_silicon × optimization_quantization × pure_math_formal` | **`6747/250`** (`26.9880`) | `thread:05` `D4/E8/BW16 Spherical 5-Design` + `audit:exp_siliqwen4_qsa_q5_dropin` `Q5 NVFP4 KV` -> `kill:qsa_zero_shot_cataglyphis` (`BF16_KV_8GB_OOM + LOW_BIT_CUBIC_BIAS_D3`) | `[]` |

**Notable Additional Newly Discovered Unexplored Bridges & Multi-Hop Chains:**
- **Bio-Connectome × Pure-Math (`4806/175 = 27.4629`, `#4` Dead-End Resurrection):** `thread:09` `127b DetReduce` (`PROVED_LEAN`) closes `FLOAT64_PERMUTATION_DRIFT` on `rag:track_s102_malecns_connectome` & `rag:track_s162_malecns_crosspollination` (`166.7k`-neuron *Drosophila* MaleCNS connectome).
- **Optimization × HALO Competition (`4686/175 = 26.7771`):** `thread:10` `P440` `KEY_DYADIC_2WAY_PIGEONHOLE_CI` closes `PASS1_SAMPLE_POWER_AND_DYADIC_BIAS` on `thread:14_halo_dec13_competition` & `frontier:track_s175d_midstack_lora_es`.
- **3-Pillar `3`-Hop Transitive Chain (`2444/125 = 19.5520`):** `audit:exp_siliqwen4_qsa_q5_dropin` (`Q5 NVFP4 KV`) -> `thread:01_siliqwen4_b2pro` -> `thread:07_p438_goedel_prover_v3_guard` (`Guard-v2` `7.40 GiB` local prover) -> `thread:14_halo_dec13_competition` (`HALO Dec-13` `gVisor` `Oracle-Lock`).

---

## 4. Dead-End Resurrection (`--resurrect-kills`)

- **Resurrectable Dead-Ends:** `43` direct `1`-hop + `20` `2`-hop transitive resurrection chains (including `kill:d3_cold_start_permanent_brake`, `kill:qsa_zero_shot_cataglyphis`, `kill:p438_upstream_lean_guard_bypass`, `kill:p440_d4_ot_and_huber_mopd`, `kill:sililoop_2bpw_quant_recovery`, `kill:s121_spheremap_falsified`, `kill:vanilla_bend_hvm2_dense_center2`, and `rag:track_s102_malecns_connectome`).
- **Permanently Firewall-Blocked (`4` — Refused Smuggling!):**
  - `kill:qsi_moe_zero_sum_simplex` (`ERR_SPACE_FIREWALL_ZERO_SUM_SIMPLEX_VIOLATION`)
  - `kill:qsi_optifab_h2_kerr_ring` & `thread:12_optifab_g3_photonics` (`ERR_SPACE_FIREWALL_H2_KERR_GAIN_FLOOR`)
  - `thread:04_bend_hvm2_causal_ir` vs dense CUDA GEMV (`ERR_SPACE_FIREWALL_MISMATCH_CAUSAL_DAG`)

---

## 5. Verification Gates (`KG-1..KG-7` — `7/7 PASS`)

| Gate | Command / Check | Result | SHA-256 Receipt |
| :--- | :--- | :---: | :--- |
| **`3x -I` Parity (`--selftest`)** | `-I -B`, `-I -O -B`, `-I -B -W error` | **`PASS` (`14/14` R5)** | `aa908ee4ed396d082cedc9cce4529f8b62e5e556a6abda22d330941cbe09da3c` |
| **`3x -I` Parity (`--match-all --json`)** | `-I -B`, `-I -O -B`, `-I -B -W error` | **`PASS`** | `4b38a686587f635dc0c753061d24837550accbf7bde1e6804d091cbb736356b7` |
| **`3x -I` Parity (`--resurrect-kills --json`)** | `-I -B`, `-I -O -B`, `-I -B -W error` | **`PASS`** | `d6569ca1d4f4193390088971b7f08c1e1a4411ca39213f3ecaec46764b3711bf` |
| **`3x -I` Parity (`--emit-top-braids 5 --json`)** | `-I -B`, `-I -O -B`, `-I -B -W error` | **`PASS`** | `e5f065ad58f0002006f9624892db20d92beaeb886238c3bb9fac858f9f3d441a` |
| **`R5` Negative Controls + Self-AST** | `14/14` controls (space firewall, DI-1/DI-2, unresolved, bool-as-int, NaN/float, dup/CRLF, zero denom, `10^-17` exact-`Q`, cycle guard, resurrection firewall, symlink/leak, `0` asserts/`ast.Div`/floats) | **`14/14 PASS`** | `payload:42a5d8069d6c47c6b629d812316e1f8a651bde5412cb3303bf9e399e239d4460` |
| **`aletheia audit-check`** | `--safety-scan --include-host-hygiene` on all `6` deliverables (`0` asserts, `0` leaks, `0` host paths, `0` CRLF, `WEIGHTS=0`, `PYCACHE=0`) | **`6/6 PASS`** | Verified on `braid_matcher.py`, `operator_cards.json`, reports & receipt |
