# Wave-22 Recursive Forward-Unlock Frontier (`SOP-22` / `CS-31`)

- **Schema:** `aletheia.sop22.forward_unlock_tree.v1`
- **Deterministic Payload SHA-256:** `b868ab747185956f79a0207b62e0b8bfcd6f245fbfa2d7dd427c1420818377c6`
- **Indexed Corpus Coupled Read-Only (`Track S178` + Wave-22 Winners):** `1000` `OPERATOR_CARD_V1` cards
- **Seeds Expanded (`9`):** `track:S175d`, `track:S171`, `track:S172`, `track:S173`, `track:S174`, `track:S176`, `track:S177`, `track:S178`, `portal:P212`
- **Counts:** Depth-1=`68`, Depth-2 (`U-5`)=`268`, Total=`336` (`VERIFIED_BRIDGE=262`, `CANDIDATE_LEAD=74`, Law-5 Rejections=`40`)
- **`U-1..U-5` Class Coverage:** `U-1` (`COMPOSITIONAL_MULTIPLY`)=`336`, `U-2` (`PARAMETER_FREE_GENERALIZATION`)=`319`, `U-3` (`CROSSOVER_HORIZON_NSTAR`)=`246`, `U-4` (`DUAL_LOCK_KEY_UNLOCK`)=`318`, `U-5` (`RECURSIVE_DEPTH2_EXPANSION`)=`268`

---

## 1. Top Recursive Depth-2 Forward Unlocks (`U-5`, Ranked by Pure-`Q` Smith `EV/cost`)

| # | Law-4 Status | Recursive Chain (`S -> M -> D`) | Classes | Pillars | Smith `EV/cost` (`Q`) | S178 / SOP-16 Cross-Check | Falsifiable Stage-1 Kill Gate |
|---:|---|---|---|---|---:|---|---|
| 1 | `VERIFIED_BRIDGE` | `track:S173` -> `track:S178` -> `track:S177` | `U-5,U-1,U-2,U-3,U-4` | physical_engineering, verification_swarm | `26317629/4400000` (`5.9813`) | NEW_SOP22_DEPTH2_CHAIN / SOP-16: Banu Musa / Al-Jazari | KILL_IF(track:S173 -> track:S178 -> track:S177): KEY-S173-SAFEHALT fails to resolve LOCK-S178-DEPTH1-CLOSURE in regime 'empirical_eval_governance' or violates Law-5 / 3x -I parity under R5 tamper |
| 2 | `VERIFIED_BRIDGE` | `track:S178` -> `track:S177` -> `repo:Foundation-0/continuum` | `U-5,U-1,U-2,U-3,U-4` | pure_math_formal, verification_swarm | `12401019/2200000` (`5.6368`) | NEW_SOP22_DEPTH2_CHAIN / SOP-16: Banu Musa / Al-Jazari | KILL_IF(track:S178 -> track:S177 -> repo:Foundation-0/continuum): KEY-S178-CECH-INDEX fails to resolve LOCK-S177-ODELTA-INODE in regime 'distributed_split_evidence' or violates Law-5 / 3x -I parity under R5 tamper |
| 3 | `VERIFIED_BRIDGE` | `track:S175d` -> `track:S177` -> `track:S178` | `U-5,U-1,U-2,U-3,U-4` | optimization_quantization, verification_swarm | `138591/27500` (`5.0397`) | NEW_SOP22_DEPTH2_CHAIN / SOP-16: Banu Musa / Al-Jazari | KILL_IF(track:S175d -> track:S177 -> track:S178): KEY-S177-SMITH-SAFEHALT fails to resolve LOCK-S175D-PASS1-POWER in regime 'empirical_eval_governance' or violates Law-5 / 3x -I parity under R5 tamper |
| 4 | `VERIFIED_BRIDGE` | `track:S178` -> `track:S177` -> `portal:P214` | `U-5,U-1,U-2,U-3,U-4` | pure_math_formal, verification_swarm | `5210163/1100000` (`4.7365`) | NEW_SOP22_DEPTH2_CHAIN / SOP-16: Al-Kashi; Banu Musa / Al-Jazari | KILL_IF(track:S178 -> track:S177 -> portal:P214): KEY-S178-CECH-INDEX fails to resolve LOCK-S177-ODELTA-INODE in regime 'distributed_split_evidence' or violates Law-5 / 3x -I parity under R5 tamper |
| 5 | `VERIFIED_BRIDGE` | `track:S178` -> `track:S177` -> `tradition:T2_andean_amazonian_nonprose` | `U-5,U-1,U-2,U-3,U-4` | historical_heritage, verification_swarm | `36255033/7700000` (`4.7084`) | NEW_SOP22_DEPTH2_CHAIN / SOP-16: Banu Musa / Al-Jazari; T2 Andean Khipu Knotted-Cord Checksums & Amazonian Upano/Cas | KILL_IF(track:S178 -> track:S177 -> tradition:T2_andean_amazonian_nonprose): KEY-S178-CECH-INDEX fails to resolve LOCK-S177-ODELTA-INODE in regime 'distributed_split_evidence' or violates Law-5 / 3x -I parity under R5 tamper |
| 6 | `VERIFIED_BRIDGE` | `track:S177` -> `track:S178` -> `repo:Proven-Commons/mission` | `U-5,U-1,U-2,U-3,U-4` | verification_swarm | `68796459/15400000` (`4.4673`) | NEW_SOP22_DEPTH2_CHAIN / SOP-16: Banu Musa / Al-Jazari | KILL_IF(track:S177 -> track:S178 -> repo:Proven-Commons/mission): KEY-S178-CECH-INDEX fails to resolve LOCK-S177-ODELTA-INODE in regime 'distributed_split_evidence' or violates Law-5 / 3x -I parity under R5 tamper |
| 7 | `VERIFIED_BRIDGE` | `track:S177` -> `track:S178` -> `repo:Foundation-0/point-charges` | `U-5,U-1,U-2,U-3,U-4` | historical_heritage, verification_swarm | `1169559/275000` (`4.2529`) | NEW_SOP22_DEPTH2_CHAIN / SOP-16: Banu Musa / Al-Jazari | KILL_IF(track:S177 -> track:S178 -> repo:Foundation-0/point-charges): KEY-S178-CECH-INDEX fails to resolve LOCK-S177-ODELTA-INODE in regime 'distributed_split_evidence' or violates Law-5 / 3x -I parity under R5 tamper |
| 8 | `VERIFIED_BRIDGE` | `portal:P212` -> `track:S174` -> `portal:P214` | `U-5,U-1,U-2,U-3,U-4` | physical_engineering, pure_math_formal, verification_swarm | `84483/20000` (`4.2242`) | EXP-Q72b:TB-04, EXP-Q72b:TB-05, EXP-Q72c:3WAY_TRIANGLE / SOP-16: Al-Kashi; Al-Kashi / Al-Biruni | KILL_IF(portal:P212 -> track:S174 -> portal:P214): KEY-S174-NSTAR-DUAL fails to resolve LOCK-P212-LIMIT-HORIZON in regime 'asymptotic_vs_finite_cutoff_regime' or violates Law-5 / 3x -I parity under R5 tamper |
| 9 | `VERIFIED_BRIDGE` | `track:S175d` -> `track:S177` -> `repo:Foundation-0/continuum` | `U-5,U-1,U-2,U-3,U-4` | optimization_quantization, pure_math_formal, verification_swarm | `5103/1250` (`4.0824`) | NEW_SOP22_DEPTH2_CHAIN / SOP-16: Banu Musa / Al-Jazari | KILL_IF(track:S175d -> track:S177 -> repo:Foundation-0/continuum): KEY-S177-SMITH-SAFEHALT fails to resolve LOCK-S175D-PASS1-POWER in regime 'empirical_eval_governance' or violates Law-5 / 3x -I parity under R5 tamper |
| 10 | `VERIFIED_BRIDGE` | `track:S174` -> `track:S177` -> `track:S178` | `U-5,U-1,U-2,U-3,U-4` | verification_swarm | `4408263/1100000` (`4.0075`) | NEW_SOP22_DEPTH2_CHAIN / SOP-16: Banu Musa / Al-Jazari | KILL_IF(track:S174 -> track:S177 -> track:S178): KEY-S178-CECH-INDEX fails to resolve LOCK-S177-ODELTA-INODE in regime 'distributed_split_evidence' or violates Law-5 / 3x -I parity under R5 tamper |

---

## 2. Per-Seed Wave-22 Unlock Horizon Summary

| Seed Card | Pillar | Status | D1 | D2 | Top Recursive/Direct Unlock Path | Top Smith `EV/cost` (`Q`) |
|---|---|---|---:|---:|---|---:|
| `track:S175d` | `optimization_quantization` | `VERIFIED_SAMPLED` | 8 | 32 | `track:S175d` -> `track:S177` | `909/125` (`7.2720`) |
| `track:S171` | `architecture_silicon` | `VERIFIED_SAMPLED` | 8 | 32 | `track:S171` -> `portal:P215` | `3043/525` (`5.7962`) |
| `track:S172` | `optimization_quantization` | `VERIFIED_SAMPLED` | 4 | 14 | `track:S172` -> `track:S165` | `2136/875` (`2.4411`) |
| `track:S173` | `physical_engineering` | `VERIFIED_EXACT` | 8 | 32 | `track:S173` -> `track:S178` | `297/40` (`7.4250`) |
| `track:S174` | `verification_swarm` | `VERIFIED_EXACT` | 8 | 32 | `track:S174` -> `portal:P214` | `1881/200` (`9.4050`) |
| `track:S176` | `pure_math_formal` | `VERIFIED_EXACT` | 8 | 32 | `track:S176` -> `heritage:03_mathematics/abu_abdallah_al_khwarizmi_al_katib_320_387h/mafatih_al_ulum` | `1139/200` (`5.6950`) |
| `track:S177` | `verification_swarm` | `VERIFIED_EXACT` | 8 | 32 | `track:S177` -> `track:S178` | `128889/11000` (`11.7172`) |
| `track:S178` | `verification_swarm` | `VERIFIED_EXACT` | 8 | 32 | `track:S178` -> `track:S177` | `128889/11000` (`11.7172`) |
| `portal:P212` | `physical_engineering` | `OBSTRUCTION_CS06` | 8 | 30 | `portal:P212` -> `track:S174` | `1449/200` (`7.2450`) |

---

## 3. Top Global Depth-1 + Depth-2 Queue (`Smith EV/cost` Priority)

| # | Depth | Law-4 Status | Unlock Path | Primary | EV (`Q`) | Cost (`Q`) | Smith `EV/cost` (`Q`) |
|---:|---:|---|---|---|---|---|---|
| 1 | 1 | `VERIFIED_BRIDGE` | `track:S177` -> `track:S178` | `U-4` | `386667/22000` | `3/2` | `128889/11000` (`11.7172`) |
| 2 | 1 | `VERIFIED_BRIDGE` | `track:S178` -> `track:S177` | `U-4` | `386667/22000` | `3/2` | `128889/11000` (`11.7172`) |
| 3 | 1 | `VERIFIED_BRIDGE` | `track:S174` -> `portal:P214` | `U-4` | `5643/400` | `3/2` | `1881/200` (`9.4050`) |
| 4 | 1 | `VERIFIED_BRIDGE` | `track:S177` -> `repo:Foundation-0/continuum` | `U-4` | `24057/2000` | `3/2` | `8019/1000` (`8.0190`) |
| 5 | 1 | `VERIFIED_BRIDGE` | `track:S173` -> `track:S178` | `U-4` | `891/80` | `3/2` | `297/40` (`7.4250`) |
| 6 | 1 | `VERIFIED_BRIDGE` | `track:S175d` -> `track:S177` | `U-4` | `2727/250` | `3/2` | `909/125` (`7.2720`) |
| 7 | 1 | `VERIFIED_BRIDGE` | `portal:P212` -> `track:S174` | `U-4` | `4347/400` | `3/2` | `1449/200` (`7.2450`) |
| 8 | 1 | `VERIFIED_BRIDGE` | `track:S177` -> `tradition:T2_andean_amazonian_nonprose` | `U-3` | `53091/5600` | `3/2` | `17697/2800` (`6.3204`) |
| 9 | 2 | `VERIFIED_BRIDGE` | `track:S173` -> `track:S178` -> `track:S177` | `U-5` | `78952887/4400000` | `3/1` | `26317629/4400000` (`5.9813`) |
| 10 | 1 | `CANDIDATE_LEAD` | `track:S171` -> `portal:P215` | `U-4` | `3043/350` | `3/2` | `3043/525` (`5.7962`) |
| 11 | 1 | `VERIFIED_BRIDGE` | `track:S176` -> `heritage:03_mathematics/abu_abdallah_al_khwarizmi_al_katib_320_387h/mafatih_al_ulum` | `U-4` | `3417/400` | `3/2` | `1139/200` (`5.6950`) |
| 12 | 1 | `VERIFIED_BRIDGE` | `track:S176` -> `heritage:03_mathematics/abu_al_rayhan_al_biruni_362_440h/ifrad_al_maqal_amr_al_zilal` | `U-4` | `3417/400` | `3/2` | `1139/200` (`5.6950`) |
| 13 | 1 | `VERIFIED_BRIDGE` | `track:S176` -> `heritage:03_mathematics/abu_al_rayhan_al_biruni_362_440h/istikhraj_al_awtar` | `U-4` | `3417/400` | `3/2` | `1139/200` (`5.6950`) |
| 14 | 1 | `VERIFIED_BRIDGE` | `track:S176` -> `heritage:03_mathematics/abu_al_wafa_al_buzjani_328_388h/kitab_fima_yahtaju_ilayhi_al_sani_min_amal_al_handasa` | `U-4` | `3417/400` | `3/2` | `1139/200` (`5.6950`) |
| 15 | 1 | `VERIFIED_BRIDGE` | `track:S176` -> `heritage:03_mathematics/abu_al_wafa_al_buzjani_328_388h/ma_yahtaju_ilayhi_al_sani_min_amal_al_handasa` | `U-4` | `3417/400` | `3/2` | `1139/200` (`5.6950`) |

---

## 4. Law-5 Anti-Smuggling Quarantine Samples (Vocabulary-Only & Transitive Regime Blocks)

| Path Blocked | Rejection Code | Regime Conflicts |
|---|---|---|
| `portal:P212` -> `repo:Foundation-0/ramanujan` -> `track:S162` | `LAW5_TRANSITIVE_REGIME_CONTRADICTION` | infinite_mode_continuum_ccr, signed_biological_connectome |
| `portal:P212` -> `repo:Foundation-0/ramanujan` -> `track:S163` | `LAW5_TRANSITIVE_REGIME_CONTRADICTION` | finite_discrete_codebook, gpu_ptx_register_kernel, infinite_mode_continuum_ccr |
| `portal:P212` -> `repo:Foundation-0/ramanujan` -> `track:S164` | `LAW5_TRANSITIVE_REGIME_CONTRADICTION` | gpu_ptx_register_kernel |
| `track:S171` -> `portal:P215` -> `portal:P212` | `LAW5_TRANSITIVE_REGIME_CONTRADICTION` | gpu_ptx_register_kernel, infinite_mode_continuum_ccr |
| `track:S171` -> `portal:P215` -> `portal:P220` | `LAW5_TRANSITIVE_REGIME_CONTRADICTION` | terrestrial_finite_n |
| `track:S171` -> `portal:P219` -> `portal:P212` | `LAW5_TRANSITIVE_REGIME_CONTRADICTION` | gpu_ptx_register_kernel, infinite_mode_continuum_ccr |
| `track:S171` -> `portal:P219` -> `portal:P220` | `LAW5_TRANSITIVE_REGIME_CONTRADICTION` | terrestrial_finite_n |
| `track:S171` -> `pr:Foundation-0/math0#33` -> `portal:P213` | `LAW5_TRANSITIVE_REGIME_CONTRADICTION` | gpu_ptx_register_kernel, proof_assistant_type_kernel |
| `track:S171` -> `pr:Foundation-0/math0#33` -> `portal:P218` | `LAW5_TRANSITIVE_REGIME_CONTRADICTION` | gpu_ptx_register_kernel, proof_assistant_type_kernel |
| `track:S171` -> `pr:Foundation-0/math0#33` -> `portal:P220` | `LAW5_TRANSITIVE_REGIME_CONTRADICTION` | terrestrial_finite_n |
| `track:S171` -> `pr:Foundation-0/point-charges#23` -> `portal:P213` | `LAW5_TRANSITIVE_REGIME_CONTRADICTION` | gpu_ptx_register_kernel, proof_assistant_type_kernel |
| `track:S171` -> `pr:Foundation-0/point-charges#23` -> `portal:P218` | `LAW5_TRANSITIVE_REGIME_CONTRADICTION` | gpu_ptx_register_kernel, proof_assistant_type_kernel |
