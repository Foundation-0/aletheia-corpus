# Wave-22 Recursive Forward-Unlock Frontier (`SOP-22` / `CS-31`)

- **Schema:** `aletheia.sop22.forward_unlock_tree.v1`
- **Deterministic Payload SHA-256:** `d51236693b20aa917c43d91e3025acb2cebd132d4f944adac56537452d5a6f66`
- **Indexed Corpus Coupled Read-Only (`Track S178` + Wave-22 Winners):** `1045` `OPERATOR_CARD_V1` cards
- **Seeds Expanded (`17`):** `track:S168`, `track:S175d`, `track:S171`, `track:S172`, `track:S173`, `track:S174`, `track:S176`, `track:S177`, `track:S178`, `track:S179`, `track:S180c`, `track:S181`, `track:S182`, `track:S183b`, `track:S184`, `track:S184b`, `portal:P212`
- **Counts:** Depth-1=`126`, Depth-2 (`U-5`)=`497`, Total=`623` (`VERIFIED_BRIDGE=471`, `CANDIDATE_LEAD=152`, Law-5 Rejections=`40`)
- **`U-1..U-5` Class Coverage:** `U-1` (`COMPOSITIONAL_MULTIPLY`)=`623`, `U-2` (`PARAMETER_FREE_GENERALIZATION`)=`523`, `U-3` (`CROSSOVER_HORIZON_NSTAR`)=`511`, `U-4` (`DUAL_LOCK_KEY_UNLOCK`)=`598`, `U-5` (`RECURSIVE_DEPTH2_EXPANSION`)=`497`

---

## 1. Top Recursive Depth-2 Forward Unlocks (`U-5`, Ranked by Pure-`Q` Smith `EV/cost`)

| # | Law-4 Status | Recursive Chain (`S -> M -> D`) | Classes | Pillars | Smith `EV/cost` (`Q`) | S178 / SOP-16 Cross-Check | Falsifiable Stage-1 Kill Gate |
|---:|---|---|---|---|---:|---|---|
| 1 | `VERIFIED_BRIDGE` | `track:S173` -> `track:S178` -> `track:S177` | `U-5,U-1,U-2,U-3,U-4` | physical_engineering, verification_swarm | `26317629/4400000` (`5.9813`) | NEW_SOP22_DEPTH2_CHAIN / SOP-16: Banu Musa / Al-Jazari | KILL_IF(track:S173 -> track:S178 -> track:S177): KEY-S173-SAFEHALT fails to resolve LOCK-S178-DEPTH1-CLOSURE in regime 'empirical_eval_governance' or violates Law-5 / 3x -I parity under R5 tamper |
| 2 | `VERIFIED_BRIDGE` | `track:S178` -> `track:S177` -> `repo:Foundation-0/continuum` | `U-5,U-1,U-2,U-3,U-4` | pure_math_formal, verification_swarm | `12401019/2200000` (`5.6368`) | NEW_SOP22_DEPTH2_CHAIN / SOP-16: Banu Musa / Al-Jazari | KILL_IF(track:S178 -> track:S177 -> repo:Foundation-0/continuum): KEY-S178-CECH-INDEX fails to resolve LOCK-S177-ODELTA-INODE in regime 'distributed_split_evidence' or violates Law-5 / 3x -I parity under R5 tamper |
| 3 | `VERIFIED_BRIDGE` | `track:S168` -> `track:S178` -> `track:S177` | `U-5,U-1,U-2,U-3,U-4` | verification_swarm | `23617899/4400000` (`5.3677`) | NEW_SOP22_DEPTH2_CHAIN / SOP-16: Banu Musa / Al-Jazari | KILL_IF(track:S168 -> track:S178 -> track:S177): KEY-S168-TRUSTCORE-FASTMUTATE fails to resolve LOCK-S178-DEPTH1-CLOSURE in regime 'empirical_eval_governance' or violates Law-5 / 3x -I parity under R5 tamper |
| 4 | `VERIFIED_BRIDGE` | `track:S175d` -> `track:S177` -> `track:S178` | `U-5,U-1,U-2,U-3,U-4` | optimization_quantization, verification_swarm | `138591/27500` (`5.0397`) | NEW_SOP22_DEPTH2_CHAIN / SOP-16: Banu Musa / Al-Jazari | KILL_IF(track:S175d -> track:S177 -> track:S178): KEY-S177-SMITH-SAFEHALT fails to resolve LOCK-S175D-PASS1-POWER in regime 'empirical_eval_governance' or violates Law-5 / 3x -I parity under R5 tamper |
| 5 | `VERIFIED_BRIDGE` | `track:S180c` -> `track:S184` -> `track:S184b` | `U-5,U-1,U-2,U-3,U-4` | architecture_silicon | `216189/43750` (`4.9415`) | NEW_SOP22_DEPTH2_CHAIN / SOP-16: — | KILL_IF(track:S180c -> track:S184 -> track:S184b): KEY-S184-FORMB-NATIVE-SM86-STACK fails to resolve LOCK-S180C-CROSS-ARCH-LOOP-DECODE in regime 'hybrid_ram_vram_streaming' or violates Law-5 / 3x -I parity under R5 tamper |
| 6 | `VERIFIED_BRIDGE` | `track:S178` -> `track:S177` -> `portal:P214` | `U-5,U-1,U-2,U-3,U-4` | pure_math_formal, verification_swarm | `5210163/1100000` (`4.7365`) | NEW_SOP22_DEPTH2_CHAIN / SOP-16: Al-Kashi; Banu Musa / Al-Jazari | KILL_IF(track:S178 -> track:S177 -> portal:P214): KEY-S178-CECH-INDEX fails to resolve LOCK-S177-ODELTA-INODE in regime 'distributed_split_evidence' or violates Law-5 / 3x -I parity under R5 tamper |
| 7 | `VERIFIED_BRIDGE` | `track:S178` -> `track:S177` -> `tradition:T2_andean_amazonian_nonprose` | `U-5,U-1,U-2,U-3,U-4` | historical_heritage, verification_swarm | `36255033/7700000` (`4.7084`) | NEW_SOP22_DEPTH2_CHAIN / SOP-16: Banu Musa / Al-Jazari; T2 Andean Khipu Knotted-Cord Checksums & Amazonian Upano/Cas | KILL_IF(track:S178 -> track:S177 -> tradition:T2_andean_amazonian_nonprose): KEY-S178-CECH-INDEX fails to resolve LOCK-S177-ODELTA-INODE in regime 'distributed_split_evidence' or violates Law-5 / 3x -I parity under R5 tamper |
| 8 | `VERIFIED_BRIDGE` | `track:S177` -> `track:S178` -> `repo:Moissanite-Labs/silistack` | `U-5,U-1,U-2,U-3,U-4` | verification_swarm | `68796459/15400000` (`4.4673`) | NEW_SOP22_DEPTH2_CHAIN / SOP-16: Banu Musa / Al-Jazari | KILL_IF(track:S177 -> track:S178 -> repo:Moissanite-Labs/silistack): KEY-S178-CECH-INDEX fails to resolve LOCK-S177-ODELTA-INODE in regime 'distributed_split_evidence' or violates Law-5 / 3x -I parity under R5 tamper |
| 9 | `VERIFIED_BRIDGE` | `track:S184` -> `track:S184b` -> `track:S168` | `U-5,U-1,U-2,U-3,U-4` | architecture_silicon, verification_swarm | `13482/3125` (`4.3142`) | NEW_SOP22_DEPTH2_CHAIN / SOP-16: — | KILL_IF(track:S184 -> track:S184b -> track:S168): KEY-S184-FORMB-NATIVE-SM86-STACK fails to resolve LOCK-S184B-B1-CANONICAL-BW-FLOOR in regime 'gpu_warp_level_execution' or violates Law-5 / 3x -I parity under R5 tamper |
| 10 | `VERIFIED_BRIDGE` | `track:S183b` -> `track:S184` -> `track:S184b` | `U-5,U-1,U-3,U-4` | architecture_silicon | `13464/3125` (`4.3085`) | NEW_SOP22_DEPTH2_CHAIN / SOP-16: — | KILL_IF(track:S183b -> track:S184 -> track:S184b): KEY-S184-FORMB-NATIVE-SM86-STACK fails to resolve LOCK-S183B-LOOP-CONTROLLER-FORM-B in regime 'hybrid_ram_vram_streaming' or violates Law-5 / 3x -I parity under R5 tamper |

---

## 2. Per-Seed Wave-22 Unlock Horizon Summary

| Seed Card | Pillar | Status | D1 | D2 | Top Recursive/Direct Unlock Path | Top Smith `EV/cost` (`Q`) |
|---|---|---|---:|---:|---|---:|
| `track:S168` | `verification_swarm` | `VERIFIED_EXACT` | 8 | 32 | `track:S168` -> `track:S178` | `1257/200` (`6.2850`) |
| `track:S175d` | `optimization_quantization` | `VERIFIED_SAMPLED` | 8 | 32 | `track:S175d` -> `track:S177` | `909/125` (`7.2720`) |
| `track:S171` | `architecture_silicon` | `VERIFIED_SAMPLED` | 8 | 32 | `track:S171` -> `portal:P215` | `3043/525` (`5.7962`) |
| `track:S172` | `optimization_quantization` | `VERIFIED_SAMPLED` | 4 | 14 | `track:S172` -> `track:S165` | `2136/875` (`2.4411`) |
| `track:S173` | `physical_engineering` | `VERIFIED_EXACT` | 8 | 32 | `track:S173` -> `track:S178` | `297/40` (`7.4250`) |
| `track:S174` | `verification_swarm` | `VERIFIED_EXACT` | 8 | 32 | `track:S174` -> `portal:P214` | `1881/200` (`9.4050`) |
| `track:S176` | `pure_math_formal` | `VERIFIED_EXACT` | 8 | 32 | `track:S176` -> `heritage:03_mathematics/abu_abdallah_al_khwarizmi_al_katib_320_387h/mafatih_al_ulum` | `1139/200` (`5.6950`) |
| `track:S177` | `verification_swarm` | `VERIFIED_EXACT` | 8 | 32 | `track:S177` -> `track:S178` | `128889/11000` (`11.7172`) |
| `track:S178` | `verification_swarm` | `VERIFIED_EXACT` | 8 | 32 | `track:S178` -> `track:S177` | `128889/11000` (`11.7172`) |
| `track:S179` | `optimization_quantization` | `VERIFIED_SAMPLED` | 8 | 29 | `track:S179` -> `track:S181` | `293/25` (`11.7200`) |
| `track:S180c` | `architecture_silicon` | `VERIFIED_EXACT` | 8 | 32 | `track:S180c` -> `track:S184` | `5562/875` (`6.3566`) |
| `track:S181` | `pure_math_formal` | `VERIFIED_EXACT` | 2 | 8 | `track:S181` -> `track:S179` | `879/125` (`7.0320`) |
| `track:S182` | `optimization_quantization` | `VERIFIED_SAMPLED` | 8 | 32 | `track:S182` -> `track:S180c` | `5427/875` (`6.2023`) |
| `track:S183b` | `architecture_silicon` | `VERIFIED_SAMPLED` | 8 | 32 | `track:S183b` -> `track:S180c` | `5247/875` (`5.9966`) |
| `track:S184` | `architecture_silicon` | `VERIFIED_SAMPLED` | 8 | 32 | `track:S184` -> `track:S184b` | `984/125` (`7.8720`) |
| `track:S184b` | `architecture_silicon` | `VERIFIED_SAMPLED` | 8 | 32 | `track:S184b` -> `track:S184` | `984/125` (`7.8720`) |
| `portal:P212` | `physical_engineering` | `OBSTRUCTION_CS06` | 8 | 30 | `portal:P212` -> `track:S174` | `1449/200` (`7.2450`) |

---

## 3. Top Global Depth-1 + Depth-2 Queue (`Smith EV/cost` Priority)

| # | Depth | Law-4 Status | Unlock Path | Primary | EV (`Q`) | Cost (`Q`) | Smith `EV/cost` (`Q`) |
|---:|---:|---|---|---|---|---|---|
| 1 | 1 | `VERIFIED_BRIDGE` | `track:S179` -> `track:S181` | `U-4` | `879/50` | `3/2` | `293/25` (`11.7200`) |
| 2 | 1 | `VERIFIED_BRIDGE` | `track:S177` -> `track:S178` | `U-4` | `386667/22000` | `3/2` | `128889/11000` (`11.7172`) |
| 3 | 1 | `VERIFIED_BRIDGE` | `track:S178` -> `track:S177` | `U-4` | `386667/22000` | `3/2` | `128889/11000` (`11.7172`) |
| 4 | 1 | `VERIFIED_BRIDGE` | `track:S174` -> `portal:P214` | `U-4` | `5643/400` | `3/2` | `1881/200` (`9.4050`) |
| 5 | 1 | `VERIFIED_BRIDGE` | `track:S177` -> `repo:Foundation-0/continuum` | `U-4` | `24057/2000` | `3/2` | `8019/1000` (`8.0190`) |
| 6 | 1 | `VERIFIED_BRIDGE` | `track:S184` -> `track:S184b` | `U-4` | `492/25` | `5/2` | `984/125` (`7.8720`) |
| 7 | 1 | `VERIFIED_BRIDGE` | `track:S184b` -> `track:S184` | `U-4` | `492/25` | `5/2` | `984/125` (`7.8720`) |
| 8 | 1 | `VERIFIED_BRIDGE` | `track:S173` -> `track:S178` | `U-4` | `891/80` | `3/2` | `297/40` (`7.4250`) |
| 9 | 1 | `VERIFIED_BRIDGE` | `track:S175d` -> `track:S177` | `U-4` | `2727/250` | `3/2` | `909/125` (`7.2720`) |
| 10 | 1 | `VERIFIED_BRIDGE` | `portal:P212` -> `track:S174` | `U-4` | `4347/400` | `3/2` | `1449/200` (`7.2450`) |
| 11 | 1 | `VERIFIED_BRIDGE` | `track:S181` -> `track:S179` | `U-4` | `879/50` | `5/2` | `879/125` (`7.0320`) |
| 12 | 1 | `VERIFIED_BRIDGE` | `track:S180c` -> `track:S184` | `U-4` | `2781/175` | `5/2` | `5562/875` (`6.3566`) |
| 13 | 1 | `VERIFIED_BRIDGE` | `track:S180c` -> `track:S184b` | `U-4` | `2781/175` | `5/2` | `5562/875` (`6.3566`) |
| 14 | 1 | `VERIFIED_BRIDGE` | `track:S184` -> `track:S180c` | `U-4` | `2781/175` | `5/2` | `5562/875` (`6.3566`) |
| 15 | 1 | `VERIFIED_BRIDGE` | `track:S184b` -> `track:S180c` | `U-4` | `2781/175` | `5/2` | `5562/875` (`6.3566`) |

---

## 4. Law-5 Anti-Smuggling Quarantine Samples (Vocabulary-Only & Transitive Regime Blocks)

| Path Blocked | Rejection Code | Regime Conflicts |
|---|---|---|
| `track:S171` -> `portal:P215` -> `portal:P212` | `LAW5_TRANSITIVE_REGIME_CONTRADICTION` | gpu_ptx_register_kernel, infinite_mode_continuum_ccr |
| `track:S171` -> `portal:P215` -> `portal:P220` | `LAW5_TRANSITIVE_REGIME_CONTRADICTION` | terrestrial_finite_n |
| `track:S171` -> `portal:P219` -> `portal:P212` | `LAW5_TRANSITIVE_REGIME_CONTRADICTION` | gpu_ptx_register_kernel, infinite_mode_continuum_ccr |
| `track:S171` -> `portal:P219` -> `portal:P220` | `LAW5_TRANSITIVE_REGIME_CONTRADICTION` | terrestrial_finite_n |
| `track:S171` -> `pr:Foundation-0/point-charges#23` -> `portal:P213` | `LAW5_TRANSITIVE_REGIME_CONTRADICTION` | gpu_ptx_register_kernel, proof_assistant_type_kernel |
| `track:S171` -> `pr:Foundation-0/point-charges#23` -> `portal:P218` | `LAW5_TRANSITIVE_REGIME_CONTRADICTION` | gpu_ptx_register_kernel, proof_assistant_type_kernel |
| `track:S171` -> `pr:Foundation-0/point-charges#23` -> `portal:P220` | `LAW5_TRANSITIVE_REGIME_CONTRADICTION` | terrestrial_finite_n |
| `track:S171` -> `repo:Foundation-0/hawking` -> `portal:P212` | `LAW5_TRANSITIVE_REGIME_CONTRADICTION` | gpu_ptx_register_kernel, infinite_mode_continuum_ccr |
| `track:S171` -> `repo:Foundation-0/hawking` -> `portal:P213` | `LAW5_TRANSITIVE_REGIME_CONTRADICTION` | gpu_ptx_register_kernel, proof_assistant_type_kernel |
| `track:S171` -> `repo:Foundation-0/hawking` -> `portal:P218` | `LAW5_TRANSITIVE_REGIME_CONTRADICTION` | gpu_ptx_register_kernel, proof_assistant_type_kernel |
| `track:S171` -> `repo:Foundation-0/hawking` -> `portal:P220` | `LAW5_TRANSITIVE_REGIME_CONTRADICTION` | terrestrial_finite_n |
| `track:S171` -> `repo:Foundation-0/quantum` -> `portal:P212` | `LAW5_TRANSITIVE_REGIME_CONTRADICTION` | gpu_ptx_register_kernel, infinite_mode_continuum_ccr |

---

## 5. Pass 89 `SOP-22` `U-1` Compositional Unlock Delta (`Track S190` `ActGram-EF` $\times$ `Sloane Had.16.3` $\to$ `Track S193` `Gemma-4-E4B-it` & `SiliQwen V2`)

- **Structural Discovery Feeding `U-1` (`Track S190` / `EXP-Q88b`, `STAGE1_VERDICT.json` `65f0ed3e...`):** While rank-8 cellular ES (`KG-S190-A`) and cellular-vs-random cluster gain (`+0.0370 dB < +0.10 dB`, `KG-S190-B`) were honestly `KILL_FALSIFIED`, `Track S190` proved an exact `N1` partition-invariance law: **Activation-Gram Error Feedback (`ActGram-EF`)** captures **`+4.5074 dB` (`~+4.51 dB`) Random-Block EF / `+4.5444 dB` Gram-EF** Output SQNR over best contiguous `4.0 bpw A_16` (`19.6200 dB`, zero extra runtime bits/FLOPs), slashing `Qwen2.5-1.5B` live `WT2 NLL 2.84830 -> 2.70170` (`PPL 17.258 -> 14.905`, `-0.1466 nats`) and lifting `Gemma-4-E2B-it` mean Output SQNR by `+5.24..+5.30 dB` (`20.4289 -> 25.6559..25.7244 dB`) regardless of block permutation.
- **Compositional `U-1` Operator (`Sloane Had.16.3` $\circ$ Zero-Permutation `ActGram-EF`):** Composing `Track S184`/`S192` minimax `Sloane Had.16.3` (`-3/7` vs `-1/3` worst-case subset margin, `2,048` `[16,11,4]` SECDED codewords) with zero-permutation `ActGram-EF` offline rounding eliminates permutation metadata overhead while retaining both worst-case outlier smoothing and activation-weighted quantization cancellation.

| Queue / Target | `SOP-22` Chain (`U-1..U-4`) | Smith `EV/cost` (`Q`) | Primary Operators & Bounds | Falsifiable Stage-1 Kill Gate (`EXP-Q90`) |
|---|---|---|---|---|
| **`Track S193` (`Gemma-4-E4B-it`, `EXP-Q90`)** | `track:S190` (`ActGram-EF`) $\times$ `track:S184` (`Form B 0 B-KV`) $\to$ `track:S184-Gemma4-E4B-it` (`Track S193`) | `19/5` (`3.8000`) | `Sloane Had.16.3` + zero-perm `ActGram-EF` + `S184` `0 B`-KV sanctuary loop (`~4.5 GiB` VRAM, `<= 48`-reg `0 B`-spill `sm_86`) | `KILL_IF(Track S193)`: held-out `Output SQNR` gain `< +3.5 dB` vs contiguous `Block-H4` at matched `4.0/4.5 bpw`, `WT2` regresses vs `Block-H4`, `VRAM > 6.5 GiB` @ `128K`, or `SECDED > 0` |
| **`SiliQwen V2` (`EXP-Q90`)** | `track:S190` (`ActGram-EF`) $\times$ `portal:P232` (`Had.16.3`) $\to$ `repo:Moissanite-Labs/siliqwen` (`SiliQwen V2`) | `4/1` (`4.0000`) | `Sloane Had.16.3` + zero-perm `ActGram-EF` (`Qwen2.5-1.5B WT2 2.84830 -> 2.70170` baseline) + `L0/L27 MXFP8` + `L0..9` hoist | `KILL_IF(SiliQwen V2)`: fails to hold `>= +3.5 dB` Output SQNR or `<= 2.71` `WT2 NLL` at `4.0 bpw` (or beats `V1` on `4.5 bpw` parity/NLL) with `0` SECDED & `0 B` backprop |

