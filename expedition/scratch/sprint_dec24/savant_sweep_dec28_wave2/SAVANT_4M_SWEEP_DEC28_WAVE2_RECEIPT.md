# SAVANT 4M SWEEP DEC28 WAVE 2 RECEIPT — LPI-348 Retroactive Convergence Sweep

Window swept: `2026-12-28T01:41Z -> 2026-12-28T18:00Z`. Read-only sweep; no source artifact was modified. Live state and file state observed `2026-12-28T18:04Z–18:12Z`. All paths relative to `[REDACTED_SECRET:unix_home_path]/Projects/expedition`.

## 0. Executive Summary Table

| # | Operator / Artifact | Hard result (exact) | Decisive number | Next action |
|---|---|---|---|---|
| 1 | **Play 1 — LIVE** `ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4` @ `38d42c50c71f` + `Moissanite-Labs/kernels#78` @ `0870bb1c` | v4-Turbo byte-identical to v4 reference; Suffix-PLD lossless; blinded audit PASS (R1=0, R2=0, R3=2 runbook) | `0.0` max logit diff over `33,554,432` logits; `256/256` IDs; `104/105` proposals; `36.885 tok/s / 0.5401 tok/J` benchmark (Suffix-PLD `59.458 / 0.7823`); HF `private=False`, 63 siblings; PR OPEN CLEAN, 25/25 CI | Done; keep release frozen |
| 2 | **Play 3 — LIVE** `weft-loom#87` @ `f3e3e3f7` + `orda-aska` M1 Max issue `weft-loom#88` | Honest preregistered scorecard **5 PASS / 2 PARTIAL / 1 KILLED**; D solves hard multi-hop where B fails; graph adds 0 MiB VRAM | D `32/32` hard vs A/B `9/32` (lexical `7/32`); D/B mixed `0.899326` tok/s, `0.899774` tok/J; null gap `97.1875 pp`; RNE alphabet `202/202` KILLED yet serial `0/258,560` mismatches | Answer `weft-loom#88` items 1–5; M1 Max ping-pong |
| 3 | **Play 2 FMM `⟨4,4,4⟩` `R=48` rigidity** (`math0#438` @ `d1d6bd64`) | At most `32` of 48 terms integral under all `GL_4(ℚ)^3 × (ℚ^*)^48`; equality iff set A | 256 fractional six-matrix traces `= 1/2`; `(8,16)`-biregular conflict graph; `k` B-terms integral ⇒ `≥2k` A-terms fractional; audit remediated after R1=1 | Pure-math Lean formalization in flight |
| 4 | **Play 2 `T_core` rank jump** (NEW BREAKTHROUGH) | `R_{ℤ[1/2]}(T_core) ≤ 16 < 17 = R_{𝔽_2}(T_core) = R_ℤ(T_core)`; fixed 32 integral terms ⇒ min integer length `49` | SNF `(1^8,0^8)`; 255 F2 contractions; `357` orbits / `68,040` factorisations; integer witness `data/integer17.txt` (max coeff `2`); 512 core / 4,096 ambient entries agree | Finish blinded audit; Lean formalization |
| 5 | **Play 2 Sharp Lubell** (186-thm `Init`-only Lean 4.37.1) | Conjecture 1.5 proved; stronger `lubell_gt_one_iff` complete; `0 sorryAx`, `0 Classical.choice` | 17 modules; `41` axiom-free, `26` `[propext]`, `116` `[propext, Quot.sound]`, `3` `[Quot.sound]`; `second_value = 1+1/C(n,3)` for `n≥6`; `whole_lattice = 3+1/C(n,2)`; n=6: `7,977,308` legal families, `50` above 1; 3 prior public written proofs of the max exist | Scope FC PR #12705 to rigidity/second value/complete Lean; need Google CLA + Palomar |
| 6 | **Play 2 qLDPC** (`P=127`, `[[1270,254]]`) | Exact exclusion through weight 24; upper bound 32; `kd²/n ∈ [125, 204.8]` | `6,019,124,458` Z + `6,117,625,409` X B&B nodes; weight-32 witness spans 9 blocks, rank `508→509`; giant HGP `225`/`186.56` shown extensive; `k_LP = 2K` held `142/142`; all `n≤1600` LP quotients `≤47.0` | P=127 exclusion through 27 (needs `d≥28`, cost `10²–10⁴` CPU-h) |
| 7 | **Play 2 EIM-1 cert** (`opus56_eim1_cert_math0`) | 661 theorems, `0 sorry`, `0 Classical.choice`; all 39 missing items certified except 3 (E24, E35, E69) | 29 modules; `lake build --wfail` RC=0 (63 jobs); `leanchecker --fresh` RC=0 all 30 targets; Python 24 checks, 50/50 mutants; `260 []` / `352 [propext]` / `49 [propext, Quot.sound]` | Blinded audit just launched (`BRIEF_FLASH_AUDIT_PLAY2_EIM1.md`, 12:11); then math0 PR |
| 8 | **In-flight at cutoff** | `fmm_rigidity_lean`: 12 modules, 2,368 lines, first build **FAILED** at 12:09 (Bipartite.lean:82, Matrix.lean:21, Rational.lean:32–245); audit verdict files for tcore/qldpc/lubell absent (90-byte logs only) | `fmm_rigidity_lean/work/build1.log` SHA `f6770636…`; `Eim1Cert` package sealed 39/39, report SHA `b8019ac8…` | Repair 3 Lean modules; wait for audits |
| 9 | **Portals / 3rd-party** (`LPI-413`–`LPI-416`) | 4 live third-party contributions posted; OEIS A380592 `n(9)`, `n(10)` verified and `n(11)`, `n(12)` computed; `aurel` 19 KiB INT8 PDE AI; Riemann-8K SFT pipeline | `aurel` 51.20% CI `[50.051%, 52.349%]` over 2,000 games; `Riemann-8K` 8,058 demos / 4,782 exercises / 4,139 theorems; A380592 `a(11)=16892685077134956432626821285067206614729` | Continue 3P wave; verify `aurel` / `Riemann-8K` licenses before reuse |
| 10 | **Convergence verdicts** | C1 PARTIAL (2-adic rank jump exact; Ozaki/LUT4-residual-bit-plane identity **rejected**); C2–C7 accepted at bare-operator level; 3 analogies rejected; 4 tangential (SOP-28) transfers | See §§2–5 | Execute S1–S5 below |

---

## 1. Coverage Ledger (`T^0` Files Read + SHA-256)

### 1.1 Primary files read (SHA-256 computed in this sweep)

Path note: `scratch/sprint_dec24/play1_dory_hf_kernels/` does not exist; the Play 1 release artifacts live under `scratch/sprint_dec24/play1_dory_v4_turbo_release/`. The Play 3 directory is `scratch/sprint_dec24/play3_unified_arch/`.

| File | Content | SHA-256 |
|---|---|---|
| `scratch/sprint_dec24/play1_dory_v4_turbo_release/ASTRA_PLAY1_REPORT.md` | Play 1 release verification, benchmark table | `c3612c6d4f0cbef3f34e94dc866eb687353622ab3d1a187431dfeb4e1bc4dfd3` |
| `scratch/sprint_dec24/play1_dory_v4_turbo_release/BLINDED_AUDIT_PLAY1.md` | Blinded 7-gate audit, PASS | `fbc176b1c1569e57c514a25a19c8d4df84ee3e751632a64cdc456dbe1367a8e1` |
| `scratch/sprint_dec24/play1_dory_v4_turbo_release/NANO_PUBLISH_PLAY1_RECEIPT.md` | HF + kernels#78 live receipts | `f8dba6b4bcf6235f39b3eadd5fe399c6ded4e6d22df0aad0c548800ed9c4604d` |
| `scratch/sprint_dec24/play1_dory_v4_turbo_release/FLASH_PLAY1_CLOSE_SYNC_RECEIPT.md` | Ledger close, verified live SHAs | `8ac436a350d98009609d4b86190fcdff856cb4fe4ccaac7eb4083487cef5d2f6` |
| `scratch/sprint_dec24/play1_dory_v4_turbo_release/PR_BODY.md` | Public PR body | `0d4592f28a45d984b9df1f0bee7a0f262ffdd600adeb94c43bf50de8b2a7f290` |
| `scratch/sprint_dec24/play1_dory_v4_turbo_release/evidence/smoke.json` | Primary smoke/logit parity data | `fccde27a5a002f19ee15a9934cf6d044f9923e806e4e8c7a13377f77fdb72a39` |
| `scratch/sprint_dec24/play1_dory_v4_turbo_release/evidence/checks.json` | 25/25 CI+CodeQL records | `41755705e66db44dbd12180e5fb5cba7b31f432d78a1548b3fb18141d0d5d4bd` |
| `scratch/sprint_dec24/play1_dory_v4_turbo_release/evidence/models.json` | Live HF listing (76 models) | `b00d88013dc265957afeb77cb8dbd06586f49e6a04d1e24876abbf676c0558da` |
| `scratch/sprint_dec24/play1_dory_v4_turbo_release/github_engine_pkg/README.md` | Engine docs | `0667462c1191680bdcd61a0120db7e12893a7afa521ed0654e86a2bcf67949e6` |
| `scratch/sprint_dec24/play1_dory_v4_turbo_release/github_engine_pkg/v4_turbo/chunk_lut4_gemv.cu` | LUT-4 CUDA kernel | `968c2ef882021a11868e8d509cc05cfa51322423c2d9d02141901886830ffebe` |
| `scratch/sprint_dec24/play1_dory_v4_turbo_release/github_engine_pkg/v4_turbo/project.cu` | Projection kernel | `2269dcc6219fa01edd747e811a470491912089dd920356177b764b7eae456d8c` |
| `scratch/sprint_dec24/play1_dory_v4_turbo_release/github_engine_pkg/v4_turbo/v4_turbo_lut4.cu` | Input-rotation kernel | `6aac9e3208ecee10f485d78200600dd498a58dcbf4a3a039275f2bd93c19798a` |
| `scratch/sprint_dec24/play1_dory_v4_turbo_release/github_engine_pkg/v4_turbo/native.py` | Native wrapper | `93e0a280daa2d1518911e677727bef24f681712604d148e8b2f689fad57e7243` |
| `scratch/sprint_dec24/play1_dory_v4_turbo_release/github_engine_pkg/v4_turbo/decode.py` | Decode loop, suffix-PLD | `0fc7beedc3e4b5b8e2e6792d91fbca48187d3f29469daeb445479fb44041d71c` |
| `scratch/sprint_dec24/play3_unified_arch/ASTRA_PLAY3_REPORT.md` | Play 3 report | `f775b4e3eb35f9f10ea47bc3eb23fb362143cba694bb76fa1c4798bbe52dc7e4` |
| `scratch/sprint_dec24/play3_unified_arch/NANO_SHIP_PLAY3_RECEIPT.md` | weft-loom#87 + #88 ship receipt | `005dec9c541e6117e46203fd50c86afa95ea5622f93db8d6e7a5568e61d6fe31` |
| `scratch/sprint_dec24/play3_unified_arch/BLINDED_AUDIT_PLAY3.md` | Blinded 7-gate audit, PASS | `8fac5e136ecb25d780426bc0c4833edda6fbc7e3a05df7aba3aca29c0bceacfc` |
| `scratch/sprint_dec24/play3_unified_arch/SOP27_WHY_PEEL_PLAY3_UNIFIED_ARCH.md` | Play 3 why-peel | `416c7ae0b23131f097f23a4a682c11b712c4b19777da2f6af06f2f79d3cf79d1` |
| `scratch/sprint_dec24/play3_unified_arch/PLAY3_ORDA_ASKA_HARVEST.md` | Harvest of orda-aska PRs | `a5f20924202f8a2ac4e9294cc41e5f1089235c9547c5bce5999d842e717f98e0` |
| `scratch/sprint_dec24/play3_unified_arch/FLASH_PLAY3_CLOSE_SYNC_RECEIPT.md` | Play 3 close sync | `bfde1a3f97f0f99acee27e29b5c6be8014c17290c51e9682566b12d43e28fc00` |
| `scratch/sprint_dec24/play3_unified_arch/deliverable/RESULTS.md` | Play 3 measured results | `7b176f41e78b71e8b9d1fbec06174ceab14debead45400d2847929c93e1856dd` |
| `scratch/sprint_dec24/play3_unified_arch/deliverable/M1_MAX_CONVERGENCE_DIRECTIVE.md` | 5 M1 Max items for orda-aska | `2d915f76b0259498c8230edc6428cbfc53e94535a614510007c83fe86cdd3560` |
| `scratch/sprint_dec24/play3_unified_arch/deliverable/results/scorecard.json` | Raw scorecard | `9ac5a2d15a64897330bcc52a774cbe9166faa2447673f3e3e9b459ce5895dfa5` |
| `scratch/sprint_dec24/play3_unified_arch/deliverable/results/alphabet.json` | RNE alphabet census | `294db0b352071b8d180e9ebd194111f90137d93a827f418adadc98326d41f850` |
| `scratch/sprint_dec24/play3_unified_arch/deliverable/results/serial.json` | Serial FP32 replay | `6cc7673764c6b91785280558648cd69fa1d868ff45eaf970b9b9b688dd2569f8` |
| `scratch/sprint_dec24/play3_unified_arch/PR_BODY.md` | Public PR body | `07b2d388c2e3352502edcb21fc6884bda36f3ad95974270880b95f8324feaac5` |
| `scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/ASTRA_PLAY2_FMM_REPORT.md` | FMM ternary/rigidity report | `b1bec2df92514ab86cd422e9b5e258c1d67881c9f4ca417b03bd7daf84394922` |
| `scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/NANO_SHIP_PLAY2_FMM_RECEIPT.md` | math0#438 ship receipt | `c3713fbd709c51c65b2e3a8b58280cb82d660a4401cc4c67645684c27ad19900` |
| `scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/SOP27_WHY_PEEL_PLAY2_FMM.md` | FMM why-peel (trace invariants) | `3aac0cc2ca8d5a2c5ff1eb1ab92f46df41b9382911430221a1a8bc8167830586` |
| `scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/BLINDED_AUDIT_PLAY2_FMM.md` | Blinded audit, **FAIL R1=1** (prose.log leak) | `0dbf1e822787d8e4b471f1e215c038d200600f340720584d6f1e2a050286d3a5` |
| `scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/deliverable/RESULTS.md` | Exact rigidity proof and searches | `90b076eb1a42e74e823e7c7be63a0eee3b0cf3bd84f035110863a0eb17d23897` |
| `scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/deliverable/SHA256SUMS` | 85 entries | `ac3afd5ceef583e74631c52906dd7268edce00f16d06c480aa246ffc9540971e` |
| `scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/deliverable/results/rigidity.jsonl` | 256 fractional trace certificate | `47b062b7bd28155e2a40ff11fe262b18f25338c4239155645ae1e789bbc93ade` |
| `scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/deliverable/schemes/q444.json` | ⟨4,4,4⟩ R=48 scheme | `feb1a1d08fed6597358ffe66e7966ddbb8efe50c1b73cf5ec6fbff85e701a12e` |
| `scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/deliverable/src/verify.py` | Independent verifier | `32d38397b2f2157ad529ba18920496241a20cca35d3a0af25ac7ab174b4055e1` |
| `scratch/sprint_dec24/play2_open_frontier/fmm_tcore_attack/ASTRA_PLAY2_TCORE_REPORT.md` | T_core exact rank report | `f3531857ca980144ca65837b4e4888c863e6e153b04d89996169c8ba5d23213d` |
| `scratch/sprint_dec24/play2_open_frontier/fmm_tcore_attack/deliverable/RESULTS.md` | Full proof + certificates | `77a527c0fe91834223d98eab2cfdee26fb394828c6df413444af26d0a4b3c975` |
| `scratch/sprint_dec24/play2_open_frontier/fmm_tcore_attack/deliverable/README.md` | Package usage | `c4548560dae9fb721b45521f413a6174350fa5cbff0b44bc45a7570e57b1a5e8` |
| `scratch/sprint_dec24/play2_open_frontier/fmm_tcore_attack/deliverable/SHA256SUMS` | Package manifest | `ddb0fba93c0585e4e9d587e53cce6227e097ca5121482ed9f411dda94221aa2f` |
| `scratch/sprint_dec24/play2_open_frontier/fmm_tcore_attack/deliverable/data/integer17.txt` | 17-product integer witness | `4c35b8ae50f98066d678b3814389379d316e489d02d5b097183eca886c865787` |
| `scratch/sprint_dec24/play2_open_frontier/fmm_tcore_attack/deliverable/data/core.json` | 8×8×8 core T_core | `85ebe4c41d1409fde400b3988e46e8fc65fa95e8ec2fa90dac57767feeb7b41f` |
| `scratch/sprint_dec24/play2_open_frontier/fmm_tcore_attack/deliverable/data/structure.json` | Selectors, embeddings, minors | `f5a9824e3dade1a7cc184209d0aba84188acfa7b1c166b7ab9a3a03a173d7a84` |
| `scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures/OPUS56_PLAY2_CONJECTURES_REPORT.md` | Lubell report | `a94e3bda0dcb0775f0d9ddb37ac126cfe0380b96f261533c24418ad3ac04d439` |
| `scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures/deliverable/README.md` | Public README | `2c43fdf71e3aeffb847c227410f7d2b96654e00ab70827050d058de810921884` |
| `scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures/deliverable/PR_BODY.md` | Public PR body | `09ca0860d3c514fc8641a669f3216615a0d0c169542f3b6cd00d46ba53214123` |
| `scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures/deliverable/axiom_audit.txt` | 186 theorem axiom audit | `ffb38ee9ea643e2c27573306e22b9fd8942a54d1616ad33807c30623fed79ac4` |
| `scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures/deliverable/leanchecker_receipt.txt` | 17 modules leanchecker RC=0 | `6fcba52fe4c01b8204b5ad55ac6be96e04d5bf61d0c865dabb5c7bab4167abd7` |
| `scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures/deliverable/verifier_receipt.txt` | Python verifier output | `fec8f0800b8478c2e315aa6dbe35cb6e210bc2ccd82ac8e62642c47744a7de70` |
| `scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures/deliverable/SHA256SUMS` | Package manifest (29 entries) | `8c285f85e20467d9eec33c06c8f3c0b7943a5447675b73594f9095a2910093bf` |
| `scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures/deliverable/src/verify_independent.py` | Zero-shared-code verifier | `689a2f4fe97563228ed3bc8c6dda14cac0c1e5e0e5b99e616847490cfbb39ee3` |
| `scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures/held_candidate/Bridge.lean` | FC statement bridge (Lean 4.36.0 + Mathlib) | `77ecd55d0a85c182ff6f906f4fc57b4cd8d9a10854dfefa89a4416963ee958ce` |
| `scratch/sprint_dec24/play2_open_frontier/qldpc_break150/ASTRA_PLAY2_QLDPC_REPORT.md` | qLDPC report | `a152c0683e551aa2e933913abf96179e40ff9dccdb290cb7058da5a77877e2f7` |
| `scratch/sprint_dec24/play2_open_frontier/qldpc_break150/SOP27_WHY_PEEL_PLAY2_QLDPC.md` | qLDPC why-peel (extensive-metric T1–T4, k_LP=2K) | `9c437a81cc4ca8d73d4e7f096627d598b5748bde9ab3557f966d834130caef0a` |
| `scratch/sprint_dec24/play2_open_frontier/qldpc_break150/deliverable/README.md` | Package docs | `d592462b6fa36ffe05a00c62b3821103019bd8a86ce5a6519bdcc020594a3db6` |
| `scratch/sprint_dec24/play2_open_frontier/qldpc_break150/deliverable/RESULTS.md` | Distances, proof, exclusion | `b0e3d3a9661e5446a0a598aff549355f898bc33f974874e02821e91cfb2af694` |
| `scratch/sprint_dec24/play2_open_frontier/qldpc_break150/deliverable/codes/p127.json` | P=127 code data | `058e3cd8d29f01c9cf6005307f1fc92d726f3fa7eda076e3fc6eb305a28ea2f4` |
| `scratch/sprint_dec24/play2_open_frontier/qldpc_break150/whypeel_probes/lp_probe_results.jsonl` | 166 LP/HGP instances | `930bc2c27d02a6ff53102bafa76ea1b2271792d1f155161c3cb0302c221b7acf` |
| `scratch/sprint_dec24/play2_open_frontier/opus56_eim1_cert_math0/OPUS56_PLAY2_EIM1_REPORT.md` | EIM-1 certification report | `b8019ac876288f1c11db091374f3c0e30543e1fd3b6d0b7b6beb491e528d7c14` |
| `scratch/sprint_dec24/play2_open_frontier/opus56_eim1_cert_math0/deliverable/README.md` | Public README | `3ba8d9b1b21b7f8ea68cd76a53a3f08150540f24280bc9de3f8c66cb69b5a5ca` |
| `scratch/sprint_dec24/play2_open_frontier/opus56_eim1_cert_math0/deliverable/PR_BODY.md` | Public PR body | `d2d47b86e9063b4d10fdb687cba589671d0dcea76ba707c1a61b9ac1881308e1` |
| `scratch/sprint_dec24/play2_open_frontier/opus56_eim1_cert_math0/deliverable/axiom_audit.txt` | 661 theorem axiom audit | `0b598a6e53d6c620248baeb916e68a69227c0eebcee510e646b155deb594a6a9` |
| `scratch/sprint_dec24/play2_open_frontier/opus56_eim1_cert_math0/deliverable/verify/verify_eim1.py` | Zero-shared-code EIM-1 verifier | `7c68604c3b55b62999308ac6cc0af020ae40adabc4d83ea76963a5f1a9cdeead` |
| `scratch/sprint_dec24/play2_open_frontier/opus56_eim1_cert_math0/deliverable/lean/Eim1Cert/Trees.lean` | Matrix-tree policy count (Q3) | `55d80905907f87915af17aac846a156b98fcab429dbf0998c50c0e287eda1e1b` |
| `scratch/sprint_dec24/play2_open_frontier/opus56_eim1_cert_math0/deliverable/lean/Eim1Cert/Lift.lean` | Least displacement `(h−d)_+` (Q4) | `337e8711604e31600ed71ebd0d0e0dafeab3a3df74278abd34d6727b12075fa8` |
| `scratch/sprint_dec24/play2_open_frontier/opus56_eim1_cert_math0/deliverable/lean/Eim1Cert/Marionettes.lean` | `306/20/10/4`, `8+z` (Q9) | `80d363a06afb6753241b9e3d978a3f438c1e07d7401ff0d556d4432bb7e942b0` |
| `scratch/sprint_dec24/play2_open_frontier/opus56_eim1_cert_math0/deliverable/lean/Eim1Cert/Orders.lean` | `2^f` orders (Q3) | `4afeb08b7338384565c4af6b59ca1169331e0c20e62d5b26d5952fb1b0d6e355` |
| `scratch/sprint_dec24/play2_open_frontier/opus56_eim1_cert_math0/deliverable/SHA256SUMS` | Package manifest (39 entries) | `5fc123daf70baf80a43c6b57326f6eb0f927df7dadb7d52c47a884abdcd52ace` |
| `scratch/sprint_dec24/play2_open_frontier/fmm_rigidity_lean/work/build1.log` | First FmmRigidity build, FAILED | `f677063609c2cfedcbfe80ef3add9841f392cbc7dc58ada2210f720282263c4b` |
| `scratch/sprint_dec24/play2_open_frontier/fmm_rigidity_lean/BRIEF_OPUS56_PLAY2_FMM_LEAN_RESUME.md` | Resume brief | `c5ddd086ebd33a54bae20128e4181a511de98135876d9aa4867bad755047a851` |
| `scratch/sprint_dec24/portals_dec28/PORTALS_DEC28_EXCAVATION.md` | Dec-28 portal excavation | `79b096a4acb2df82c951f6ed193ed01a1c4a0b704b9eaa2865b703583390b7c4` |
| `scratch/sprint_dec24/portals_dec28/third_party_staged/NANO_SHIP_3P_WAVE1_RECEIPT.md` | 4 live 3P contributions | `35593a6a4f8454fe1342b7efa9e897895d155d014b4054a76f876d398deef33e` |
| `scratch/sprint_dec24/portals_dec28/third_party_staged/BLINDED_3P_PREP_REPORT.md` | 3P prep verification | `c10271691dada37b754be99721dc6a06c70cee3d89287152eab26d7cc480e0b7` |
| `scratch/sprint_dec24/portals_dec28/oeis_a380592/ASTRA_A380592_REPORT.md` | OEIS A380592 report | `3624de505877df8118015461e676627106b0d328cf7892f828c5e6d954d8bf88` |
| `scratch/sprint_dec24/portals_dec28/oeis_a380592/deliverable/README.md` | Package docs | `c7cc364cb65ab8a1fb4ff4b121ccab92947ac29c8127271dee9e6385b04d6ff3` |
| `scratch/sprint_dec24/portals_dec28/oeis_a380592/deliverable/RESULTS.md` | Counts, algorithms, congruence | `8fb53de6a3a4e12e7668d4dae211d5332468ff62644e03a3f5435ed38c168a48` |
| `scratch/sprint_dec24/portals_dec28/oeis_a380592/deliverable/BOUND.md` | Growth bound | `1f25a4f205155c390c09c1b570a9999a03fb6910a38dbca52fabf9a215f0c622` |
| `scratch/sprint_dec24/portals_dec28/oeis_a380592/deliverable/src/Blocks.lean` | Lean structural lemma | `7e5bddf67372e757aff89dedb17df575794f066ab29c7fcf285d5e01a7146cd7` |
| `scratch/sprint_dec24/portals_dec28/oeis_a380592/deliverable/SHA256SUMS` | Package manifest | `6acec72000c029e4999739727b8f24cbbafdac545e087926fb2b15f4548deb8c` |
| `scratch/sprint_dec24/portals_dec28/interpose_receipts/readme_WissiW_aurel.md` | aurel README T0 | `d5a6de9bdb10bef8d029f1ea40bc882d5ef68ae37dfc2434e79e188ec297f325` |
| `scratch/sprint_dec24/portals_dec28/interpose_receipts/readme_waltonfuture_Riemann-8K.md` | Riemann-8K README T0 | `bda5b4a989fe2e80332bf877584f7a8cbc05ad2652c985b29a28883762ce8a8d` |
| `scratch/sprint_dec24/portals_dec28/interpose_receipts/readme_Matthew-Eucaristo_math-problems.md` | math-problems README T0 | `91b871023a25dee5e28530e6602a8bd8636305d8cda84af41249b59eb1324b0c` |
| `scratch/sprint_dec24/portals_dec28/interpose_receipts/readme_Infinilux_xiaoti-kuangzuo.md` | xiaoti-kuangzuo README T0 | `f935045d2886135a1cbe515aa2e82c90921e682f586233124f237bbe58e5b888` |
| `scratch/sprint_dec24/portals_dec28/interpose_receipts/readme_LyLyTM_lubellposet-lab.md` | lubellposet-lab README T0 | `d865d4e125505be2bf825659f584f6f462e5f9cc20307c6470e0652de36e4630` |
| `scratch/sprint_dec24/portals_dec28/interpose_receipts/interpose_4_aurel.json` | SOP-19 interposition for aurel | `b561c19860eb13218186304b391c30735b1443ff21707060b625f3d0d4853111` |
| `scratch/sprint_dec24/portals_dec28/third_party_staged/fmm_pr1.patch` | fmm-oblique-records#1 patch | `df54aed57ae84830d05ebfbb751718a18ae02fc3aad9af5984dd614cb9e21cf5` |
| `scratch/sprint_dec24/portals_dec28/third_party_staged/fmm_pr2.patch` | FastMatrixMultiplication#46 patch | `4eca0e51e27827fb181a7b24e9971c56085c1de3818ee122cbe353e5234c2448` |
| `scratch/sprint_dec24/portals_dec28/third_party_staged/cyphrme_issue_body.md` | factoring-trust #2 body | `24dddb71ed26be0c45095c0d4b07c4a34dc1117daba2c57bf4bed3d4c59f8682` |
| `scratch/sprint_dec24/portals_dec28/third_party_staged/slrn135_comment.md` | slrn#135 comment | `c063c8f1db58ad4d835e56e82c5d2d0d9d52a378b647f89a280fec9bde048891` |
| `scratch/sprint_dec24/lpi411_observer_medium_deconvolution/PREREGISTRATION_LPI411.md` | LPI-411 preregistration | `90efb0dd86430882c8945d263941d9fd3d64c34ddd34a183ccef787fc5eb85c2` |
| `scratch/sprint_dec24/lpi411_observer_medium_deconvolution/OPUS56_LPI411_INVERSE_THEORY.md` | Track A inverse theory | `8719a4acd92830f61a11788ba2b9a223f1f65edb6f288a18a689c4359b7dd55f` |
| `scratch/sprint_dec24/lpi411_observer_medium_deconvolution/ASTRA_LPI411_INFERENCE_MAPPING.md` | Track B inference mapping | `cfc2e053493f7b9e9037bf061e34ca576b5d49e87c6d3eb4b8d61d2942d4ecb4` |
| `scratch/sprint_dec24/lpi411_observer_medium_deconvolution/verify_inverse_theory.py` | Exact Fraction checker | `05f81c9b98defb6cf6e02d4a6e78358a843177618bd70bf97e76b1839cf7d9ef` |
| `scratch/sprint_dec24/lpi411_observer_medium_deconvolution/verify_inference_deconv_toy.py` | Synthetic deconv checker | `d9b0dca3d2b446fe56d844798dc3c8a3cb7b000f8c92410c9ae6e756aee77b6e` |
| `scratch/sprint_dec24/lpi411_observer_medium_deconvolution/toy_results.txt` | Synthetic toy results | `e3bb42669c83c43f108402b4ad8266c0e50227c7ef74f0756c2d1ffb46d66685` |
| `scratch/sprint_dec24/gpu_strike11_observer_medium_deconvolution/AUDIT_FLASH_GPU_STRIKE11_VERDICT.md` | Blinded audit PASS | `8cefd35b40a51403624440629ecaa779762e7da7cb5d36cdd6eb2b9cff31a395` |
| `scratch/sprint_dec24/gpu_strike12_fullstack_observer_and_kv_bifurcation/deliverable/README.md` | GPU_STRIKE12 docs | `fe7eee41942f9cd1f908dd2810bcd35e29f7c196303c18c1c80eed8c20c43802` |
| `scratch/sprint_dec24/gpu_strike12_fullstack_observer_and_kv_bifurcation/deliverable/results/lens.json` | Residual spectrum + corrections | `b0b740fac898c77c717a4e93bc3d7b2aa52d1fd8636f0cbe917f69bfffcdbcf8` |
| `scratch/sprint_dec24/savant_sweep_dec28/SAVANT_4M_SWEEP_DEC28_RECEIPT.md` | Prior sweep baseline | `02238b8637213baba4bc85117fba66adf43c880177c48f3ebc60bbdcbff3a250` |
| `cartography/crystals/coordinator_crystal.md` | Living crystal (slot 1–5) | `fc34efc99180948deff5b7249239d816039a447e6389c2da079389b5b9404e41` |
| `cartography/PI_IDEAS_LEDGER.md` | Living ledger (tail incl. LPI-400–416) | `fe7b5df202f5c8bedc332ba25d52a1a2b81ba77a0b11eb9264f1334f24f4901c` |
| `cartography/UNLOCK_FRONTIER.md` | Unlock frontier (tail) | `8896dfef6816fe0b351066ab8bea25752adebbef094c61daf23ab79863c363fc` |
| `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4/README.md` | Live HF model card | `32e0f27e6e748ae5be20230433603e274eccc7187c703fa30bd7918ddc165a4f` |
| `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4/FINDINGS.md` | HF quantization study | `7f01aa48674cbf76a018e229193acee68156eabd40a83743890b5c626e673bde` |
| `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4/quant_manifest.json` | Quant manifest | `802520971261e344801abc7ebc10295e54a819b12ddc847b7f24e38bbe969b8d` |
| `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4/SHA256SUMS` | 61 entries | `60ac95a52fe20def6583bf281b1d315de17b02cec6b7e2dfae75afa371dfd578` |
| `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4/verification_receipt.json` | Staged verification receipt | `c68b747ba2a9c60a642df0c017ad2fa098c8aa8934b3a389eea94d54461ebe63` |

### 1.2 Additional files read (not independently hashed above)

- `scratch/sprint_dec24/gpu_strike3_fast_lut4_v2_and_real_llm/methods.md` (SHA `c62d824a66a06c0a00f507198d277460e285772a4f64f117f580c6d267e5f457`) — LUT-4 group layout: 64 weights + 16-bit header = 4.25 bpw.
- `scratch/sprint_dec24/play2_open_frontier/fmm_tcore_attack/deliverable/tests/verify.py` (38 lines containing a `check(...)` call) and `src/{rebuild.py,flips.cpp,lift.py}`.
- `scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures/deliverable/LubellRigidity/{Arith,Sets,LYM,Cost,Layers,Rigidity,Main,Ramsey,Variants,Parity,ParityData,ParityCheck}.lean` (17 modules counting `LubellRigidity.lean` and `Parity/Part{0..3}.lean`); `held_candidate/NOTE.md`.
- `scratch/sprint_dec24/play2_open_frontier/opus56_eim1_cert_math0/deliverable/lean/Eim1Cert/*.lean` (29 modules; 6,504 lines) and `verify/verify_eim1.py` (24 `@check`, 50 `mutant`).
- `scratch/sprint_dec24/play2_open_frontier/fmm_rigidity_lean/work/pkg/FmmRigidity/*.lean` (12 modules, 2,368 lines: `Bipartite, Content, Data336, Data444, Gauge, IntBridge, Matrix, Q336, Q444, Rational, Ring, Unimodular444`) plus `work/build1.log`.
- `scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures/held_candidate/Bridge.lean` and `NOTE.md`.
- `scratch/sprint_dec24/gpu_strike12_fullstack_observer_and_kv_bifurcation/deliverable/results/lens.json` (selected `costar_kl_r32`, `cal_kl` `costar_kl_r16=0.021747`, `costar_kl_r32=0.018489`, `after_teacher_bytes=0`, source revisions/offsets).
- `scratch/sprint_dec24/gpu_strike11_observer_medium_deconvolution/GPU_STRIKE11_RECEIPT.md`.

### 1.3 Live-state checks performed in this sweep (read-only)

| Target | Method | Observed |
|---|---|---|
| `Moissanite-Labs/kernels#78` | `gh pr view 78` | `state=OPEN`, `isDraft=false`, `headRefOid=0870bb1cdbc4f284d4e9d18016b77212db2bb2bf`, `mergeStateStatus=CLEAN` |
| `Moissanite-Labs/weft-loom#87` | `gh pr view 87` | `state=OPEN`, `isDraft=false`, `headRefOid=f3e3e3f7e5975231f538f453c5568de02bf28767`, `mergeStateStatus=CLEAN` |
| `Moissanite-Labs/weft-loom#88` | `gh issue view 88` | `state=OPEN`, title "Apple Silicon M1 Max follow-up: unified graph memory and adaptive depth pilot" |
| `ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4` | `hf models info --format json` | `sha=38d42c50c71f0a4b56bd292f5ecb4bbe04f9fb3c`, `private=False`, `gated=False`, `siblings=63`, `downloads=4` |
| `heht24-cyber/fmm-oblique-records#1` | `gh pr view 1` | `state=OPEN`, `headRefOid=cdd2b39a41561503a2c460d25b6c4b3c7d7ac0e0` |
| `dronperminov/FastMatrixMultiplication#46` | `gh pr view 46` | `state=OPEN`, `headRefOid=2e961ce7a67ebc715577df7e2b336e5d3e502e90` |
| `Cyphrme/factoring-trust#2` | `gh issue view 2` | `state=OPEN` |
| `jschmied/slrn#135` | `gh issue view 135` | `state=OPEN`, 1 comment by `ahrazzle` (comment ID `8159347372`) |

### 1.4 Delta since the baseline sweep (`SAVANT_4M_SWEEP_DEC28_RECEIPT.md`, SHA `02238b86…`)

- **Resolved positively since baseline:** Play 1 next strike shipped live (HF `38d42c50c71f`, `kernels#78`); Play 3 shipped (`weft-loom#87`, `#88`); `P=127` moved from "`d≥25` open" to `25 ≤ d ≤ 32` with exact exclusion through 24 and a weight-32 witness; V27 Laver repaired and shipped as `math0#427`; V28 shipped as `math0#428`; two-HF releases, many further Lean PRs, FMM `math0#438`, T_core rank-17 result, Lubell 186-theorem proof, EIM-1 661-theorem certification, Dec-28 portal wave (`LPI-413`–`LPI-416`), 4 live third-party contributions, LPI-411 observer/medium deconvolution and GPU_STRIKE11/12.
- **Unchanged obstructions:** real-LLM LUT-4 vs NF4 raw PPL gap is not re-measured in this wave (v4 was shipped as-is after GPU_STRIKE12 showed low-rank post-hoc patches overfit OOD); real-LLM certified early-exit remains `0%` (GPU_STRIKE3); `P=127` exact distance remains open; unrestricted integer rank of `4×4` matrix multiplication remains open.
- **Newly resolved negative:** giant HGP `kd²/n` scores `225` / `186.56` are extensive artifacts; all `n≤1600` LP quotients cap at `≤47.0` (`k_LP = 2K`).

### 1.5 State at cutoff (moving targets)

- **`opus56_eim1_cert_math0`:** package sealed at 12:09 (`SHA256SUMS` 39 entries, `README.md`, `PR_BODY.md`, `math0_post05_upgrade.md`), final report `OPUS56_PLAY2_EIM1_REPORT.md` written 12:10 (SHA `b8019ac8…`), blinded audit brief `BRIEF_FLASH_AUDIT_PLAY2_EIM1.md` appeared 12:11 — **no audit verdict file at cutoff**.
- **`fmm_rigidity_lean`:** 12 modules / 2,368 lines; `work/build1.log` (12:09) shows build **failed** on `Bipartite.lean:82:30` (`rfl` fails in `cnt_split` cases), `Matrix.lean:21:0` (unused section variable in `FmmRigidity.Mat.ext`), and `Rational.lean` (unsolved goals at lines 32, 35, 37, 84, 87, 95, 98, 154, 162, 187; unused simp args at lines 33, 96, 98, 135, 136). No `OPUS56_PLAY2_FMM_LEAN_REPORT.md` at cutoff.
- **Blinded audits of `fmm_tcore_attack`, `qldpc_break150`, `opus56_open_conjectures`:** briefs exist; log files are 90 bytes (keyring line) and **no verdict Markdown exists** at cutoff. Do not report these as audited.

---

## 2. Top 7 Genuine Law-5 Operator Convergences (Stage A → Stage B)

Each convergence below is stripped to its bare mathematical operator first, then matched to exact source A and target B, then subjected to anti-smuggling filtering, then given one unchanged falsifiable check and an exact kill gate. Where the proposed pairing does not survive stripping, it is marked **REJECTED/PARTIAL** and the nearest true operator is stated.

---

### C1. 2-adic denominator-clearing rank jump ↔ 3-term Ozaki FP16 Tensor-Core splitting & SphereMap v4-Turbo LUT-4 packing

**Verdict: PARTIAL ACCEPT for the 2-adic rank jump; REJECT for the claimed Ozaki/LUT-4-residual-bit-plane isomorphism.**

**(a) Bare operator / invariant / obstruction.**

Let `T ∈ ℤ^{8×8×8}` and define `R_S(T) = min{r : T = Σ_{i≤r} u_i ⊗ v_i ⊗ w_i, u_i,v_i,w_i ∈ S^3}` for rings `S`. The exact invariants proved in `fmm_tcore_attack` are:

- `R_{ℤ[1/2]}(T_core) ≤ 16` (and `R_ℚ(T_core) ≤ 16`; rational, dyadic and `𝔽_3` ranks lie in `[14,16]`).
- `R_{𝔽_2}(T_core) = 17` and `R_ℤ(T_core) = R_ℤ(T_B) = 17`.
- Three ambient flattenings of `T_B` have Smith normal form `(1^8, 0^8)`; the integer selectors `Q_i` and embeddings `P_i` satisfy `Q_i P_i = I_8` and `P_i Q_i` fixes every fractional factor in mode `i`. Hence integer rank is preserved under projection/embedding: `R_ℤ(T_B) = R_ℤ(T_core) = 17`.
- The obstruction is a mod-2 rank barrier: for a hypothetical 16-term binary decomposition, `|w(x)| ≥ r(x) ≥ 4` for every nonzero `x ∈ 𝔽_2^8` (all 255 nonzero contractions checked; slice determinants are absolutely irreducible octics). The weight-4 case has `68,040` factorisations in `357` disjoint orbits; all `30` surviving cases fail the exact support test. A 17-term binary decomposition exists, and Hensel lifting through moduli 4 and 8 yields `deliverable/data/integer17.txt` with exact integer agreement on all 512 core and 4,096 ambient entries and maximum factor magnitude `2`.
- Consequences: `R_{ℤ[1/2]} ≤ 16 < 17 = R_{𝔽_2} = R_ℤ`, and holding the 32 integral terms `A` fixed the minimum integer length is `32 + 17 = 49`. Ternary rank in the given core coordinates is 17 or 18; unimodular changes make the 17 integer products ternary elsewhere.

A 2-adic denominator-clearing rank jump is a genuine ring-localization phenomenon: `1/4` is a unit in `ℤ[1/2]` but not in `ℤ`; reducing mod 2 destroys the unit and exposes a higher rank over the residue field.

Now strip the proposed target:
- **Ozaki 3-term FP16 splitting (standard operator, `N0`):** represent a finite-precision matrix `A` as an additive sum `A = A_1 + A_2 + A_3` of three FP16 matrices with disjoint exponent windows (each slice carries a bounded significand), so `AB = Σ_{i,j} A_i B_j` is a sum of FP16 tensor-core products accumulated in FP32. The slice count is a significand-width budget (`24`-bit FP32 → `3` slices of `11`-bit FP16), not a tensor rank. No obstruction is possible for any finite-precision input that fits the exponent range: the sum is exact by construction, and exactness of accumulation depends only on the intermediate partial sums being representable in the FP32 accumulator. In `WissiW/aurel` the README says the `sm_120` kernel uses "4 blocks/SM 3-term Ozaki FP16 Tensor-Core PDE kernel" (`~1.31M` midgame evals/s; ablation `50.75%` vs FP32 baseline `46.75%` on the 400-game held-out suite; kept for `+66.7%` visits). **Only the repository README was available in the T0 excavation; the kernel source was not read in this sweep.**
- **SphereMap v4-Turbo LUT-4 (T0):** each four-bit projection has **16 half-precision centroids**; groups of 64 weights; column signs precede a normalised Walsh transform within groups of 64; three least-squares scale updates; 16-bit header per group, 4.25 bits per weight (`methods.md`; `FINDINGS.md`); the kernel builds a 256-entry `half2` pair table from the 16 levels, multiplies by a per-group half scale, and accumulates in FP32 (`chunk_lut4_gemv.cu`, `project.cu`). **There is no residual bit-plane packing anywhere in the packet layout, kernels, or HF docs.** The packet is a codebook index (4 bits) plus a 16-entry FP16 table plus per-group scale/rotation metadata.

**(b) Exact source A ↔ target B match.**

- **Match that survives stripping:** both are statements about exact arithmetic with dyadic denominators: `T_core` has a 16-term `ℤ[1/2]` decomposition whose coefficients are powers of `1/2` (`1/4` per term), and FP16/BF16 arithmetic uses dyadic rationals. The exact invariant shared is that **a decomposition exact over `ℤ[1/2]` need not be a decomposition over `ℤ` or over `𝔽_2`; denominator clearing can raise the required term count**. For the 17-term integer witness, all entries are in `{-2,-1,0,1,2}`, so the witness is exactly representable in FP16 with zero splitting, and the whole `32 + 17 = 49` scheme has ternary/integer factors whose products are exact in FP32 (`4` bits × `4` bits = `8` bits ≪ `24`).
- **Mismatch that is rejected:** the Ozaki scheme's "3 terms" is an additive precision decomposition (`ceil(24/11) = 3`), with no rank notion and no mod-2 parity barrier. `R_{𝔽_2} = 17` says nothing about how many FP16 slices are needed, and a 3-term Ozaki split does not produce a rank-1 tensor decomposition. Conversely, the SphereMap LUT-4 packet has no residual bit-planes: the 4-bit code selects one of 16 FP16 centroids, the scale is FP16, and the kernel loads `half2 pairs[256]` and does `__hmul2(pairs[key], __half2half2(scales[g]))`. The phrase "LUT4 residual bit-plane packing" is not supported by any T0 artifact.
- A weaker but true cross-link: `kernels#64`'s FP16-grid classification shows a dyadic-grid property (serial FP16 sum map) that does not transfer to FP32 accumulation (see C7/T1 and R2), reinforcing that **the arithmetic basis/ring is part of the statement**.

**(c) Anti-smuggling audit.**

- What survives: the exact algebraic statement `R_{ℤ[1/2]} ≤ 16 < 17 = R_{𝔽_2} = R_ℤ`, the SNF `(1^8,0^8)`, the unimodular projection/embedding equivalence, the exact integer witness with max coefficient 2, and the exact minimum length `32 + 17 = 49` under the fixed 32-term `A`.
- What does not follow: that Ozaki splitting is a "rank-17 mod-2 parity barrier", that FP16 splitting has any obstruction of the tensor-rank type, or that LUT-4 uses residual bit-planes. Those are vocabulary smuggling and are rejected.
- Also do not claim `R_ℚ(T_core) = 16` exactly: the T0 report states the rational and `𝔽_3` ranks lie between 14 and 16, with equality over the rationals still open.

**(d) Bare-form transfer test — one unchanged falsifiable check + exact kill gate.**

- **Check:** from `q444.json`, reconstruct `T_A` (32 ternary terms) and `T_B = T_{⟨4,4,4⟩} − T_A`; verify (i) `T_B` has 1,212 nonzero entries, core `T_core` has 512 entries with value counts `{0:342, -1:86, 1:76, 2:5, -2:3}` and 170 nonzeros; (ii) all three ambient flattenings have SNF `(1^8,0^8)` and `Q_i P_i = I_8`; (iii) `deliverable/data/integer17.txt` sums to `T_core` and embeds to `T_B`, with max entry 2; (iv) `binary` reduction of the 17-term witness gives 17 `𝔽_2` terms; (v) no 16-term `𝔽_2` decomposition exists (all 255 contractions, 357 orbits / 68,040 factorisations, 30 cases rejected). Optionally encode the 17-term factors as FP16 and verify exact FP32 accumulation.
- **Kill gate:** any 16-term integer decomposition of `T_core` (which would immediately give an integer rank-48 `⟨4,4,4⟩` scheme by adding the 32 terms of `A`, killing both the fixed-remainder lower bound and the claimed integrality separation); any mismatch between `integer17.txt` and `T_B`; any failure of `Q_i P_i = I_8`; any `𝔽_2` witness of rank ≤16; or any FP16/Ozaki prototype that fails exact logit parity (see S2).

---

### C2. `WissiW/aurel` 19 KiB INT8 rank-12 wave-PDE operator ↔ `HoloSphere` / `SpinorFlow` `S^2/S^3` PDE dynamics & `weft-loom#87` graph-depth deterministic layer

**Verdict: ACCEPT (scoped to group-equivariant finite-step structured propagation and depth/dependency bounds).**

**(a) Bare operator / invariant / obstruction.**

- Finite group action `G` on a finite set of sites with permutation matrices `P_g`. The Reynolds averaging operator `Z̄ = (1/|G|) Σ_g P_g Z P_g^T` is the exact orthogonal projection onto the `G`-equivariant subspace; parameter sharing across group orbits is exactly this projection. For `aurel`, `G = D_4` (order 8) on the 8×8 board / 8 rays ("D4 symmetry-tied 8-ray Green propagation").
- Low-rank factorization: `A ∈ ℚ^{m×n}` with `rank(A) = r` is stored as `A = U V^T`, `U ∈ ℚ^{m×r}`, `V ∈ ℚ^{n×r}`; the evaluation is `w = A x` with `O(r(m+n))` work. Quantization stores the factors in INT8 with per-channel scales.
- Finite-step iteration: a `K`-step recurrence `h_{t+1} = Φ(h_t)` can only compose `K` sequential dependencies. If the task's dependency depth exceeds `K`, no per-step local operator can resolve it; a deterministic graph layer that composes facts exactly bypasses this bound.

**(b) Exact source A ↔ target B match.**

- **Source A (`WissiW/aurel`, README T0):** entire learned evaluation in `weights/aurel.q8` = `19,452` bytes (SHA `a4c566ff5e87becccba6cb5a5d852366d7f3c92b87c614cd58f4ff2b1c272527`): header/scales/damping `454 B`; input encoder 5 tactical planes → 338 channels `2,366 B`; `K = 4` untied D4-symmetric ray-Green PDE operators, low-rank `r = 12` INT8 factors `16,272 B`; policy/WDL/margin readout `360 B`. Zero MLPs, zero lookup tables, zero LayerNorm. Opponent `eval.egev2` is `36,547,114 B` (1,879× larger). Sealed match: 2,000 games = `962W-124D-914L` = `51.20%`, paired 95% CI `[50.051%, 52.349%]`, `51,233/51,234` moves ≤ 35.0 ms (one 39.10 ms OS spike); solver-off 200 games `51.00%` `[47.892%, 54.108%]`; ablations rejected dynamic contempt `15.25%`, 4-ply shortlist `41.75%`, dedup caches `49.38% / 50.62% / 49.88%`, kept Ozaki kernel `50.75%` and DAgger soup `51.25%`.
- **Source B (`HoloSphere` / `SpinorFlow`, T0 via `PLAY3_ORDA_ASKA_HARVEST.md` and prior receipt):** state on `S^2/S^3`, `L_eq = λ_eq(||s × h_eff||^2 + μ^{-1}||v||^2)` with exact identity `||s × h||^2 = ||(I − ss^T)h||^2` (squared Riemannian gradient); `Hopf` lift `S^2 → S^3` preserving `D_4` equivariance; `S_4 × Z_2` irreps with `+4` Haar `SO(4)` heads `12.50% → 100.00%`; `W_mem` projects to `S^255` with a fixed orthonormal `W_0`; `1,442` adapter parameters (`3D+2` at `D=480`), `100.0%` live `8K–64K` needle recall, `93.8%` unseen paraphrase recall.
- **Source B (`weft-loom#87` Play 3, `RESULTS.md`):** compact 2,048-history looped core: four passes solve `17/512` swaps (`3.32%`), five passes solve `512/512`; explanation is five dependency edges in the pointer causal mask (a five-layer two-wire network), explicitly not a Lie-group theorem. Hybrid adaptive + exact graph gives `100%` overall, `52.23%` exit at pass two, `2,400.60 ans/s`, `36.781 ans/J`, vs five-pass `2,297.30 ans/s`, `29.631 ans/J` (`+4.50%` ans/s; `+24.1%` ans/J is mostly a board-power window difference — see R3). On the 4B model, D solves `32/32` hard multi-hop vs A/B `9/32`; graph adds `0 MiB` CUDA bytes and `0.809 MiB` RSS for 144 stores / 1,964 facts.
- **Source B (`weft-loom#87` algebra receipts):** RNE serial `0/258,560` mismatches; rank `38/38` settings match `d−r` / `d−r+1` / re-encoding ratio 1; Walsh rows 0–3: `54` zero and `16` magnitude-16 maximal minors; refresh half-turn max entry `3.69552` at power 3 → `2.95e-15` at 4; swap `3.75847` at 4 → `1.65e-14` at 5.

- **Exact match:** both use group-equivariant structured linear operators on a finite spatial domain with a bounded number of applications, and both are evaluated by a fixed finite loop of depth `K` (aurel `K=4`; Play 3 compact core `2/4/5` passes; SpinorFlow `Adaptive-K`). The shared invariant is the dependency-depth bound, not the specific PDE or the specific group.

**(c) Anti-smuggling audit.**

- Do not claim "aurel's K=4 equals Dory's 4 recurrent passes" or "SpinorFlow's refresh index proves Play 3's 4/5-pass cliff". The 4 in aurel is a hyperparameter; the Play 3 cliff is a five-layer dependency DAG; holosphere#36's refresh index (4 for half-turns, 5 for swap gates; `su(3)` no contraction in `A_5`, `PSL(2,7)`, `3.A_6`) is a separate Lie-algebraic nilpotency result. The SOP27 for Play 3 explicitly says the holosphere refresh-index story is not needed and not confirmed for that test.
- Do not claim aurel's PDE has a proven contraction bound: the README gives damping `(γ, ω)` but no spectral-radius measurement was read in this sweep.
- The `D_4` group averaging is exact only if the parameter arrays are actually tied; the README says "D4 symmetry-tied", but the byte count `16,272 = 4 × 4,068` was not decoded.

**(d) Bare-form transfer test — one unchanged falsifiable check + exact kill gate.**

- **Check:** (i) implement the Reynolds average over `D_4` on a random 8-ray kernel and verify exact invariance under all 8 group elements; (ii) run the 512 five-layer swap histories (seed `74011`) with a looped core at horizons 2/4/5 and with/without the exact graph, verifying `17/512` at 4 passes and `512/512` at 5 passes; (iii) apply a `K`-step damped linear recurrence on a synthetic propagation task whose dependency depth is `K+1` and verify failure without the graph, success with it; (iv) measure aurel's stated byte budget (`16,272 B` for PDE operators) against an untied control of the same rank.
- **Kill gate:** if a `K=4` loop (or any `K < dependency depth`) resolves all depth-5 swap histories without the graph, kill the depth-bound transfer for that architecture; if D4-averaged kernels are not exactly invariant (error > 0), kill the equivariance claim; if the graph-augmented hybrid fails to compose the five layers exactly (`swap < 512/512`), kill the graph-substitution claim; if an aurel-style rank-12 INT8 operator matches an untied FP32 operator on the task with no measurable parameter/latency gain, report the mechanism as non-transferring.

---

### C3. Sharp Lubell `lubell_gt_one_iff` (`F_M` rigidity + `NoTriple` weak-order equivalence) ↔ EIM-1 timing/poset order rigidity (`Q3`/`Q4`/`Q9` `Eim1Cert`) & deterministic graph-layer routing constraints

**Verdict: ACCEPT (scoped to finite order/parity/difference-constraint systems; not a theorem-level identity between Lubell weights and EIM-1).**

**(a) Bare operator / invariant / obstruction.**

- **Finite constraint system on bits/orders.** For variables `x_v ∈ 𝔽_2` with parity constraints `x_a ⊕ x_b = c_e` and pins `x_v = p_v`, the solution set is empty or an affine subspace of dimension `f` = number of unpinned connected components, hence has `2^f` elements. For a parent-choice digraph, the number of policies whose chains reach a root is `det(L)` (directed matrix-tree theorem), where `L[v][v] = |P(v)|`, `L[v][u] = −1` for allowed parent `u < n`. For difference constraints `p_u ≤ p_v + s_e` with `p_r ≥ h`, the least feasible potential is `p_v = (h − d_v)_+` where `d_v` is shortest-path distance from `r`. Max-plus timing systems (Marionettes) are the same class with `mx(a,b) = max(a,b)`.
- **Poset weak-order structure.** A family `F ⊆ 2^[n]` with no forbidden triple `A ⊊ B`, `C` incomparable to both (`NoTriple`) is a family in which incomparability is transitive (`noTriple_iff_weak_order`), i.e., a weak order = a stack of antichains totally ordered by inclusion. The Lubell weight `λ(F) = Σ_{X∈F} 1/C(n,|X|)` is the expected number of members of `F` on a random maximal chain. Local LYM gives per-layer cost ≤ `d/n` between intersection `D` and union `U` (`d = |U| − |D|`); a layer with a gap above saves ≥ `1/C(n,2)`. Therefore `λ(F) > 1` iff `F = F_M = {singletons of M} ∪ {M} ∪ {(n−1)-sets containing M}` with `2 ≤ |M| ≤ n−2`, of weight `1 + 1/C(n,|M|)` (`lubell_gt_one_iff`); maximum `1 + 1/C(n,2)` at `|M| = 2` or `n−2` (`strong_lubell`), second value `1 + 1/C(n,3)` for `n ≥ 6` (`second_value`), whole-lattice maximum `3 + 1/C(n,2)` (`whole_lattice`).

**(b) Exact source A ↔ target B match.**

- **Source A (Lubell, T0 `LubellRigidity`):** exact Lean statements: `noTriple_iff_weak_order : NoTriple F ↔ ∀ A, A ∈ F → ∀ B, B ∈ F → ∀ C, C ∈ F → ¬ Comp A B → ¬ Comp B C → A = C ∨ ¬ Comp A C`; `lubell_gt_one_iff {F} (hF : F.Nodup) (hL : Legal F) : 1 < lubell F ↔ ∃ M : Sub n, 2 ≤ card M ∧ card M + 2 ≤ n ∧ Same F (famM M)`; `second_value (hn : 6 ≤ n)`; `whole_lattice (hn : 4 ≤ n)`; `lubell_eq_max_iff (hn : 4 ≤ n)`; `ramsey_number {k} (hk : 1 ≤ k) (n : Nat)`; false variants `not_tighter`, `not_attained_at_three`, `lubell_le_one_of_le_three`, `triple_condition_needed`, `threshold_exact`.
  - Exact Python verifier (`verifier_receipt.txt`): n=1: 1 legal / 0 above one; n=2: 4 / 0; n=3: 30 / 0; n=4: 374 / 6, max `7/6`; n=5: 11,479 / 20, max `11/10`; n=6: 7,977,308 / 50, max `16/15`; whole lattice n=4 max `3 + 1/C(n,2)`; special families 918 checked n=4..9; layer estimates 53,325 for n=2..26; parity table 282 rows (203 legal, 79 not legal). `axiom_audit.txt`: 186 lines, 41 no axioms, 26 `[propext]`, 116 `[propext, Quot.sound]`, 3 `[Quot.sound]`, 0 `Classical.choice`, 0 `sorryAx`. Leanchecker 17 modules rc=0 (40–59 s each).
- **Source B (EIM-1 `Eim1Cert`, T0):**
  - `Eim1.Orders`: `Meets` (parity ties + pins), `order_cube`, `cube_length : (cube f).length = 2^f`, `small_cases`: triangle `orders 3 [(0,1),(1,2),(2,0)] = 0`, four-cycle `orders 4 [(0,1),(1,2),(2,3),(3,0)] = 2`, two separate pairs `orders 4 [(0,1),(2,3)] = 4`. Python `order_count` tested on 1,500 random systems; mutants "pins ignored", "contradictions ignored".
  - `Eim1.Trees`: `tree_count (n) (P) (f)` (number of valid policies = `det n (lap P)`); `tree_count_acyclic : det n (lap P) = ∏_v |P(v)|` when every possible parent is earlier or a root; `two_way_street : det 2 (lap ...) = 3`; `valid_iff`.
  - `Eim1.Lift`: `IsDist`, `move h o = h − d_v` (zero at unreachable), `move_feasible` (it keeps `p_u ≤ p_v + s` and `h ≤ p_r`), `move_least` (any feasible displacement is ≥ `(h − d_v)_+`), `tight_iff`, `release_iff`; Python `lifted_pose` 500 random systems / 4,500 checks; mutants "no floor at zero", "everything moves by h".
  - `Eim1.Marionettes`: `count_six = 306`, `count_four = 20`, `count_touch = 10`, `count_both = 4`; `four_tables : story 4 1 (z+1) 1 (z+1) 5` for `z<4`; `same_motion` (every lift moves each job equally); `last_start : C3 4 1 z 1 z 5 0 = 8 + z`; `three_directions` with `det 3 = 27`. Python `marionettes` check tuple `(306, 20, 10, 4, [(4,1,z,1,z,5) for z in 1..4], [9,10,11,12], 3)`; mutants "nineteen tables", "same starting hour".
  - Package status: 29 modules, 6,504 lines, 661 theorems; `lake build --wfail` RC=0 (63 jobs); `leanchecker --fresh` RC=0 on 29 modules + root; axioms `[]` 260, `[propext]` 352, `[Quot.sound, propext]` 49; no `sorryAx`, `ofReduceBool`, `Classical.choice`; Python 24 checks, 50/50 mutants; SHA256SUMS 39/39.
- **Source B (deterministic graph-layer routing constraints, `weft-loom#87`):** the typed graph layer indexes typed clauses and verifies strict-order cycles (new edge + shortest return path), opposite signs, conflicting functional values and mutually exclusive relations; graph D answered 8/8 after edits vs B 2/8; D AUROC 1.0 (`tp 24, fp 0, fn 0, tn 24`); graph stores 1,964 facts in 0.809 MiB RSS / 0 MiB CUDA. The `interp#39` support-count router is explicitly described as heuristic in `RESULTS.md` ("Logits need not satisfy the balance hypotheses of the interaction-order result. This signal is heuristic.").
- **Exact match:** all three are finite order/constraint systems whose solutions are counted by linear algebra (`2^f`, `det L`) or whose feasibility is shortest-path/difference-constraint feasibility; extreme configurations are forced by a forbidden pattern (`F_M` rigidity) or by rank/determinant zeros. The transferable operator is the constraint-system/linear-extension formulation, not the Lubell weight itself.

**(c) Anti-smuggling audit.**

- What survives: (i) `noTriple_iff_weak_order` is a genuine poset characterization (no `2+1` pattern ⇔ total preorder); (ii) solution counts `2^f` and `det L` are exact algebraic invariants; (iii) the least lift `(h−d)_+` is a shortest-path potential theorem; (iv) Play 3's order-cycle contradiction detection is difference-constraint feasibility with tight/negative cycles.
- What does not follow: that EIM-1's poem/beat system is an extremal Lubell family, or that the Lubell constant `1 + 1/C(n,2)` bounds any EIM-1 count. Reject any claim that "poset" alone is a shared theorem; the shared object is the finite constraint/potential system.
- EIM-1's README states "none of the results is claimed as new"; the scan is a certification of previously unpublished proofs. Its 3 uncovered items are E24 (Lambert-W), E35 (variance bounds), E69 (permutation test on archive data) — real analysis / archive data outside this operator.
- Play 3 router is a **heuristic**, not a certified constraint: do not present it as an instance of `interp#39`'s theorem.

**(d) Bare-form transfer test — one unchanged falsifiable check + exact kill gate.**

- **Check:** (i) for Play 3's typed graph, encode strict-order clauses as difference constraints `p_u ≤ p_v` (slack 0) and check feasibility by shortest paths; verify a consistent graph yields `p = 0`, and inserting a directed cycle yields infeasibility; (ii) for random beat/order systems, verify EIM-1's `order_count` equals brute-force `2^f` (1,500 systems) and `tree_count` equals `det L`; (iii) verify `lifted_pose` least displacement for 500 random systems; (iv) exhaustively check all legal families for `n ≤ 5` (1 + 4 + 30 + 374 + 11,479) are weak orders and that `n=4,5,6` above-one counts are `6, 20, 50` (`2^n − 2n − 2`).
- **Kill gate:** any graph with a strict-order cycle that the difference-constraint check reports feasible (kills the order-cycle transfer); any counterexample to `order_count = 2^f`, `tree_count = det L`, or `move_least` (would kill the EIM-1 algebraic operators); any legal family that is not a weak order (would contradict `noTriple_iff_weak_order`); any claim that the graph-layer router's margin/support heuristic is a certified constraint (reject unless a support-gap certificate is computed).

---

### C4. `waltonfuture/Riemann-8K` 5-exercise-type verified Lean SFT corpus ↔ our `Init`-only Lean 4.37.1 proofs (`LubellRigidity`, `Eim1Cert`, `FMM` and the shipped math0/definition corpus)

**Verdict: ACCEPT.**

**(a) Bare operator / invariant / obstruction.**

Given a machine-checked proof term for a theorem `T` with dependencies `D`, choose a hidden subterm/segment `S` of the proof, keep a prefix/context `C` plus declarations, and ask a model to produce `S'`. A completion is accepted iff `C[S']` type-checks against the original statement `T` and its axiom footprint lies in an allowlist `Λ`. Distinct accepted completions are retained. The transferrable invariant is the **verified-completion yield**: `#(accepted distinct completions) / #(attempts)` and the **exercise cardinality per theorem** (up to `2` full + `3` continuations + `2` hints per theorem in Riemann-8K's scheme; plus lemma-supply and repair types). The computation is purely syntactic/kernel-checkable; no model weights are involved in the acceptance predicate.

**(b) Exact source A ↔ target B match.**

- **Source A (`waltonfuture/Riemann-8K`, README T0, arXiv:2612.32252):** 8,058 verified Lean proof demonstrations for 4,782 exercises drawn from 4,139 intermediate theorems of a Lean formalization of the Riemann hypothesis. Pipeline: (1) recover context by replaying the original proof, hide the segment to supply; (2) five exercise types: full proof, continuation from `proof_prefix`, proof with hints, supply a useful intermediate lemma, repair a failed proof; (3) sample completions from 4 teacher models; (4) reconstruct the full proof and Lean-check against the original statement, inspect axiom dependencies allowing only `propext`, `Classical.choice`, `Quot.sound`; (5) dedup conversations, keep distinct verified approaches (`2,561/4,782` exercises have multiple accepted solutions). Results: Qwen3.8-27B average pass@1 `15.41% → 34.50%`, pass@4 `22.45% → 46.38%`; miniF2F `29.20→53.89` / `39.34→70.49`, ProofNet `5.38→15.05` / `8.60→22.04`, DeepSeek-ProverBench `17.79→34.78` / `25.64→42.31`, FATE-M `9.29→34.29` / `16.22→50.68`. Repo is README-only; data/model are on HF `WaltonFuture/...`. Ratios: `4,782/4,139 = 1.155` exercises/theorem; `8,058/4,139 = 1.947` demos/theorem; `8,058/4,782 = 1.685` demos/exercise.
- **Source B (our T0 Lean proofs in this window):**
  - `LubellRigidity`: 17 modules, 186 named theorems, 0 `sorry`, 0 `Classical.choice`, only `propext`/`Quot.sound`; 41 axiom-free; 17 `leanchecker --fresh` runs rc=0 (40–59 s each); Python verifier enumerates all legal families for n≤6 (n=6: 7,977,308) and checks 282 parity rows in Lean.
  - `Eim1Cert`: 29 modules, 6,504 lines, 661 theorems, 0 `sorry`, 0 `Classical.choice`; 260 axiom-free, 352 `[propext]`, 49 `[propext, Quot.sound]`; `lake build --wfail` 63 jobs RC=0; `leanchecker --fresh` 30 targets RC=0; Python 24 checks, 50 mutants.
  - Shipped `Init`-only Lean packages this window with explicit theorem counts (ledger §Dec-28 Waves C–D and Play 2): `math0#433` LaverTablesTower `373`; `#434` DiophantineReciprocity `352`; `#435` WittCarryDualSieve `93`; `#436` SimplicialTopology `624`; `definition#63` CodingHomology `928`; `#64` CombinatorialGames `422`; `#65` OrderLatticeCombinatorics `329`; `#66` ExtremalRamsey `324`; `math0#422` FMM oblique/lifting `90`; plus `LubellRigidity` `186` and `Eim1Cert` `661` = **4,382 explicitly counted theorems** (additional packages such as `math0#427` Laver inverse-limit 2,426 lines, `math0#426` Mod4Lifting, `#425` 4×10, `#428` V28, `#430` V31, `#431` V32, `#432` V29 are not included in this count).
  - Axiom allowlist advantage: our window's proofs are `Init`-only and use **zero `Classical.choice`** (Lubell: 0; Eim1Cert: 0; the Init-only templates of the other packages). Riemann-8K's acceptance allowlist includes `Classical.choice` (needed for its Mathlib-based formalization). The exact timing advantage of `Init`-only checking is not directly measured in the T0 files; what is measured is `leanchecker --fresh` 40–59 s per Lubell module and RC=0 on all 30 Eim1Cert targets.

**(c) Anti-smuggling audit.**

- The shared object is the **machine-checked proof term and its axiom footprint**, not the mathematical subject matter (Riemann hypothesis formalization vs Lubell/EIM-1). The SFT transfer is a data-mining operator; it does not transfer RH theorems to our proofs.
- Do not claim our corpus is larger than Riemann-8K's demonstration count: Riemann-8K already has 8,058 demonstrations; our counted theorem base is 4,382, and the expected demonstration count depends on mining yield, which is unmeasured.
- Do not claim "Init-only is always faster" without measurement; the only measured numbers are per-module checker times and successful fresh checks.
- Note the prior-art caution: the Lubell package itself states the maximum and equality cases were already proved on paper publicly; novelty is the complete Lean proof about actual families, the `lubell_gt_one_iff` rigidity list, `second_value`, and `whole_lattice`.

**(d) Bare-form transfer test — one unchanged falsifiable check + exact kill gate.**

- **Check:** mine a fixed set of exercises from `LubellRigidity` and `Eim1Cert` using the five exercise types; for each retained completion reconstruct the proof and run `lake build --wfail` plus `leanchecker --fresh`; record acceptance rate, axioms, wall-clock per module, and number of distinct approaches. Target benchmark: match the axiom subset `{∅, {propext}, {propext, Quot.sound}}` for every accepted model completion and verify no `Classical.choice` appears.
- **Kill gate:** any accepted completion using `Classical.choice`, `sorryAx`, `ofReduceBool`, a custom axiom, or failing `leanchecker --fresh` kills the acceptance predicate; if hidden-segment reconstruction changes the original statement (type mismatch), reject the exercise generator; if the Init-only corpus cannot yield ≥1 verified exercise per theorem on a sample, report the yield as failed rather than extrapolating.

---

### C5. Raz's space-time observer / medium-noise deconvolution insight (`LPI-411`) ↔ `T_core` SNF `(1^8,0^8)` kernel projection / `W_mem` `37.2×` bare-Zeeman-vs-equilibrium separation / `QLDPC` syndrome decoding

**Verdict: ACCEPT.**

**(a) Bare operator / invariant / obstruction.**

Observation model `y = H x + η` with `η` noise covariance `Σ_η` (and signal covariance `Σ_x`). The exact information-theoretic partition of linear functionals `c^T x` is:

- **Exact:** `c ∈ H^T(ker Σ_η)` — recovered with 0 error from one record.
- **Finite:** `c ∈ ran H^T` but not exact — variance `v(c) > 0`, reduced to `v(c)/n` with `n` independent records.
- **Lost:** `c ∉ ran H^T` — error `∞` for every estimator and every `n`; `ker H` is irrecoverable from `y` alone.

The best linear estimator is the Wiener/Tikhonov solution `(H^T Σ_η^{-1} H + Σ_x^{-1}) x̂ = H^T Σ_η^{-1} y`; reduced-rank COSTAR is `D_r = G^{-1/2} [B]_r L^{-1}` with `B = G^{1/2} C_{eu} L^{-T}`, `L L^T = C_{uu} + λ I`; rank zero is per-row affine `a_i = C_{s_i y_i}/(C_{y_i y_i} + λ)`. The exact algebraic invariants are `rank H`, `ker H`, `ran H^T`, and the quotient `domain / ker H`.

**(b) Exact source A ↔ target B match.**

- **Source A1 (`T_core` projection):** in each mode `i ∈ {1,2,3}`, selectors `Q_i : ℤ^{8×16}` and embeddings `P_i : ℤ^{16×8}` satisfy `Q_i P_i = I_8` and `P_i Q_i` fixes all 16 fractional vectors of mode `i`; the ambient flattening SNF is `(1^8, 0^8)`, so `ker Q_i` has dimension 8, `ran P_i` is a section, and `R_ℤ(T_B) = R_ℤ(T_core) = 17` (projection/embedding preserve integer rank, possibly killing a term). This is the exact noiseless observation `H = Q_i`, `η = 0`: the quotient is exactly recovered, the 8-dimensional kernel is lost, and the rank certificate is invariant.
- **Source A2 (`W_mem`, SpinorFlow):** fixed orthonormal `W_0` projects pooled features onto `S^255`; `W_0` is an orthogonal projection with kernel the orthogonal complement. The measured gate weights `g_s0 = 6.098`, `g_sK = 0.164` give the `37.2×` ratio; under the known contraction `λ_L = −0.2263`, this is consistent with inverse-variance weighting `g_d ~ 1/σ_d²` (prior finding). The exact claim that survives: the projection defines the observable subspace; anything in `ker W_0` is not recoverable by that readout. The `37.2×` ratio is not a recovery theorem.
- **Source A3 (`QLDPC` `P=127`):** `H_X, H_Z ∈ 𝔽_2^{508×1270}`; syndrome `s = H_X v` (or `H_Z v`); `rank H_X = rank H_Z = 508`; `k = 1270 − 508 − 508 = 254`; `ker H_X` has dimension `1270 − 508 = 762`; X stabilizers = `rowspace(H_Z)`, X logicals = `ker(H_X)/rowspace(H_Z)`. The syndrome map is the exact finite-field observation; the irrecoverable part is the stabilizer + logical coset. The weight-32 witness satisfies `H_X v = 0` and `rank(H_Z rows ∪ {v}) = 508 → 509`.
- **Source B (`LPI-411` Track A/B and `GPU_STRIKE11/12`):**
  - Track A `OPUS56_LPI411_INVERSE_THEORY.md`: exact 3-class theorem, 8 mechanisms M1–M8, corrections to 10 brief statements; verified by `verify_inverse_theory.py` (86/86 exact `Fraction` checks per ledger; file hash `05f81c9b…`).
  - Track B `ASTRA_LPI411_INFERENCE_MAPPING.md`: 7 inference sites; tokenizer input aperture FAIL (metaphor kill: lossy normalization/truncation), RoPE dispersion FAIL, readout PASS scoped, residual depth PASS scoped, attention/KV PASS HIGH_LEVERAGE, quantized weight channel PASS HIGH_LEVERAGE, looped depth PASS scoped. Synthetic toy results: `raw 0.023169` vs `wiener 0.001750` KL (linear block), `raw 0.045621` vs `wiener 0.002110` (attention block), etc. (`toy_results.txt`).
  - `GPU_STRIKE11`: honest 3/3 preregistered FAIL; blinded audit PASS (R1=0, R2=0, R3=1); PR `kernels#77` (Draft) @ `9f0d1d49`, 25/25 CI.
  - `GPU_STRIKE12` `lens.json` (revision `d6a003a0`): Dory-2.0-4B v4 52-layer final residual, 2,048 tokens / 3,072 dim: `effective_rank = 1,427.3399463539938`, `energy_rank = 374.3884533521634`, `dark_fraction = 0.06747291962014922`; low-rank COSTAR `r16/r32` in-dist KL `0.052714 / 0.051830` vs raw `0.051950`, OOD `0.041030 / 0.042135` vs raw `0.039431` (overfit OOD); `diag_affine` in-dist PPL `21.0163 → 20.9666`, OOD `5.1309 → 5.1079` (but top-1 `87.99 → 87.30` in-dist, `93.36 → 93.02` OOD; KL OOD `0.039431 → 0.039905`). Prediction selection used calibration KL `costar_kl_r16 = 0.0217472`, `costar_kl_r32 = 0.0184889`.
- **Exact isomorphism:** all are instances of a linear map `H` and the kernel/quotient decomposition. T_core is the noiseless exact retraction (`H = Q_i`, section `P_i`, kernel dim 8, rank preserved); QLDPC is the `𝔽_2` syndrome map (`ker =` stabilizers, quotient `=` logicals, `k = 254`); LPI-411 is the general noisy inverse problem, where the exact operator is the Tikhonov/Wiener normal equation and the exact limit is `ker H`. The rank-zero affine correction (`diag_affine`) vs low-rank COSTAR is the rank-0 vs rank-r estimator distinction.

**(c) Anti-smuggling audit.**

- Do not claim "T_core's SNF proves a Wiener optimum" or "QLDPC decodes by Wiener filtering": the shared object is the linear observation `H` and its kernel/image; the estimators differ (exact retraction vs syndrome coset vs noisy MMSE).
- `W_mem`'s `37.2×` gate ratio is not evidence of semantic capacity; the prior sweep's variance-collapse caveat stands (`λ_L = −0.2263`, `Var(s^K) ≤ L² Var(s^0)`).
- `diag_affine` improved PPL but slightly worsened Top-1 and OOD KL; do not claim it dominates raw on every metric. The supported conclusion is "low-rank COSTAR overfits OOD; ship v4-Turbo as-is without post-hoc low-rank patches" (as recorded in `PI_IDEAS_LEDGER.md`).
- `GPU_STRIKE11`'s 3/3 FAIL is part of the evidence: the proposed observers did not meet all conditions on the real model, so any claim of a working medium inversion is `PARTIAL`/`FALSE_BEDROCK_SUSPECT`.

**(d) Bare-form transfer test — one unchanged falsifiable check + exact kill gate.**

- **Check:** (i) for `T_core`, verify `Q_i P_i = I_8`, `rank Q_i = 8`, `dim ker Q_i = 8`, and for random `z ∈ ℤ^{16}`, `x̂ = P_i Q_i z + (I − P_i Q_i) z` satisfies `Q_i x̂ = Q_i z` and `R_ℤ` preservation `17`; (ii) for `p127`, verify ranks `508/508`, `k = 254`, syndrome invariance under adding any row of `H_X`/`H_Z` stabilizers, and that the weight-32 witness is a genuine logical; (iii) for Dory v4, re-evaluate `raw` vs `diag_affine` vs `costar_kl_r16/r32` on the fixed in-dist and GSM8K OOD windows and check the ordering in `lens.json`.
- **Kill gate:** any nonzero vector `v ∈ ker H` that is exactly recovered from `y` (violates the kernel obstruction); any `rank`/`k` mismatch in the parity-check matrices; any low-rank correction that strictly beats `diag_affine` on both in-dist and OOD KL and PPL without calibration leakage (would kill the rank-zero-wins transfer); any `W_mem` gate ratio that is not within 2× of the raw variance ratio (prior sweep's kill gate).

---

### C6. `P=127` `[[1270,254]]` (`25 ≤ d ≤ 32`) & `k_LP = 2K` quotient law ↔ exact `𝔽_2` support-orbit pruning (`T_core` `357` orbits) & `A380592` tournament automorphism quotienting

**Verdict: ACCEPT (group-orbit reduction in exact search/counting).**

**(a) Bare operator / invariant / obstruction.**

Let a finite group `G` act on a finite set `X`, preserving the property being searched or counted. Then `|X| = Σ_{orbits} |O|`, `|O| = |G| / |Stab(x)|`. If `G` is a `p`-group, every non-singleton orbit has size divisible by `p`, so `|X| ≡ |Fix(G)| (mod p)` (_Burnside/Cauchy congruence_). For a search, one representative per orbit suffices. For a code, translation/reflection automorphisms reduce the syndrome/elimination search.

**(b) Exact source A ↔ target B match.**

- **Source A (`qldpc_break150`, T0):**
  - `P = 127` code: `n = 1270`, `k = 254`, `w = 8`, ranks `508/508`; `H_X` is a `4×10` monomial matrix over `𝔽_2[Z_127]` with block shifts; reflection `D(j,x) = (j ⊕ 1, h_{j//2} − x mod 127)` with phases `h = (81, 63, 125, 67, 87)`, `D² = 1` exchanges sectors → `d_X = d_Z`.
  - Exact exclusion through weight 24: Z search `6,019,124,458` branch-and-bound nodes in 30 partitions; direct X replay `6,117,625,409` nodes. Weight-32 witness: 5-block cofactor on blocks `{0,1,2,3,5}` weight `38`; toggling Z rows `13, 429, 244, 388` gives weights `38, 40, 40, 36, 32`; spans 9 blocks; rank `508 → 509`. Interval `25 ≤ d ≤ 32`; `kd²/n ∈ [125, 204.8]`; `d ≥ 28` would give `254·784/1270 = 156.8 > 150`.
  - Product factor: `20` cyclic layers of `41` bits, shifts `13^i mod 41`; exhaustive seed-orbit checks `222,436,611` (w6) and `1,597,882,383` (w8); classical factors `[820,41,300]`/`[820,40,280]`; symmetric HGP `n = 2N²`, `k = 2K²`, `kd²/n = (KD/N)² = (R²δ²/2)·n` (extensive in `n`). Scores: `[[1344800,3200,280]]` `313600/1681 ≈ 186.55562`; `[[1344800,3362,300]]` `225`.
  - `k_LP = 2K` quotient law: `166` probed instances (`142` LP + `24` HGP controls), held `142/142`; direct `Z_41` quotient `n = 32,800`, `k = 82` (w8) / `80` (w6), `d ≤ 300/280`, score ceilings `225.0000` / `191.22`; full quotient `n = 800` degenerates to `k = 2`, `d ≤ 20`, score `≤1`; all `49` `n ≤ 1600` LP instances with `k > 0` have verified score upper bound `≤ 47.0`; best pattern `(ℓ=4, e=1, K=1)` has `n = 32L`, `d_up = 4L`, score UB `= L` (Break-65 needs `L ≥ 65`, `n ≥ 2080`); best over `n ≤ 4000` grid is `109.0` at `ℓ=4, L=109, n=3488`.
- **Source B1 (`fmm_tcore_attack`, T0):** the `𝔽_2` lower bound `R_{𝔽_2}(T_core) ≥ 17` reduces the search for a weight-4 linear word to `68,040` matrix factorisations in `357` disjoint orbits under triples `(U,V,W)` of invertible maps satisfying `N(xU, yV) = N(x,y)W`. The verifier expands the orbits, checks all factorisations, and the remaining 30 maps fail the exact support test. The orbit reduction is what makes the exhaustive check feasible.
- **Source B2 (`portals_dec28/oeis_a380592`, T0):** `a(n)` counts assignments of `3^{n(n-1)}` double round-robin results with equal final points. Block rotations: partition teams into blocks of prime-power sizes, rotate each block independently; the acting group has prime-power order `p`, so non-singleton orbits have size divisible by `p` and `a(n) ≡ #fixed assignments (mod p)`. For a block of size `b`, fixed assignments have one outcome per nonzero cyclic distance; with `h` decisive distances each team earns `2(b−1)+h` internally with `C(b−1,h)2^h` choices. Consequences stated in the report: for prime `p`, `a(pk) ≡ a(k) (mod p)` unless `(−2)^k ≡ 1 (mod p)`, in which case `p | a(pk)`. Counts: `a(1..8)` published; verified `a(9) = 6939097800033895442470737`, `a(10) = 121040215950296718995771508111153`; computed `a(11) = 16892685077134956432626821285067206614729`, `a(12) = 22118931088839191026886066750466929317175259380715`; `11`-team run 18.006 s, `12`-team run 848.304 s / 4.52 GiB; 55 score coefficients reconstructed from five primes whose product `45671921168693645933699105804560590380377589537 > 3^90`; `300` rotation checks; `Blocks.lean` proves `internal_score` and `equal_scores_iff` (Init-only).
- **Exact match:** all three reduce exhaustive search/counting over a structured space to orbit representatives and fixed points under a finite group action: `Z_127` translation/reflection in qLDPC, `(U,V,W)` matrix-triple orbits in `T_core`, and prime-power block rotations in A380592. All also combine an exact computational search with an algebraic structure (cyclic layers, symmetry) that bounds the search.

**(c) Anti-smuggling audit.**

- Do not claim that the `P=127` exclusion is a Lean proof: the qLDPC report says "The checks are computational. No Lean tools ran"; the `CodingHomology` Lean package covers commutation and witnesses, not the exhaustive distance lower bound (T4 caveat in SOP27).
- Do not claim `kd²/n = 225` is a record: it is an extensive quantity; scale-invariant `kd²/n²` is `1.673e-4` for the giant vs `0.0909` for `[[1600,404,24]]` (543× worse); effective `Rδ` `0.0183` vs `0.426`; classical factor `[820,41,300]` is within ~1% of the Gilbert–Varshamov bound `H^{-1}(0.95) ≈ 0.369`. The report itself says "No length-constrained optimum or global record is claimed."
- Do not claim `k_LP = 2K` is a theorem of the delivered code: it is an exact empirical law verified in 142/142 parsed instances, with the algebraic reason (Künneth-type homology of a tensor product of chain complexes) identified in SOP27 as the formalization target. Also `d_lower` was explicitly `none` in the LP probe; only upper bounds from explicit logicals were certified there.
- You cannot infer a global `d ≥ 25` from the cofactor minimum 36: at `P=61` a weight-19 non-cofactor logical defeats the cofactor proxy (`math0#425`).

**(d) Bare-form transfer test — one unchanged falsifiable check + exact kill gate.**

- **Check:** (i) verify the 357 orbits in `fmm_tcore_attack/deliverable/data/orbits.json` are disjoint and total `68,040`; (ii) re-verify the A380592 congruence `a(pk) ≡ a(k) (mod p)` for the published/computed `a(n)` values and the `p | a(pk)` branch for primes `p` where `(−2)^k ≡ 1 (mod p)`, against `receipts/rotations.txt` and `tests/check.py`; verify the two independent counters agree on all 55 coefficients; (iii) verify the `P=127` reflection `D² = 1` on `H_X/H_Z`, ranks `508/508`, `k = 254`, and the weight-32 witness; (iv) re-run `k_LP = 2K` on the 166 recorded instances.
- **Kill gate:** any overlapping orbit or orbit-count mismatch; any congruence counterexample in the checked range; any weight `≤24` logical at `P=127` (would kill the `d ≥ 25` lower bound and the candidate Break-150 path); any LP instance with `k_LP ≠ 2K` when both factor kernels are equal; any score claim that reports `kd²/n` without `n` and the scale-invariant ratio.

---

### C7. Wild-card: "Rank is basis- and field-dependent, and spectral rank does not predict decision rank" — `GPU_STRIKE12` residual spectrum, `TRIAD-GAUGE` `N*`, `T_core` ring rank, `LPI-411` diagonal vs COSTAR

**Verdict: ACCEPT (wild-card cross-pillar braid).**

**(a) Bare operator / invariant / obstruction.**

For a matrix/covariance `C = Σ_i λ_i u_i u_i^T` (or a tensor `T`), the following invariants are distinct and non-interchangeable:

1. **Spectral effective rank** `exp(H(λ/Σλ))`, **energy rank** `r_99`, **participation ratio** `PR = (Σλ)^2/(d Σλ^2)`.
2. **Exact algebraic rank/term rank over a ring `S`**: `R_S(T)` for `S = ℚ, ℤ, ℤ[1/2], 𝔽_2, 𝔽_3`.
3. **Decision rank** `N*` = minimal number of probes/anchors such that a task-level estimator (e.g. Procrustes) is exact on held-out items.
4. **Correction rank**: rank `r` of an additive correction built from paired observations; rank 0 = per-channel diagonal affine `a_i x_i + b_i`.

**(b) Exact source A ↔ target B match.**

- **Evidence A (`gpu_strike12.../deliverable/results/lens.json`, SHA `b0b740fa…`, revision `d6a003a0`, observed 2026-12-28):** Dory-2.0-4B v4 full 52-layer final-state residual, 2,048 tokens, 3,072 dim: `effective_rank = 1,427.3399463539938`, `energy_rank = 374.3884533521634`, `dark_fraction = 0.06747291962014922`; leading singular values `299.38, 244.51, 179.77, 154.30, 121.92, …`. Correction comparison (evaluation in-domain / OOD):
  - raw: KL `0.051950 / 0.039431`, PPL `21.0163 / 5.1309`, top1 `87.988 / 93.359`;
  - `diag_affine`: KL `0.051856 / 0.039905`, PPL `20.9666 / 5.1079`, top1 `87.305 / 93.018`;
  - `costar_kl_r16`: KL `0.052714 / 0.041030`, PPL `20.912 / 5.169`;
  - `costar_kl_r32`: KL `0.051830 / 0.042135`, PPL `20.873 / 5.178`;
  - `after_teacher_bytes = 0`; selected correction `costar_kl_r32` by calibration KL (`0.018489` vs `0.021747` for r16). Low-rank improves in-dist PPL but **worsens OOD KL/PPL**; diagonal improves PPL on both but slightly worsens OOD KL and top-1. Ledger conclusion: ship v4-Turbo as-is without post-hoc low-rank patches.
- **Evidence B (`TRIAD-GAUGE`, prior sweep receipt `02238b86…`, Qwen2.5-1.5B final residual, `d=1536`, 4,096 positions):** uncentred `PR = 2.776`, `r_99 = 894`; centred `PR = 20.216`, `r_99 = 1,120`; first perfect Procrustes probe count `N* = 1024`; shared `W_0` `640/640` at `N = 0`; raw top-1 `4/640`.
- **Evidence C (`T_core`):** `R_{ℤ[1/2]} ≤ 16` and rational/`𝔽_3` ranks in `[14,16]`, but `R_{𝔽_2} = R_ℤ = 17`; SNF `(1^8,0^8)`; slice determinants are absolutely irreducible octics; centroids and pair nuclei scalar, derivation algebra zero. The same tensor has different ranks depending on the ring, and its 16-term dyadic decomposition is not an integer decomposition.
- **Evidence D (`LPI-411`, Track B §2):** reduced-rank COSTAR fit `D_r` vs rank-zero per-row affine; the exact excess penalized loss is the sum of squared singular values beyond `r`. `GPU_STRIKE11` 3/3 preregistered FAIL; `GPU_STRIKE12` low-rank OOD overfit; `diag_affine` improves PPL.
- **Evidence E (`Lubell`):** the extremal family is sparse (n+1 sets), and the LYM layer potential (not the covariance spectrum) gives the exact bound; the number of families above one (`6, 20, 50` for n=4,5,6) is determined combinatorially.
- **Exact match:** all are instances of the same failure of proxies: spectral/energy rank is not the exact ring rank and not the decision rank; an estimator of rank `r` can fit calibration but not generalize OOD; diagonal (rank-0) corrections are a separate hypothesis class with different variance.

**(c) Anti-smuggling audit.**

- Reject "PR = 2.776 means 3 probes" (previous sweep R1): `r_99 = 894`, `N* = 1024`.
- Reject "effective rank 1,427 means rank-1,427 correction is good": COSTAR r32 selected on calibration KL `0.018489` overfits OOD (`KL 0.042135 > raw 0.039431`).
- Reject "`diag_affine` dominates raw on every metric": it lowers PPL in-dist/OOD but raises OOD KL (`0.039905 > 0.039431`) and lowers top-1 both splits. The honest statement: diagonal is much less prone to OOD overfit than rank-16/32, not that it is universally better.
- Do not transfer the `LPI-411` equivalence of exact/finite/lost to tensors without `H`: T_core's exact noiseless projection is a special case (C5).

**(d) Bare-form transfer test — one unchanged falsifiable check + exact kill gate.**

- **Check:** (i) compute `effective_rank`, `energy_rank`, `PR`, exact `𝔽_2`/`ℚ` ranks, and `N*` for Dory/Qwen residuals; test whether any spectral measure predicts `N*` within 2× across layers; (ii) on fixed in-dist and OOD windows, compare raw vs `diag_affine` vs COSTAR `r ∈ {0,4,8,16,32}` on KL, PPL, top-1; (iii) for `T_core`, check `R_{ℤ[1/2]} ≤ 16 < R_{𝔽_2} = R_ℤ = 17` with explicit decompositions.
- **Kill gate:** any layer where `N* < r_99` with perfect retrieval, or where `PR` predicts `N*` within 2× (would kill the spectral-proxy-rejection); any low-rank correction that beats `diag_affine` on both in-dist and OOD KL **and** PPL (would kill the rank-0-wins transfer); any 16-term integer decomposition of `T_core` (kills the ring-rank separation).

---

### 2.8 Additional audited findings (exact anchors, not promoted to top 7)

- **Play 1 final numbers (`evidence/smoke.json`):** reasoning: Reasoning Turbo `36.584109 tok/s`, `0.506404 tok/J`, `350` samples, max gap `10.0965 ms`, peak `3,962.9375 MiB`, `75°C`, mask `1028`; Reasoning Suffix-PLD `36.471012 tok/s`, `0.458259 tok/J`; Code Turbo `36.104118 tok/s`, `0.493688 tok/J`; Code Suffix-PLD `69.770676 tok/s`, `0.890357 tok/J`, `183` samples, `15` blocks, `104/105` proposed, `1` rejected, `78°C`, mask `4`. Peak board memory `3.89154 GiB` vs `5.8 GiB` limit; allocator peak `3,538,855,936` bytes; verifier state `430,424,064` bytes (`410.48 MiB`); draft weights `0` bytes; post-exit `2 MiB`.
- **Play 1 historical benchmark (`ASTRA_PLAY1_REPORT.md`):** Turbo `36.885 tok/s`, `0.5401 tok/J`; Suffix-PLD `59.458 tok/s`, `0.7823 tok/J`; parity `2,304/2,304`; v4 reference `19.574 tok/s`, `0.2665 tok/J`. HF README: `36.885 tok/s`, reference `19.574`, `59.458` Suffix-PLD. The smoke run (`36.584`) is a separate staging run; do not conflate.
- **Play 3 core null and power:** null mean `2.8125% ± 2.0373 pp`; D−five = `97.1875 pp`; abstentions `52/54/53/55/53` of 64; D `65.2667 W` vs five `77.5305 W`; A/B `77.09/77.14 W`; raw `throttle_mask` values D `1028`, others `4` (bit semantics not locally decoded).
- **Play 3 rank/refresh/corridor:** rank 38/38 settings; Walsh 54 zero / 16 magnitude-16; refresh `3.69552 → 2.95e-15` at powers 3→4, `3.75847 → 1.65e-14` at 4→5; corridor 36 `(b,h)` combinations, median edit `7.9235 µs`, 100 rounds; graph 144 stores / 1,964 facts = `847,872` bytes RSS (`0.809 MiB`), `0` GPU bytes.
- **QLDPC `k_LP=2K` probes:** 166 instances; `k_LP = 2K` held `142/142`; direct `Z_41` quotients `n = 32,800`; full quotient `n = 800` degenerates `k=2, d≤20, score≤1`; `n≤1600` LP instances with `k>0`: all `≤47.0`; best `n≤4000`: `109.0`.
- **A380592:** congruence `a(pk) ≡ a(k) mod p` unless `(−2)^k ≡ 1 mod p` then `p | a(pk)`; `log a(n)=n(n−1)log 3 − O(n log² n)`; Lean `Blocks.lean` proves `internal_score` and `equal_scores_iff`; counts `a(1..12)` as in C6.
- **EIM-1 gaps:** the 39 `COMPLETELY_MISSING` items from the earlier audit are now `39 → 3` without a Lean proof (22 core statements in Lean, 14 partly in Lean, 3 none: E24 Lambert-W needs real analysis, E35 variance bounds need real analysis, E69 is a permutation test on archive data). Q1 twenty-digit bracket of `γ_3` is Python-only (depth 161), not Lean. `26/27` fails, `27` is first failing denominator.
- **Audit trail caveats:** `fmm_ternary_search/BLINDED_AUDIT_PLAY2_FMM.md` verdict was **FAIL** (`R1 = 1`: `deliverable/results/prose.log:3` leaked `../ASTRA_PLAY2_FMM_REPORT.md`, `ASTRA`, `PLAY2`); `NANO_SHIP_PLAY2_FMM_RECEIPT.md` records remediation (prose.log regenerated `0/0`, leak scan 0 hits, 85/85 SHA OK, PR #438 CI green at `d1d6bd64…`). The audited source package's current `results/prose.log` needs a fresh read to confirm; this sweep did not re-run the audit. Blinded audits for `fmm_tcore_attack`, `qldpc_break150`, `opus56_open_conjectures` had no verdict at cutoff.

---

## 3. Tangential Aperture (`SOP-28`) — Orthogonal Pillar Transfers

Top-2 active clusters: **(1) SM 86 / Apple Silicon inference and quantization kernels** (Play 1, Play 3, Dory v4-Turbo, LUT-4, Ozaki); **(2) Pure Math / Lean / FMM / Lubell / qLDPC / EIM-1** (Play 2). The following transfers deliberately bridge to orthogonal pillars: Apple Silicon/Metal hardware, Classical Combinatorics/Verification, Bayt al-Hikma/audit protocol, and Lean SFT.

### T1. Apple Silicon `kernels#51` +128 B row-stride padding / 4096 B aliasing cliff ↔ SM 86 `chunk_lut4_gemv.cu` shared-memory bank layout

- **Bare operator.** A 2D array with row stride `S` bytes and a power-of-two cache/bank count maps row `r` to set/bank `(r·S) mod M`. When `S` is a multiple of `M`, all rows collide in the same set/bank; adding padding `+128 B` changes the stride to `S + 128`, breaking the aliasing. The same computation applies to SM 86 shared-memory banks (32 banks × 4 B = 128 B per bank row): a stride that is a multiple of 128 B gives a 32-way conflict; a padded stride gives distinct banks.
- **Source A (T0):** `PLAY3_ORDA_ASKA_HARVEST.md` §1.7 citing `Moissanite-Labs/kernels#51` head `25447b817c45`: M1 Max `+128 B` row-stride pad fixes the 4096 B aliasing cliff (FP64 `dgemm` −28.8% → +40.5% restored; FP32 `sgemm` −27.9% → +45.3%). `weft-loom#54` M1 Max telemetry: 8 KB L1, SLC plateau `330–345 ns`, DRAM `~465 ns`, AMX 3-cluster topology P0=1.30 TF, P1=2.50 TF, E-AMX 2.74 TF; 25–36% 4096 B row-stride cliff.
- **Source B (T0):** `play1.../v4_turbo/chunk_lut4_gemv.cu` uses `__shared__ half2 pairs[256]` (1,024 B) and `__shared__ float code[16]` with the comment "The 16 aligned words occupy distinct banks. Equal addresses broadcast."; `project.cu` similarly uses `__shared__ half2 pairs[256]` and eight-row reuse. Current measured SM 86 optimum: `chunk_lut4` 0 mismatches at widths 4/6/8, 2.48–2.86× serial speed; peak 3.89154 GiB; Dory v4-Turbo 36.885 tok/s / 0.5401 tok/J benchmark.
- **Anti-smuggling.** The M1 Max row-stride cliff is a cache/SLC set-aliasing phenomenon; SM 86 shared-memory bank conflicts are a bank-level phenomenon. The transfer is the general stride-aliasing operator (`gcd(stride, M)`), not that Apple7's numbers equal SM 86's. `kernels#51` also falsified `MTLBuffer` compute compression (128 MB = 302–352 GB/s, GFX DCS RD = 1.0000015× on Private) and only verified the padding rule.
- **Check + kill gate.** On RTX 3080, run `chunk_lut4_gemv.cu` / `project.cu` with row strides `S ∈ {64, 96, 128, 160, 192, 256}` bytes and measure effective GB/s and latency on identical shapes; compute `gcd(S, 128)` and test whether performance follows bank conflicts. Kill gate: if no measurable degradation (>5%) at `S = 128·k` vs padded stride, report no bank-conflict effect and do not claim the transfer; if padding degrades parity or any bit-level output differs, reject the kernel change.

### T2. OEIS A380592 two-oracle CRT protocol + Lean `Blocks.lean` ↔ our verification-swarm methodology (Bayt al-Hikma / Classical Combinatorics / Lean SFT)

- **Bare operator.** For a finite integer count `N` bounded by `B`, computing `N mod m_1, …, mod m_k` with `∏ m_i > B` and reconstructing by CRT determines `N` uniquely. Two implementations with disjoint state encodings/transitions agreeing on all residues and all small cases is an independent correctness certificate. Separately, a Lean theorem can certify the algebraic block criterion while the numerical run remains a computation receipt.
- **Source A (T0):** `portals_dec28/oeis_a380592/deliverable/RESULTS.md`: direct C++ program `count.cpp` counts completions from sorted point requests; independent `forward.cpp` tracks points earned and counts prefixes modulo five primes `2147483647, 2147483629, 2147483587, 2147483579, 2147483563` (product `45671921168693645933699105804560590380377589537 > 3^90`); the two programs agree on all 55 score counts through ten teams; `a(9)` and `a(10)` match the claimed values exactly (difference and XOR zero); `a(11)` and `a(12)` computed at 18.006 s and 848.304 s; `Blocks.lean` proves `internal_score` and `equal_scores_iff`; exhaustive checks at n=1..4 (1, 9, 729, 531,441 assignments) and no-draw counts match A007080 through 12 teams.
- **Source B (T0):** our Play 2 verification packages use the same architecture: an Init-only Lean proof of the structural theorem plus an independent exact-integer/Fraction Python verifier (e.g. `LubellRigidity/src/verify_independent.py`, `Eim1Cert/verify/verify_eim1.py` 24 checks + 50 mutants, `fmm_tcore_attack/tests/verify.py` 38 checks, `fmm_ternary_search/src/verify.py` SHA `32d38397…`, `qldpc_break150/src/verify.py`), with numerical computations explicitly distinguished from Lean (`qldpc` "No Lean tools ran"; A380592 "The orbit argument and the numerical computations are separate from this formal proof").
- **Anti-smuggling.** CRT proves uniqueness modulo the product; it does not prove the DP algorithm matches the mathematical definition beyond the checked residue range and small cases. `Blocks.lean` proves only the block score formula/criterion, not `a(n)`.
- **Check + kill gate.** Re-run `tests/check.py` in three modes and verify the five-prime reconstruction of all 55 coefficients; verify Lean `Blocks.lean` (`lean src/Blocks.lean`) exit 0; verify our Play 2 Python verifiers in three modes and compare their output hashes (EIM-1 recorded `12c3e9a5d9e1e42d2bb413da63a913911a9f34c0e7bd4ee27aa72bb48468b285`). Kill gate: any mismatch between the two A380592 programs, any CRT product ≤ `3^90`, any failing Lean `Blocks.lean`, or any verifier mode producing different output → reject.

### T3. `aurel` paired color-reversed sealed-weight match protocol (`verify_match.py`, stdlib) ↔ our paired-arm evaluation and blinded-audit protocol

- **Bare operator.** For a stochastic or paired comparison, predetermine a set of paired items (openings), run each item in both orders (colors reversed), record outcomes, compute paired differences and a paired confidence interval; freeze the model/weights by SHA-256 before the run; replay every outcome with a zero-shared-code stdlib verifier.
- **Source A (T0):** `WissiW/aurel` README: `weights/aurel.q8` SHA-256 `a4c566ff5e87becccba6cb5a5d852366d7f3c92b87c614cd58f4ff2b1c272527`, 1,000 fresh canonical 8-ply openings (seed `20261228`, 16-way symmetry-disjoint from development suites), each played twice with colors reversed = 2,000 games; sealed result `962W-124D-914L = 51.20%`, paired 95% CI `[50.051%, 52.349%]`; solver-off 200 games `91W-22D-87L = 51.00%` CI `[47.892%, 54.108%]`; `scripts/verify_match.py` stdlib-only replays all 2,200 games from the initial board under WOF rules and recomputes score + paired CI in 2 s.
- **Source B (T0):** our Play 3 paired arms A/B/C/D/rename/random/S1–S5 with the same frozen 4B checkpoint, `144` stores / `1,964` facts, paired seeds; Play 1 parity checks `2 × 128 × 131,072` values max logit diff `0.0`, `256/256` greedy tokens, `104/105` suffix proposals; Lubell parity table `282` rows checked by the Lean kernel (`203` legal, `79` not legal); blinded audits with explicit `R1/R2/R3` counts and SHA-256 manifests.
- **Anti-smuggling.** aurel's pairing controls color bias on a zero-sum game; our paired arms control for run-order and prompt effects. The statistical object is paired differences; the interval is not a proof of population optimality (aurel's first card itself says "Equal clock is not equal hardware").
- **Check + kill gate.** Freeze a checkpoint hash, generate paired prompts/openings disjoint from calibration, run both orders, replay all decisions with a stdlib verifier, and compute paired CI; kill gate: any unpaired item, any hash mismatch, or any replay mismatch rejects the evaluation; no claim from a single-order run.

### T4. LyLyTM `lubellposet-lab` exact-Fraction census orbit classification ↔ our `LubellRigidity` equality classification and `2^n−2n−2` above-one count

- **Bare operator.** For a family of subsets `F`, classify by the intersection parameter set `T` under the `S_n` action; count orbits via the exact census; cross-check branch-and-bound maxima against a formal proof.
- **Source A (T0):** `portals_dec28/interpose_receipts/readme_LyLyTM_lubellposet-lab.md` and `PORTALS_DEC28_EXCAVATION.md`: MIT, Python stdlib `fractions.Fraction`; branch-and-bound proves max `7/6, 11/10, 16/15` for `n=4,5,6`; author bound `1+1/(n+2)` sharp only at `n=4` (gap `(n−4)(n+1)/(n(n−1)(n+2))`); extremal families exactly `n(n−1)` at n=5,6 in two `S_n` orbits of `C(n,2)` each, general family `F_T =` singletons of `T` + `{T}` + co-singletons `{[n]\{q}: q ∉ T}` with `λ(F_T) = 1 + 1/C(n,|T|)`; n=6 second value `21/20 = 1+1/C(6,3)` with 20 families; n=4: 374/16,384 legal; n=5: 11,479/2^30; n=6: 7,977,308/2^62.
- **Source B (T0):** `LubellRigidity`: `lubell_gt_one_iff` gives exactly `F_M` for `2 ≤ |M| ≤ n−2`; `lubell_famM` weight `1 + 1/C(n,|M|)`; `lubell_eq_max_iff` maximum iff `|M| = 2` or `n−2`; `second_value` `1+1/C(n,3)` for `n ≥ 6`; Python verifier counts above-one families `6, 20, 50` at n=4,5,6 = `C(n,2)+C(n,n−2)+C(n,3)` for n=6 (`15+15+20`) and `2^n − 2n − 2` (6, 20, 50). For n=6 the Lean kernel checks 282 parity rows (203 legal, 79 not legal).
- **Anti-smuggling.** LyLyTM's lab did not read the source paper's full text (README says abstract only) and did not prove n≥7; our Lean proof covers all n. The lab's `F_T` is the same family shape as our `famM M`; do not claim our proof derives from the lab (independent).
- **Check + kill gate.** Cross-check the exact list of `F_M` families for n=4..6 against the lab's orbit census: n=4 should have 6, n=5 20, n=6 50 above-one families, and the extremal (weight-max) counts should be `n(n−1)` for n=5,6 (20 and 30). Kill gate: any count mismatch between our verifier and the lab's census, any above-one family not of the form `F_M`, or any legal family with weight > 1 not listed → reject the equality classification.

---

## 4. Top 3 Rejected / False Analogies (Law-4 / Law-5 Filtering)

### R1. "`kd²/n = 225 > 150` (giant HGP code) is an in-track Break-150 qLDPC breakthrough"

- **Why it sounds right:** the delivered code `[[1344800,3362,300]]` has exact distance certification and `kd²/n = 225`, far above the `150` target and `[[1600,404,24]]`'s `145.44`.
- **Exact minimal counterexample:** for every symmetric HGP of a classical `[N,K,D]` code, `n = 2N²`, `k = 2K²`, `d = min` classical distance, so `kd²/n = (KD/N)² = (R²δ²/2)·n` is linear in `n`. The delivered code is at `n = 1,344,800` (840× larger than `1600`). Scale-invariant diagnostics: `kd²/n² = 1.673e-4` vs `0.0909` for `[[1600,404,24]]` (**543× worse**); `kd²/n^{3/2} = 0.194` vs `3.636` (**18.7× worse**); effective `Rδ = 0.0183` vs `0.426` (**23× worse**). Its classical factor `[820,41,300]` has `R = 0.05`, `δ = 0.366` vs Gilbert–Varshamov `H^{-1}(0.95) ≈ 0.369` — random-grade. `SOP27_WHY_PEEL_PLAY2_QLDPC.md` §2 (T1–T4) also shows all 49 probed `n≤1600` LP quotients have score UB `≤47.0`; the score-preserving `Z_41` quotient is `n = 32,800`, still 20.5× over the `1600` cap, and the full quotient `n=800` degenerates to score `≤1`. The qLDPC report itself says: "No length-constrained optimum or global record is claimed."
- **Kill gate:** if a future code with `kd²/n > 150` at `n ≤ 1600` is certified, then (and only then) treat it as an in-track advance; raw `kd²/n` above 150 at unbounded `n` is not a breakthrough.

### R2. "The RNE free-alphabet classification's `202/202` F1/N1 hits mean quantized LLM inference will diverge / the LUT-4 alphabet is unsafe"

- **Why it sounds right:** `kernels#64` Theorem 1 says a set of FP16 values is free (all serial RNE addition orders agree across one power-of-two spacing doubling) only if it contains no zero, mixes no signs, and avoids 17 patterns (F1–F10, N1–N7). Every one of the 202 LUT-4 codebooks mixes signs, so 202/202 hit F1 and N1 (`alphabet.json`; F3=79, F4=6, all others 0).
- **Exact minimal counterexample:** the live `chunk_lut4_gemv.cu` / `project.cu` kernel accumulates products in FP32, and the measured serial FP32 replay matched the exact integer oracle on **0 of 258,560** mismatches (ordered pair + offset tests, offsets `[−6,−1,0,2,6]`), with max absolute logit difference **0.0** over `1,048,576` prefill logits and over `2×128×131,072 = 33,554,432` logits in Play 1's smoke test, and `256/256` greedy IDs matched. The algebra: FP16×FP16 products have ≤ 22-bit significands, exactly representable in FP32 (24-bit significand); when every partial sum is exactly representable in FP32, addition is commutative and associative, so reduction order cannot change the result. The K2 classification is about the **serial FP16-grid sum map** (11-bit significand, one spacing doubling), not about FP32-accumulated GEMV. Play 3 `SOP27` PEEL 1 documents this as T2 basis swap; the scorecard honestly reports the alphabet gate KILLED while the kernel parity is 0.0.
- **Kill gate:** any input and reduction order in the actual kernel producing a nonzero logit diff or greedy flip falsifies the "non-transfer" claim and would make the K2 gate fatal for this kernel. Conversely, a proof that all partial sums in the kernel's reduction tree stay in FP32's exact range would promote the measurement to a theorem.

### R3. "The Play 3 graph layer's overhead caused the 0.899× mixed throughput, and the +24.1% ans/J is an algorithmic efficiency gain"

- **Why it sounds right:** D added a router, a graph, and 96 input tokens per structured query; mixed `D/B = 0.899326` tok/s and `0.899775` tok/J (PARTIAL decisions), while the compact core D reported `36.781 ans/J` vs five-pass `29.631 ans/J` (+24.1%).
- **Exact minimal counterexamples:**
  1. **Throughput:** Arm C (lexical retrieval, no router, no graph, no certificate, same +96 tokens per structured query) ran at `6.1679 tok/s`, `111.058 s`, versus D's `6.1713 tok/s`, `110.997 s`. The two-parameter model `T(N_in) = N_in/1,237.2 + 58.52 s` predicts A `99.82 s` vs measured `99.753 s`, C `111.00 s` vs `111.058 s` (≤0.07 s). The gap is the 13,824 injected prefill tokens (`144 × 96`, +27.05% input volume) at `p = 1,237.2 tok/s`; router cost is `2.117 µs × 144 ≈ 0.30 ms` and graph updates `7.9235 µs × 8 ≈ 0.063 ms`, <0.004% of the gap. On total-token throughput D is `65,608/110.997 = 591.1 tok/s` vs B `51,784/99.823 = 518.8 tok/s` (D = 1.139× B); `output-only` tok/s is the basis of the 0.899.
  2. **Efficiency:** `36.781 / 29.631 = 1.2413 = 1.0450 (ans/s ratio 2,400.60/2,297.30) × 1.1880 (power ratio 77.5305/65.2667 W)`. Arm B (52.23% early exit, no graph work) drew `77.14 W`, essentially identical to always-4-pass A's `77.09 W`; D's window recorded `65.27 W` and `throttle_mask = 1028` vs `4` for the others (bit semantics not decoded). Under the standing "uncontrolled laptop / energy readings not guaranteed consistent" disclaimer, the `+24.1% ans/J` is `FALSE_BEDROCK_SUSPECT`; the robust claim is `+4.50%` ans/s from adaptive+memory vs five-pass.
  3. The projected `≥1.20×` tok/s by removing fact tokens from the prompt is also `FALSE_BEDROCK_SUSPECT`: it requires the count `F` of fact tokens in B's prompts, which is not in the receipts (`SOP27` PEEL 2 Layer 4). The parity bound (`N_in,D ≤ 51,099`) needs no new data; the 0.95× gate needs `N_in,D ≤ 54,367` (an 8-token witness).
- **Kill gate:** if an interleaved, thermal-matched rerun collapses `ans/J` toward the `+4.5%` ans/s gap, the power-window explanation is confirmed; if router+graph overhead is shown to be >1% of the wall-time gap by instrumented timing, the "prefill volume" explanation is refuted. Any claim of `1.20×` must first measure `F` and re-run with facts removed from prompts.

### Additional filtered items (not counted in top 3)

- **"Sharp Lubell Conjecture 1.5 maximum is our first proof"** — REJECTED: at least three public written proofs exist before ours: `Matthew-Eucaristo/math-problems` (2026-12-26, `problems/sharp-lubell-legal`), `Infinilux/xiaoti-kuangzuo` (2026-12-27, `adjacent-math/strong-lubell-2-plus-1`), and `LyLyTM/lubellposet-lab` (2026-12-23, exact n=4,5,6). Our novelty is the complete Lean proof about actual families, `lubell_gt_one_iff`, `second_value` for n≥6, and `whole_lattice`.
- **"`R_{ℤ[1/2]}(T_core) ≤ 16` implies a 48-term integer ⟨4,4,4⟩ scheme"** — REJECTED by C1: `R_{𝔽_2}(T_core) = R_ℤ(T_core) = 17` and fixed 32 integral terms force `32 + 17 = 49`.
- **"The `37.2×` gate ratio proves `W_mem` semantic memory capacity"** — REJECTED (prior sweep): consistent with inverse-variance weighting under contraction `λ_L = −0.2263`; paraphrase recall `93.8%` was fit on 32 pairs and degrades at `D=960` with unscaled `wd_q`.
- **"`PR = 2.776` implies `N* ≈ 3` Procrustes probes"** — REJECTED (prior sweep): `r_99 = 894`, `N* = 1024`.
- **"EIM-1 results are new theorems"** — NOT CLAIMED by the package itself: its README says "none of the results is claimed as new"; the package certifies previously unpublished proofs.
- **"Play 3 router's interaction-order support count is a certified theorem application"** — REJECTED by `RESULTS.md`: "Logits need not satisfy the balance hypotheses of the interaction-order result. This signal is heuristic."

---

## 5. Top 5 Highest-`+EV` Next Strikes (Model-Routed per PI Priority Stack)

### S1 (Opus 5.6, pure math/Lean — strictly H4-clean, 0 ML/RL/LLM/quant/inference). Finish `fmm_rigidity_lean`, then formalize `T_core` rank-17 and the `k_LP = 2K` Künneth law in `Init`-only Lean 4.37.1

- **Exact target:**
  1. **Repair and complete** `scratch/sprint_dec24/play2_open_frontier/fmm_rigidity_lean/work/pkg/FmmRigidity/` (12 modules, 2,368 lines). Current failures at `12:09`: `Bipartite.lean:82:30` (`cnt_split` `rfl` cases), `Matrix.lean:21` (unused section variable in `Mat.ext`), `Rational.lean` (unsolved goals lines 32, 35, 37, 84, 87, 95, 98, 154, 162, 187; unused simp args lines 33, 96, 98, 135, 136). Required output: `lake build --wfail` RC=0, `leanchecker --fresh` RC=0 on all modules, `apros --dupes --strict` 0/0, `deliverable/README.md` + `PR_BODY.md` + `SHA256SUMS`, report `OPUS56_PLAY2_FMM_LEAN_REPORT.md` (prompt SHA `c5ddd086…`). Main theorems from the brief: `six_word_trace_gauge_invariant`, `integral_pair_has_int_trace`, `biregular_conflict_bound`, `q444_satisfies_brent`, `q444_conflict_edges_nonint`, `q444_biregular`, `q444_integrality_rigidity_32`, `q444_equality_unimodular`.
  2. **Formalize `T_core`** from `fmm_tcore_attack/deliverable`: `R_{𝔽_2}(T_core) ≥ 17` (the 357-orbit / 30-case certificate can be exported as a kernel-checkable proof or a Lean-verified orbit enumeration), `R_ℤ(T_core) = 17` from the integer witness, and the unimodular projection/embedding preservation (`Q_i P_i = I_8`, SNF `(1^8,0^8)`). Narrower first lemma: `integer17.txt` sums to `T_core` and `R_{ℤ[1/2]}(T_core) ≤ 16` are already finite kernel checks.
  3. **Formalize `k_LP = 2K`** as a chain-complex Künneth theorem over `R = 𝔽_2[t]/(t^L−1)` for `H_X = [A⊗I | I⊗B]`, `H_Z = [I⊗B^T | A^T⊗I]` (CodingHomology `definition#63` already has 928 Init-only theorems): prove `k = 2·dim ker E(A)` when the expanded factor kernels have equal dimension, contrasting HGP's `k = 2K²`.
- **Why highest +EV:** the FMM rigidity theorem is the one Play 2 pure-math package still failing to build; `T_core` has the cleanest exact new invariant in the window; `k_LP = 2K` is the exact mechanism explaining why the giant qLDPC scores do not shrink. All are pure linear algebra / homology, H4-clean.
- **Deliverable paths:** `scratch/sprint_dec24/play2_open_frontier/fmm_rigidity_lean/`, then `Foundation-0/math0` PR against `studies/fmm-integrality-rigidity/` (existing `math0#438` @ `d1d6bd64…`); `T_core` and qLDPC modules as follow-on studies.
- **Kill gate:** any `sorry`, `admit`, `Classical.choice`, `native_decide`, `Lean.ofReduceBool`, custom axiom, or `leanchecker --fresh` nonzero → reject. Any definitional mismatch between the Lean `q444` encoding and `q444.json` (e.g. term count ≠48, Brent equations failing) → reject. For `k_LP = 2K`, any LP instance with equal kernel dimensions and `k_LP ≠ 2K` → kill the theorem.

### S2 (Astra 6.3, ML/GPU/Systems). 3-term Ozaki FP16 tensor-core path for `chunk_lut4_gemv` / projection GEMV on RTX 3080 SM 86, bit-exact against v4-Turbo

- **Exact target:** implement a standalone `ozaki_fp16_gemv.cu` (or add a `PAIR_TABLE`-style branch to `chunk_lut4_gemv.cu`) that splits each FP32/BF16 operand into three FP16 slices (`A = A_1 + A_2 + A_3`, `B = B_1 + B_2 + B_3`) and computes `AB = Σ_{i,j} A_i B_j` with FP16 tensor-core MMA and FP32 accumulation, then compares against the existing FP32 `fmaf` order in `v4_turbo/chunk_lut4_gemv.cu`. Required measurements on RTX 3080 Laptop GPU (SM 86, 8 GiB): (i) max absolute logit difference over the two fixed prompts (`2 × 128 × 131,072` values, Play 1's check) and greedy ID match over `256` steps; (ii) suffix-PLD acceptance `104/105` preserved; (iii) tok/s and tok/J vs v4-Turbo (`36.885 tok/s / 0.5401 tok/J` benchmark; smoke `36.584/0.5064`); (iv) peak board memory ≤ `5.8 GiB` and NVML ≥99 Hz, max gap ≤50 ms.
  - **Note on the LUT-4 side:** `SphereMap v4-Turbo` LUT-4 has no residual bit-planes; the tensor-core question is whether the 16-centroid `half2` pair table and per-group scale can be fed to FP16 MMA without changing the 0.0 parity. Any "bit-plane" redesign is a new quantization design, not an existing v4-Turbo mechanism.
- **Why +EV:** the aurel README claims a 3-term Ozaki FP16 kernel gave `+66.7%` visits and `50.75%` vs `46.75%` on its 400-game suite; if a 3-term FP16 path can raise SM 86 GEMV throughput without changing a single logit, it directly improves the already-shipped `Dory v4-Turbo` engine. If it cannot beat the current path, that is an exact negative result for the SM 86 LUT-4 kernel.
- **Deliverable path:** `scratch/sprint_dec24/play1_dory_v4_turbo_release/` follow-on (`github_engine_pkg/v4_turbo/`), with a report and GPU_STRIKE13-style receipt; do not disturb the frozen `kernels#78` release.
- **Kill gate:** any `max |Δlogit| > 0` over the 33,554,432-value check, any greedy token flip, any suffix-PLD acceptance below `104/105`, any tok/s regression below `1.0×`, or peak memory > `5.8 GiB` → reject and keep the current FP32 path.

### S3 (`orda-aska`, Apple Silicon M1 Max ping-pong). Answer `weft-loom#88` items 1–5 with exact numbers and fixtures

- **Exact target (from `M1_MAX_CONVERGENCE_DIRECTIVE.md`, live issue `#88`, OPEN):**
  1. **Graph residency:** start with the 1,964 facts in `results/workload.json`; scale to 10 million edges; report p50/p95 closure and edit times by graph size, resident bytes, CPU vs Metal, synchronous vs queued dispatch.
  2. **Serial addition:** replay both operand positions over every one of the 202 LUT-4 tables at offsets `−6, −1, 0, 2, 6` from `2^24`; return mismatch count, first discrepancy, compiler flags. Our SM 86 result: `0/258,560` mismatches (`serial.json`); if Apple7 differs, report the first mismatch and flags.
  3. **Sparse widths:** rebuild `J−I` at dimensions `3,4,8,12,16`, sweep every smaller positive rank, report max width ratios for re-encoding, per-row and shared subsets; include the rank-one exception and endpoint changes. Our SM 86 result: 38/38 settings match the formulas; re-encoding ratio 1.
  4. **Depth:** replay the two `SU(3)` operators in `probes.py` and the 512 swap histories from seed `74011`; return the largest absolute entry at each power to five, then four- and five-pass accuracy with the graph disabled, precision and parameter digest. Our SM 86 results: half-turn `3.69552` at power 3 → `2.95e-15` at 4; swap `3.75847` at 4 → `1.65e-14` at 5; 4 passes `17/512`, 5 passes `512/512`.
  5. **Sparse decode:** port `kernels#56` fixtures (`onesided_skewed_128k`, `anisotropic_outlier_128k`, `isotropic_passkey_128K`) to Metal, compare against dense attention, report per-query error, latency, pruning fraction with GPU clocks, and repeat with 128 bytes of row padding. Our RTX 3080 reference: `235.52 µs` `onesided_skewed_128k` (6.447× Flash, 98.05% pruned), `326.45 µs` `anisotropic_outlier_128k` (4.654×), `206.75 µs` `isotropic_passkey` BF16 (7.313×).
- **Why +EV:** `weft-loom#88` is the live hand-off from our shipped Play 3; `orda-aska`'s M1 Max tests can validate or refute our SM 86-specific conclusions, and the unified-memory capacity (`52 GiB` vs `8 GiB` RTX) is a real architectural difference.
- **Kill gate:** any mismatch in item 2 or item 3; any swap accuracy below `512/512` at 5 passes or above `17/512` at 4 passes without an explanation; any parity failure in item 5; any Apple7/SM 86 difference must be reported as hardware asymmetry, not silently ported. Do not claim cross-platform bit-exactness without the measurement.

### S4 (Orthogonal `SOP-28` tangential strike — Bayt al-Hikma / Classical Combinatorics / Lean SFT). Mine an `Init`-only Lean SFT corpus from our verified theorems following the Riemann-8K 5-exercise-type protocol, and formalize the A380592 rotation lemma

- **Exact target:**
  1. **SFT corpus:** apply Riemann-8K's five exercise types (full proof; continuation from `proof_prefix`; proof with hints; supply an intermediate lemma; repair a failed proof) to our `Init`-only Lean proofs in this window: `LubellRigidity` (17 modules, 186 theorems, 41 axiom-free), `Eim1Cert` (29 modules, 6,504 lines, 661 theorems, 260 axiom-free), and the shipped `math0`/`definition` packages counted in §2 C4 (4,382 explicitly counted theorems total). Retain only completions that pass `leanchecker --fresh` with axiom footprint ⊆ `{∅, {propext}, {propext, Quot.sound}}` (no `Classical.choice`). Measure acceptance rate, distinct approaches, and per-module checker time (our Lubell modules are 40–59 s each).
  2. **A380592 Lean:** formalize the fixture-orbit bijection and the block-rotation congruence (`a(pk) ≡ a(k) mod p` unless `(−2)^k ≡ 1 mod p`, then `p | a(pk)`) in `Init`-only Lean 4.37.1, extending `Blocks.lean` (`internal_score`, `equal_scores_iff`). The report explicitly names this as the next proof target: "The next proof target is the bijection between fixed assignments and fixture orbits. The numerical runs remain outside the formal proof."
- **Why +EV:** Riemann-8K's README says 8,058 demos produced pass@1 `15.41→34.50` and pass@4 `22.45→46.38` with Qwen3.8-27B; our corpus is axiom-cleaner (zero choice) and smaller per module. A380592 is a fresh exact-counting result with a clean algebraic lemma.
- **Deliverable paths:** `scratch/sprint_dec24/portals_dec28/oeis_a380592/deliverable/src/Blocks.lean` (extend), plus a new `scratch/sprint_dec24/play2_open_frontier/lean_sft_mining/` package.
- **Kill gate:** any accepted Lean completion using `Classical.choice`, `sorryAx`, `ofReduceBool`, or a non-core axiom; any mined exercise whose hidden segment is not reconstructible to the original theorem; any A380592 congruence counterexample in the checked range. If no completion passes `leanchecker --fresh`, report the yield as zero rather than extrapolating.

### S5 (Approved 3rd-party / peer PR opportunity). `Infinilux/xiaoti-kuangzuo#1` break attempt, then the scoped `google-deepmind/formal-conjectures` PR #12705

- **Exact targets (priority order):**
  1. **`Infinilux/xiaoti-kuangzuo#1` (OPEN, read-only so far):** third party (Theo7c) claims a countable biorderable weakly branch group exists, complementing Infinilux's no-biorderable-branch-group result (arXiv:2612.40770 Question 7). The issue is explicitly AI-written, human-unchecked, no Lean, and invites break attempts and Lean versions. Concrete action: read the claimed construction, test whether it is a countable group with a bi-order (left-invariant total order) and weakly branch (every rigid stabilizer nontrivial and branching), attempt an explicit counterexample (a relation forcing `g = 1` or a non-biorderable subgroup) and/or write an `Init`-only Lean formalization; if valid, post a carefully scoped comment with a reproducible verifier.
  2. **`google-deepmind/formal-conjectures` issue #12704 / PR #12705 (OPEN, statement ends in `sorry`):** the `LubellRigidity` package is complete (17 modules, 186 theorems, `0 sorryAx`, `0 Classical.choice`) and `held_candidate/Bridge.lean` derives PR #12705's `strong_lubell` under Lean 4.36.0 + Mathlib (it uses `Classical.choice` only via Mathlib; the Init-only modules do not). **Novelty scoping (mandatory, `LPI-413`):** do not claim the maximum value or equality cases as new (Matthew-Eucaristo 2026-12-26, Infinilux 2026-12-27, LyLyTM 2026-12-23); scope to the complete Lean proof about actual families, `lubell_gt_one_iff`, `second_value` for n≥6, and `whole_lattice`. Route: FC >50-line rule → `formal_proof` link + Palomar entry; Google CLA check. Alternatively ship to `Foundation-0/math0` `studies/lubell-forbidden-triple-rigidity/` immediately (no CLA, no prior math0 PR mentions Lubell as of the report).
  3. **`WissiW/aurel` (MIT):** bug-hunt surfaces noted by the excavation: the single 39.10 ms move-time overrun under OS CPU spike; the dynamic contempt utility ablation collapse to `15.25%` (minimax backup distortion); and the 3-term Ozaki kernel cross-pollination to SM 86 (S2). The repo has no CONTRIBUTING and no open issues; a clean, additive issue/PR with exact measurements is appropriate.
  4. **`waltonfuture/Riemann-8K` (README-only, no GitHub license):** check HF dataset/model licenses before any reuse; optionally open an issue offering our `Init`-only SFT pipeline and noting the axiom allowlist difference (`Classical.choice` allowed there vs not needed in our proofs).
  5. **Already-live 3P contributions (do not re-post):** `heht24-cyber/fmm-oblique-records#1` (OPEN, head `cdd2b39a…`), `dronperminov/FastMatrixMultiplication#46` (OPEN, head `2e961ce7…`), `Cyphrme/factoring-trust#2` (OPEN), `jschmied/slrn#135` comment `8159347372` (LIVE). `unitaryfoundation/qldpc-challenge#18389` needs a maintainer ping to approve the fork-PR workflow.
- **Mandatory gates before any post:** live `isPrivate=false` re-check, blinded SOP-11 audit PASS, `verify_apros_gate.py --dupes --strict` 0/0 on the exact outbound text, 0 internal IDs, 0 host paths, 0 copied third-party code where license is absent (`NOASSERTION` / no license).
- **Kill gate:** any licence unclear (e.g. cite only, no code copy), any leak or internal ID in outbound text, any unverified numerical claim, or any claim of priority for the Lubell maximum → do not post.

---

## 6. Epistemic Tags, Gaps, and Honest Boundaries

- **N0 (standard / re-verified facts):** Wiener/Tikhonov normal equations; kernel/image rank-nullity; matrix-tree theorem; Burnside/Cauchy orbit congruence; FP16×FP16 products exact in FP32; Reynolds averaging projects onto equivariant subspace; unsigned/exact rational arithmetic.
- **N1 (new exact computations read in this sweep):** Play 1 live release and logit parity (`0.0`, `256/256`, `104/105`); Play 3 scorecard (`5 PASS / 2 PARTIAL / 1 KILLED`, `32/32` vs `9/32`, `0.899326` tok/s, `0.899775` tok/J, null gap `97.1875 pp`, serial `0/258,560`); FMM `32`-term rigidity and `T_core` ranks (`R_{𝔽_2} = R_ℤ = 17`, `R_{ℤ[1/2]} ≤ 16`, SNF `(1^8,0^8)`, `357` orbits / `68,040` factorisations, `32+17=49`); Lubell `186`-theorem proof and exact verifier counts (`6, 20, 50` above one at `n=4,5,6`; n=6 `7,977,308` legal); qLDPC `P=127` interval `[25,32]`, `kd²/n ∈ [125, 204.8]`, `k_LP = 2K` `142/142`, `n≤1600` LP `≤47.0`; EIM-1 `661` theorems and `39→3` accounting; A380592 `a(9), a(10)` verified and `a(11), a(12)` computed; `GPU_STRIKE12` residual `effective_rank 1,427.34`, `energy_rank 374.39`, COSTAR OOD overfit, `diag_affine` PPL improvement.
- **N2 (provisional new theorems, no external prior-art search in this sweep beyond T0):** FMM 32-term integrality rigidity in the orbit of `q444`; `T_core` integer/binary rank 17; Lubell `lubell_gt_one_iff` / `second_value` / `whole_lattice` in Lean (prior written proofs of the maximum exist); `k_LP = 2K` (empirical law; formalization target).
- **Falsified / negative at cutoff:** K2 alphabet gate on LUT-4 codebooks (`202/202` F1/N1) is NOT an inference-fidelity kill (0.0 logit diff); giant HGP `kd²/n` scores are extensive, not in-track records; `k_LP = 2K` quotient cannot reach Break-65/150 at `n≤1600`; `fmm_rigidity_lean` first build failed; blinded audits for tcore/qldpc/lubell/EIM-1 not yet returned; `GPU_STRIKE11` 3/3 preregistered FAIL; low-rank COSTAR OOD overfit; real-LLM certified early-exit remains `0%` (GPU_STRIKE3).
- **Unresolved / open:** exact `P=127` distance in `[25,32]` (need exclusion through 27); unrestricted integer rank of `4×4` matrix multiplication; rational rank exact value in `[14,16]`; `T_core` ternary rank 17 or 18; `A380592` exact priority and `n(11)/n(12)` upstream publication; `FmmRigidity` Lean completion; `Eim1Cert` blinded audit; `Riemann-8K` license reuse; `aurel` kernel source not read (README-level only); Play 1/Play 3 raw power windows are uncontrolled laptop board-only measurements.
- **Prior-art honesty:** the Lubell package explicitly credits three public earlier written proofs; the qLDPC report credits the prior `P=127` study (`math0#425`) and the later local51 study (`171.90`/`82.87`); the T_core report credits `math0#438` and the 48-product input; the `aurel` / `Riemann-8K` / A380592 portals are third-party public artifacts.

---

## 7. Receipt of Amendment to Previous Sweep

- Previous sweep: `scratch/sprint_dec24/savant_sweep_dec28/SAVANT_4M_SWEEP_DEC28_RECEIPT.md` (SHA `02238b8637213baba4bc85117fba66adf43c880177c48f3ebc60bbdcbff3a250`), window `2026-12-27T19:58Z -> 2026-12-28T01:41Z`.
- Built forward: this receipt does not repeat prior items as new. It resolves/updates the prior sweep's open items as listed in §1.4, preserves the prior rejected analogies, and adds the new `T_core`, Lubell, EIM-1, qLDPC, portals and third-party wave findings.
