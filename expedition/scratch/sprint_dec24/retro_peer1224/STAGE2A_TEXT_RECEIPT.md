# Stage 2A-Text Receipt · Peer `12-24` (+ `more/`)

- **Mode:** CPU-only (`CUDA_VISIBLE_DEVICES=""`), ZERO GPU, ZERO Lean, READ-ONLY sources; `0` cloud spend.
- **Corpus scanned:** `PEER_LPI341_EXCAVATION_RECEIPT.md`, `PEER_LPI341_ZENODO_ARXIV_EXCAVATION.md`, `peer_lpi341_excavation/` (294 files excl. `.parse-env`), `peer_pingpong/` (18 files), `peer_silc_lpi341/`, `codex_peer_lpi341_{excavation,finish}.jsonl`, cached Zenodo `18109461` + arXiv `2610.39302v1` (`ml_wave_dec20`), `crystalspinor_v0/`, `wave2_prep/`, PR receipts, and `transcript{,_full}.jsonl` (85,172 lines each; 4,243/4,601 focused keyword hit lines).
- **Inventory (74 mechanisms):** `BUILT_AND_VERIFIED = 10` (13.5%), `PARTIALLY_USED_WATERED_DOWN = 25` (33.8%), `COMPLETELY_UNEXTRACTED_OR_DROPPED = 39` (52.7%); `0 N2` promotions (`Law 4`).
- **Top 5 highest-value unextracted mechanisms:**
  1. `V04`/`P05`/`I05` — true fixed-point residual `fp_loss=.0115` + `BoundedLLG+SympLLG` + `RK-B K=6→8` (`λ_L=−0.183`, `88.2%` kick recovery, `+5.0 pp` Depth-10).
  2. `P11`/`M14` — slow glial tension homeostat (`8.07→1.77`, `4.6×`) and zero-head intrinsic uncertainty sensor (`r=+0.202`, `AUROC=0.589`).
  3. `V08`/`G01`/`I04` — complex Hermitian carrier-demodulated ket-bra Ewald and matched-weight associative Householder-WY lowering (`−12.8%` params, `−24.1%` FLOPs, `+25%` speed, `−40%` VRAM @T=512).
  4. `P13`/`M01`/`V13`/`V14` — entire Othello sub-peer `D4-S2-LLG` (`1,282/1,266/771` params, `γ≠0 +14.2 pp` zero-shot 8×8, `80.0%` 1-ply value, Edax + SVD → C++20/NEON).
  5. `M06`/`V16`–`V22`/`A09` — `more/2.png` five-column pure-Rust `cerebro-infer` hub (`Q_visᵀ s_intent`, `|ŝ^B−ŝ^{B\A}|`, `L5 BTSP`, Good-View `diff↔trace`) + LeJEPA/SIGReg `.02`.
- **Output SHA-256:**
  - `PEER1224_RETRO_CORPUS_DIFF.md` = `066aa33ed169a58449ada21653244ca644491ca32f90985a84451855ee5670e5`
  - `PEER1224_MECHANISMS_INVENTORY.json` = `a3989bc2cfc1e72e601500a6a6ea29146b2a50aedb01b5fd96b57206957f4cd2`
  - `RAW_IMAGES_HIGHRES_FORENSIC_TRANSCRIPT.md` (sibling 2A-Vision `T^0`) = `5ac42260dfaccf92bbfacd23dc5eab2c8410e307c78a9809a5174d0d58069802`
- **Why-peel verdict:** 10 built items are compact-sphere/algebra/quantization wins; all 5 peer training-objective levers and both `more/` sub-peers remain unextracted. Stage 2B (`gpt-6.3-astra`) must open Sections 3–4 of the diff.
