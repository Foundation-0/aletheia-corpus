# Worker Brief: `cartographer-p90` — Hyperspheric Fold Pass 90 (`SOP-7` / `SOP-16` / `SOP-22`)

## Mission & Strict Resource Constraints
- Update our living knowledge graph and ledgers for **Hyperspheric Fold Pass 90** covering EVERY verified milestone since Pass 89 (`Foundation-0/aletheia-corpus#1 @ fcd9335a92`):
  1. **`Foundation-0/math0#53` SHIPPED & `6/6` CI+CodeQL GREEN:** `24/24` live-compiled pure-`Init` `Lean 4.36.0` theorems (`studies/spectral-combinatorial-exact-witnesses` + `studies/ultrametric-tensor-rank-witnesses`), plus `Foundation-0/math0#54` tracker (`S191 R6` & `S192 R4` audit receipts logged).
  2. **`Track S193` (`EXP-Q90`, `Gemma-4-E4B-it` `8B` + `U-1`) R2 + Audit (`HIGH=0`):** `11/11` R1 fixes closed (`AUDIT-S193-GEMMA4-E4B-R2.md` `af8df147...`, `0H/3M/5L`, Vibe `0H/0M`), exact-`.slgb` `WT2=4.8397` / `GSM8K=2.3798`, `U-1` `+5.867 dB` (`42/42` layers, `p=0.0002499`), `B=1 77.77` / `B=16 485.99 tok/s`, `48/22/22 <=48`-reg `0`-spill SASS, anti-HARKing `u1_decision=HOLD_KG1_HF_COSINE` (`raw 262K HF cos=0.8824 < 0.90`, `top1=568/568`, `.slgb cos=0.999803`).
  3. **`Track S194` (`EXP-Q90b`, `SiliQwen 2.0`) R2 (`PROMOTE_U1`, `16/16` R1 Closed):** `B=1 203.89 tok/s` (`2.55x` `SiliQwen-1.0`, `0.3550 J/tok`), `B=16 1,430.17 tok/s` (`17.775 tok/J`), `U-1` `44.055 dB` (`+4.893 dB`, `28/28`), `GSM8K=1.3276` vs BF16 `1.3222` (`96.1%` loss erased!), `Countdown=2.5043` (beats BF16 `2.5467`), `1,008`-tok CUDA `--eval-nll` `3.0808` vs `3.0852`, `49/49` `<=48`-reg `0`-spill SASS, `compute-sanitizer memcheck 0` errors, `100%`-coverage `255.95M`-word device IRIS, `council-s194-r2` live!
  4. **ALL 4 PI Natural-Pattern Tracks Complete (`S195`–`S198`):**
     - `Track S195` (`EXP-Q91` Dolphin Biosonar `4/4` PASS): `Slepian-Packet +2.959 dB` over `H_64` on localized KV (`alpha<=0.50`), `Kozyrev-Haar 27.268 dB`, `EchoLock ICI` `2.38x` burst MSE cut (`3.66x` P99).
     - `Track S196` (`EXP-Q92` Universal Natural Wave Atlas `PARTIAL` across `245` real clips / `7.23` decades incl. USCG `DVIDS 951839` Titan `0.875` shock, NOAA PMEL Bloop/Upsweep/Challenger Deep/52-Hz Whale, EarthScope/NCEDC `145–284m` deep boreholes): `DCT-II` (`29.935 dB`) / `Slepian` (`28.784 dB`) beat `Walsh-Hadamard` (`21.801 dB`) by `+8.13 dB`; `d=16` `U-1` router `+1.195 dB` (`34.886 dB`).
     - `Track S197` (`EXP-Q93` Non-Acoustic Morphogenesis/Planetary/Cosmic `3/3` PASS, `9/9` real datasets `p<0.01`): Planck CMB, GWOSC `GW150914`, CHIME FRB, NOAA NDBC/ITRDB, Saturn Lindblad, Europa `1:2:4` + Galileo MAG, Jupiter `Juno PJ4` `8+1`/`5+1` Riesz vs Fekete, `LeafVeinCNN` reticulated cut-survival `0.943` vs MST `0.400`, Turing PDE `Slepian - Had.16.3 = +1.32 dB`.
     - `Track S198` (`EXP-Q94` Chemosensory Math `4/4` `VERIFIED_PASS`): Olfaction `CAT(-1)` $\mathbb{H}^3$ (`0.5046`–`0.5929` stress ratio), mammalian OR compressed sensing (`Gini=0.9310`, `RIP_k3=1.56`), `4,075/4,075` `ChemTastesDB v2.1` (`Bitterness` `1.567x` wider than `Sweet`, `2.645x` `Umami`, pure-topology `AUC=0.6996`, `36.50:1` evolutionary minimax `FN/FP` risk ratio!).
  5. **`Portal 241` (`Looped-Qwen3.8-27B` / `jasontitus/loopedqwen`) + `Track S199` (`EXP-Q95` + `EXP-Q95b`):** Two-way symbiotic audit (`B1..B6`), Form-A outbound PR staged + R1 audited (`5H/7M/4L`), R2 fix running.
  6. **Kaizen Cycles `#40–#42`** (`scan_count=43`, `b4892`, `AGENTS.md = 23,256 B < 23.5K`).
- **DO NOT touch `track-s194-siliqwen-v2/` or `track-s199-loopedqwen-symbiosis/`** (`council-s194-r2` and `s199-r2-fix` are active on those directories!).
- **Host Resource Guard (`K-06`):** Wrap `epistemic_rag.sqlite` rebuild in `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --timeout-seconds 300 -- <cmd>` (CPU-only `CUDA_VISIBLE_DEVICES=""`, `dense_model=none`, confirm post-exit `nvidia-smi < 50 MiB`).
- **Zero Claude & Zero `unix_home_path` leaks.** Keep context `< 300K`.

## Targets to Update
1. `cartography/VALUE_CAPTURE_LEDGER.json` (Pass 90 entry, `CS-25=PASS`, `0` violations).
2. `cartography/UNIFIED_OPERATOR_ATLAS.md` (add `U-1` `SiliQwen 2.0`/`E4B` law, `S195`–`S198` Universal Natural Wave/Morpho/Chemosensory Curvature & Transform-Selection Law: `CAT(-1)` olfaction / `CAT(0)` flat / `CAT(+1)` `S^3`+Juno; `Had.16.3+ActGram-EF` for dense slabs vs `DCT/Slepian` for continuous/localized signals; `36.5:1` minimax risk allocation; `P241` `(p_idx, rem_idx)` + `EchoLock ICI`).
3. `cartography/UNLOCK_FRONTIER.md` + `UNLOCK_TREE.json` (`SOP-22`: run `tools/forward_unlock_explorer.py` cleanly).
4. `cartography/EPISTEMIC_WEB_INDEX.json` + `.md`, `cartography/SHARED_WORKSPACE.md`, `cartography/epistemic_rag.sqlite`, `verification/AUDIT_LOG.md`.
5. Run `3x -I` parity + per-file `aletheia audit-check --safety-scan --include-host-hygiene` (`0` leaks, `PYCACHE=0`, `nvidia-smi < 50 MiB`).

## Mandatory Completion Handoff (`SOP-17`)
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (Pass 90 summary, SHA-256s, RAG node/edge counts, `audit-check` PASS, `nvidia-smi < 50 MiB`) AND call `swarm_wait` in the **same final turn**!
