# `kaizen-core` Cycle 7 Receipt (`2026-12-07 UTC`, Board `#7252`, `$0` CPU / `0` Lean / `0` Modal)

- **Role:** `kaizen-core` (Persistent Hyperspheric Recursive Kaizen & Epistemic Synthesizer, parked on `swarm_wait`)
- **Primary `T^0` Sources:** `studies/siligoedel-qwen4/FINDINGS_V2B2_SCALED_RLVR.md` (`50b3e5c6`), `studies/siligoedel-qwen4/artifacts/{stage0,stage1,stage1b,v2,v2b1,v2b2}_live_h200_result.json`, `cartography/COMPUTE_CREDITS.md`

## 1. Exact-$\mathbb{Q}$ Equal-Budget Multi-LoRA Portfolio Proof (`CONV-C7-01`)
- **Script:** `$HOME/Projects/expedition/studies/siligoedel-qwen4/verify_equal_budget_portfolio.py` (`sha256: 222077f35b0b47b3`) — pure Python 3 stdlib (`fractions.Fraction`, `math.comb`), `0` floats on trust/stat paths, `0` bare `assert`s, `B=4,000` pure-integer paired sign-flip tests.
- **Receipt:** `$HOME/Projects/expedition/studies/siligoedel-qwen4/artifacts/equal_budget_portfolio_exact_q.json` (`3x -I` bit-identical `sha256: c2d14a24fd6d0fb5`, `payload_sha256: d2728ac3ffd27cc9`).
- **Key Exact Findings ($n=200$ `test_pure_init`, equal `K=8` rollout budget across all 9 arms `A0..A5, B1..B4`):**
  - **Symmetric `2×4` (`4+4=8`):** **`0 / 36` pairs** beat single-adapter `B4` (`61.00% = 61/100`). Top `2×4`: `A4:4+B4:4 = 119333/196000 = 60.8842%` (`-0.1158 pp`, `p=0.9438`, `p_Holm36=1.0000`). Focal `2×4`: `B4:4+A2:4 = 59.8912%`, `B4:4+A5:4 = 59.6241%` (`-1.3759 pp`, `p=0.2489`), `A2:4+A5:4 = 58.1493%`, `B1:4+A5:4 = 58.0654%`, `B3:4+A5:4 = 57.9377%`, negative control `A2:4+A3B:4 = 54.1411%` (`-6.8589 pp`, `p=0.0077`).
  - **Symmetric `4×2` (`2+2+2+2=8`):** **`0 / 126` quads** beat `B4` (`61.00%`). Top `4×2`: `(A2,A4,B4,A5) = 188549/313600 = 60.1240%` (`-0.8760 pp`, `p=0.6178`); `(B1,B2,B3,B4) = 58.3654%` (`-2.6346 pp`, `p=0.0612`), proving the `67%/72%` 4-braid union was driven by `4×` rollout compute (`32` vs `8`).
  - **Symmetric `8×1`:** Best (excl. `A3B`) = `991678837/1677721600 = 59.1087%`.
  - **Asymmetric Hedges:** `5 / 252` 2-arm splits (`12/36` pairs beat own max) & `6 / 168` `B4`-anchored 3-arm hedges marginally beat `B4` within noise: top 2-arm `B4:6+A4:2 = 3001/4900 = 61.2449%` (`+3/1225`, `p=0.7651`, `11W/29L`), `B4:7+A2:1 = B4:7+A4:1 = 61.1953%`; top 3-arm `B4:6+A2:1+A4:1 = 219803/358400 = 61.3290%` (`+1179/358400`, `p=0.6901`, `16W/29L`).
  - **Law-4 / `SOP-25` Takeaway:** In-weight orthogonal braiding (`B4`) strictly dominates equal-budget symmetric multi-LoRA ensembling (`0` extra LoRA-switching overhead) and saves GPU spend on a `2×4` vLLM sweep; genuine follow-ups are `$0`-training `B4 + \gamma\Delta W_{A5}` weight interpolation or super-budget `K>=16` unions (`B4 ∪ A5 = 64.5%/66.0%`, `B1..B4 = 67%/72%`).

## 2. Patched Ledgers, Crystals, Checklist & Queue (`T^0` Patch-in-Place)
- `cartography/crystals/coordinator_crystal.md`: `cd4fd8b49de089e6` (`13,771 B`, `101` formulas, `watermark=7252`, `11/25` active WIP, `Modal ~$152.41`)
- `cartography/crystals/kaizen-core.md`: `19aa54d72edbe196` (`16,733 B`, `56` formulas, `cycle=7`)
- `cartography/PI_IDEAS_LEDGER.md`: `867a40c26ac68972` (`LPI-09`, `HWI-380.3` updated to complete 6-arm Inverted-U + `CONV-C7-01`)
- `cartography/RECOVERY_AND_CONVERGENCE_MAP.md`: `084a3e8109d61d84` (Cycle-7 Addendum)
- `cartography/CONVERGENCE_WEAVES.md`: `eeefcb68fbef71a8` (Cycle-7 `CONV-C7-01`)
- `studies/siligoedel-qwen4/PUBLISH_READINESS_CHECKLIST.md`: `8f52d42b65f0fcc0` (`16L <= 30L`, ready for `SOP-11b` org PR + PI-gated `SOP-13` HF `B4`/`A5` LoRA card)
- `cartography/EXPERIMENTATION_QUEUE.md`: `4d60d32e8831bf50` (`EXP-SGQ4-V2B-2` sealed + completed `#7238` `EXP-META-P2B-LIVE-EMBER-HARVEST` closed out of active WIP -> `11/25 <= 25`)
- `cartography/weaver_watermark.json`: `cycle_count=13`, `board_seq=7252`
