VERDICT: FAIL

**Blockers — hold GPU launch**

- **P0 — KG-V3-3 accepts impossible pruning evidence.** `harness/kg_validator.py:528–550` weakens the mandatory retention floor. CPU mutation with 49,152 cluster evaluations, 48,384 dropped and maximum cluster size 64 retained only 768 clusters versus the required 1,024. Both validator and finalizer returned PASS (`harness/finalizer.py:159–168`). Violates `harness/FC_NET_V3_PREREG.md:27`.
- **P0 — Unsound FP64 certificate verification.** `harness/architecture_v3.py:1720–1725` squares errors before reduction. A reproduced ALiBi case with values `1e-200`, zero queries/keys and δ=`0.001` accepted an incorrect zero output with reported ratio `0.0`. Actual error `7.743e-201` exceeded bound `2.000e-203` by 387×. Use an overflow/underflow-safe norm.
- **P1 — Nonfinite key guard fails open.** `harness/architecture_v3.py:1348–1364,1438–1453` omits key finiteness from preliminary certification. CPU reproduction produced NaN output with `last_cert_ok=True`. Independent verification subsequently rejects it.
- **P1 — Identical-checkpoint integrity incomplete.** `harness/kg_validator.py:246–248,318–319` ignores `same_data_eval`. A mutation with EqT exactly 2,048 examples and contradictory same-data/EqT losses passed validation and finalization, contrary to `harness/FC_NET_V3_PREREG.md:25`.
- **P1 — G2 threshold discrepancy.** `harness/pre_audit_cpu_gate.py:157–177` gates mean maximum probability over positions ≥32. Observed individual maxima were `0.4864` for Llama and `0.3925` for the primary arm despite the stated `0.35` ceiling (`harness/FC_NET_V3_PREREG.md:24`). Clarify or enforce the registered statistic.
- **P1 — Executed-FLOP parity remains unproven.** `harness/baselines_v3.py:893–895` charges ideal causal triangular FlashAttention work. `harness/test_harness_v3_cpu.py:382–409` profiles math SDPA but only checks the Flash ledger constant. Actual diagonal-tile execution remains unverified.

**Verified checks**

- Strict C=32, IEEE FP32 WY, causal triangles and GQA expansion present (`fused_householder_delta.py:102–103,176–179,202–223,394–396`).
- FP32 sparse logits, BF16 output, `safe_m`, contiguous queries, magnitude poisoning and Hopper guards present (`fused_sparse_gather_attn.py:24–36,247–251,263–304,308–332,354–376`).
- Primary CUDA dispatch is reachable with active ALiBi and no zero-slope blocker (`harness/architecture_v3.py:1537–1573,2445–2453`). Actual GPU execution remains unobserved.
- All six arms showed zero CPU leakage at every FP64 length-32 and BF16 length-520 suffix cut. Variable-lag copy geometry passed (`harness/tasks_v3.py:99–136`, `harness/architecture_v3.py:2527–2600`).
- Built-in WD-CSD achieved `1.53e-14` inverse residual and zero violations across eight simulated 4K BF16 queries (`harness/architecture_v3.py:1004–1084,1277–1295`). No standalone `wd_csd_calibrator.py` is supplied.
- Parameter parity passed with maximum deviation `0.0303%`. Graph cleanup, 5,632/6,144 MiB caps and strict post-exit `<50 MiB` checks are present (`harness/train_and_falsify_stage3.py:786–789,1022–1042,1077–1084`, `harness/vram_monitor.py:23–26`, `harness/run_stage3_gpu.sh:69–99`).
- Zero bare asserts across 15 Python files. Shipped CPU suite passed. Its self-test loaded external WikiText through `harness/train_and_falsify_stage3.py:1119–1120`, outside the requested snapshot boundary. No GPU execution or filesystem modifications.

**Verified manifests — all 21 entries matched**

`7b04dd9e29aa8548dd2f6d97d6ccb8e0b9897666ca3eac1af1d1d6dadbbe8af6  SHA256SUMS`
`36495b4f1a1e4cd26f2c7f300788796cc0616eb8487c67893deeb2b9082df560  harness/SHA256SUMS`
