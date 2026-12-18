# ENGINE_BUILD_RECEIPT — Direction-1 Tomographic Specializer

**Date:** 2025-12-18 | **Python:** 3.12.16 (`[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3`) | **numpy:** 2.5.5 | **scipy:** 1.18.1

## Modules Built
| File | Lines | Purpose |
|------|-------|---------|
| `tomographic_specializer_engine.py` | 1,688 | mmap safetensors reader, 5 discovery scans, synthetic self-test |
| `deterministic_auditor.py` | 639 | 6 hard conjunctive gates, fail-closed, mutation testing |

## Architecture
Fuses Model Specializer (`arXiv:2612.25603v2`) 4-agent state-gated loop with byte-aligned diff mapping across the full 1,244-tensor Inkling-2-Mini manifold (verified against `local_header.json`: 994 BF16 + 154 F32 + 48 U8 + 48 F8_E4M3).

**Group-disjoint splits enforced:** layers even/odd (0,2,...,22 / 1,3,...,23), experts 0-63/64-127, tokens even/odd IDs.

**5 Discovery Scans:**
1. Expert census — per-expert NVFP4 nibble/byte flip + scale L2 (L0-19), MXFP8 FP8 flip + dequantized rel_frob/cos_sim + E8M0 (L20-23), Gini/skewness/top10:bot10 concentration, router-alignment Spearman ρ + 1000-perm p
2. Vocabulary X-Ray — per-token rel_frob/L2/cos_sim for embed+unembed, top50/bottom50, 7-class token bucketing, Kruskal-Wallis + Mann-Whitney + Holm-Bonferroni (disc→val)
3. Vision audit — 23 backbone layers + proj_in/proj_out, rel_frob/cos_sim/effective-rank (PR/min), `vector_1d` tagging for ndim<2, early/late/projector/llm_core group comparison
4. LLM core — all attn projections, 144 loop controllers (L6-17), routers, norms, attn_res, cross_pass; PC-WSC resolvent trace R(λ) at λ∈{1,10,100}, P537 energy spectrum, spectral norm delta for forget/gain; law verification (Q>K>O>V, forget>gain>down, router early>late) on disc→val
5. Hadamard tail — FWHT B=256, excess kurtosis, max-to-RMS ratio, KS distance, base vs post

## Verification Results
| Check | Result |
|-------|--------|
| Zero bare `assert` (rg `^\s*assert `) | **0 matches** (exit 1) |
| R4 `-I -B` report SHA-256 | `303d3c63...ffd2ee` |
| R4 `-I -O -B` report SHA-256 | `303d3c63...ffd2ee` (identical) |
| R4 `-I -B -W error` report SHA-256 | `303d3c63...ffd2ee` (identical) |
| Blueprint SHA-256 (all 3 modes) | `a0108517...33bb1a` (identical) |
| G1_DISJOINTNESS | PASS |
| G2_ARTIFACT_VETO | PASS |
| G3_RECEIPT_INTEGRITY | PASS |
| G4_REPLICATION_GATE | PASS (2 CERTIFIED_LAW: Q>K>O>V, forget>gain>down) |
| G5_UNFLOORED_HONESTY | PASS |
| G6_BLUEPRINT_SYNTHESIS | PASS |
| Mutation: 1-D rank fake | **CAUGHT** by G2 |
| Mutation: non-replicating claim | **CAUGHT** by G4 (OVERFIT_REJECTED) |

## Self-Test Planted Artifacts (all detected)
- Expert specialization: experts 0-3 shifted 10-15× more than 4-7
- 1-D vector artifact: embed row 42 planted with 2.0σ delta (tagged `vector_1d`, no rank reported)
- Q>K>O>V ordering: 0.10 > 0.07 > 0.05 > 0.03 shift multipliers
- forget>gain>down: 0.15 > 0.10 > 0.05 shift multipliers
- Router alignment: experts 0-3 gate rows shifted 0.2σ (correlated with expert weight shift)

## Bugs Fixed During Build
1. `float("inf")` in `top10_bot10_ratio` when bottom-10% mean = 0 → changed to `0.0` (G3 NaN/Inf check)
2. G4 suffix stripping off-by-one: `_discovery`=10 chars, `_validation`=11 chars → laws not grouping correctly

## Output Artifacts (in project directory)
- `TOMOGRAPHY_DISCOVERY_REPORT.json` (112 KB) — full 5-scan report
- `AUDIT_RESULT.json` — 6-gate audit + mutation test results
- `INKLING2_SPECIALIZATION_BLUEPRINT.json` — certified white-box prior for Direction 2
- `synthetic_{base,post}.safetensors` + `synthetic_tokenizer.json` — self-test fixtures
