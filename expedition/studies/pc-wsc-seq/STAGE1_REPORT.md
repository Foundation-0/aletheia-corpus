# EXP-PC-WSC-SEQ Stage-1 Report: Deep Multi-Layer Drift-Absorbing Sequential Compilation

- **Study ID:** `EXP-PC-WSC-SEQ`
- **Scientific Verdict (`H5`):** **`PARTIAL/FRAGILE`**
- **Novelty Tag (`Law 4`):** `N0`
- **Verification Mode:** `live_lean_verified` (`LIVE_LEAN_VERIFIED_PASS`)
- **Certificate Derivation Mode:** `apriori_cal_only_zero_eval_access` (ZERO eval back-fitting)
- **Verdict `payload_sha256`:** `24e26f0b445dc5310dfb4a98ce0a965ebad935a013787bbfa598a772dd6e9480`

## 1. Kill-Gate Summary

| Gate | Status | Notes |
|---|---|---|
| `KG-BPW` | `True` | Exact `S2 == S3` bit parity (`244500480` bits on SmolLM2-360M, `0` uncounted metadata bits) |
| `KG-SEQ-SYNTH` | `True` | Depth `L=8`: `1.722798x` (`p=0.0009765625`); Depth `L=16`: `1.907172x` (`p=0.0009765625`) |
| `KG-SEQ-REAL-ID` | `False` | SmolLM2-360M (`24` layers): ID drift `0.318666 -> 0.316805` (`1.005874x`), ID PPL `87.40148 -> 88.38164`, ID KL `0.619653 -> 0.652568` |
| `KG-SEQ-REAL-OOD-NO-OVERFIT` | `False` | SmolLM2-360M shifted OOD PPL: `S2=25.255181` vs `S3=39.68856` (OOD overfit=`True`) |
| `KG-OVERFIT-PROBE` | `True` | Small-`N_cal` unregularized probe triggers `OVERFIT_OBSTRUCTION` on synthetic (`True`) & SmolLM2-360M (`True`) |
| `KG-CERT-INTEGRITY` | `True` | True a-priori `cal`-only certs (`0` eval back-fitting, `24/24` cal triangle soundness) + R5 negative controls reject `S1` & `S3_overfit` on synthetic (`True`) & SmolLM2-360M (`True`) |
| `KG-CERT-SYNTH` | `True` | Wishart-safe (`N_cal=16K`) `S3` passes true a-priori cert + budget on `10/10` seeds across `L in {4,8,16}` (`S3_overfit`: `0/30`, `S1`/`S4` @ `L>=8`: `0/20`) |
| `KG-CERT-REAL` | `False` | Under-determined (`N_cal=738<K=2560`) SmolLM2-360M `S3` breaks its a-priori `cal`-only bound (`8/24` ID, `8/24` OOD, budget ok=`False`) due to `OVERFIT_OBSTRUCTION` |
| `KG-CERT` | `False` | Combined real + synthetic held-out a-priori certificate transfer (`False` on real due to honest `OVERFIT_OBSTRUCTION`, zero fudging) |
| `KG-LEAN-STATIC` | `True` | Pure-`Init` (`packages=0`), exact `237`-thm library manifest (`24` signatures) + `29`-thm concrete cert manifest |
| `KG-LEAN-LIVE` | `True` | Live Lean 4.36.0 verified (`lake build RC=0`, `0` warnings, `leanchecker --fresh RC=0` on `PCWSCSeqDepthCert`, `VerifyAxioms`, and `SmolLM2SeqDepthCert`, `237/237` library + `29/29` concrete cert literal `[]` axioms). |
| `KG-HYGIENE` | `True` | `PYCACHE=0`, `LAKE=0`, `ELF=0`, `WEIGHTS=0`, `BARE_ASSERT=0`, `AST_ORACLE=True`, `AST_EMITTER=True` |

## 2. Multi-Layer Synthetic Lab (`L in {4, 8, 16}`, 10 Held-Out Seeds)

Exact bit budget per arm (`S2 == S3 == S4`): `effective_bpw = 39/16` (`2.4375`, `0` uncounted bits).

| Depth | S1 RTN ID | S2 Static ID | S3 Seq ID | S4 Rand ID | S2/S3 ID | S2/S3 OOD | S2/S3 Orth | S2/S3 Tgt Cos | Exact `p` (ID) | A-Priori Cert (`S3`/`S1`/`S3_ov`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `L4` | 0.319497 | 0.186123 | 0.125227 | 0.377189 | **1.4863x** | 1.1058x | 1.0793x | 0.1157/0.1206 | 0.000977 | `10/10` / `8/10` / `0/10` |
| `L8` | 0.411264 | 0.246066 | 0.142829 | 0.504627 | **1.7228x** | 1.2017x | 1.1662x | 0.1320/0.1145 | 0.000977 | `10/10` / `0/10` / `0/10` |
| `L16` | 0.518909 | 0.316247 | 0.165820 | 0.633741 | **1.9072x** | 1.2752x | 1.2228x | 0.1213/0.1115 | 0.000977 | `10/10` / `0/10` / `0/10` |

## 3. Real-Model Depth Cascade (`HuggingFaceTB/SmolLM2-360M`, Offline CPU)

- **Compiled Span:** `24` contiguous transformer layers (`self_attn.o_proj, mlp.down_proj`), `t_bits=6` (`effective_bpw`: `o_proj=1453/480`, `down_proj=3853/1280`, exact `S2 == S3 == 244500480` bits).
- **Host Resources:** Peak RSS `2306.49 MiB` (`< 2560 MiB`), wall time `192.972s`.
- **Fixed A-Priori Drift Budget (strictly from `S0` on `cal`):** `16321/125` RMS (`1.0x` base residual norm).

| Arm | Held-Out ID PPL | ID KL | ID Rel Drift | OOD PPL | OOD KL | OOD Rel Drift | Tgt Cos | A-Priori Cert (ID / OOD / Budget / Gate) |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `S0` Base (`bfloat16`) | 42.8737 | 0.0000 | 0.0000 | 11.9715 | 0.0000 | 0.0000 | — | Reference |
| `S1` Naive Edit+RTN | 841559.0981 | 9.793498 | 1.057086 | 585997.7911 | 10.834549 | 1.176575 | 0.013000 | `24/24` / `24/24` / `False` / **`False`** |
| `S2` `PC-WSC-Static` | 87.4015 | 0.619653 | 0.318666 | 25.2552 | 0.723352 | 0.479973 | 0.590977 | `23/24` / `22/24` / `False` / **`False`** |
| `S3` `PC-WSC-Seq` | 88.3816 | 0.652568 | 0.316805 | 39.6886 | 1.176366 | 0.426942 | 0.283041 | `8/24` / `8/24` / `False` / **`False`** |
| `S3_overfit` Probe | 8449.2573 | 5.263118 | 0.627150 | 13054.3687 | 7.038712 | 0.713298 | 0.403717 | `6/24` / `11/24` / `True` / **`False`** |

## 4. Honest `OVERFIT_OBSTRUCTION` & Scope Disclosure

- Regularized `S3` synthetic OOD overfit: `False`.
- Regularized `S3` SmolLM2-360M held-out ID PPL overfit: `True`; shifted OOD PPL overfit: `True`; a-priori `cal`-only certificate broken on held-out ID/OOD: `True` (`8/24` ID, `8/24` OOD, consistent with `N_cal=738 < K=2560` under-determined Wishart regime).
- Under-regularized small-`N_cal` `S3_overfit` probe empirically triggered `OVERFIT_OBSTRUCTION`: synthetic=`True`, SmolLM2-360M=`True`, AND both catastrophic arms (`S1`, `S3_overfit`) are machine-checkably rejected by the a-priori certificate gate (`KG-CERT-INTEGRITY=True`).
- Scope limit: CPU offline evaluation on `SmolLM2-360M` (`self_attn.o_proj, mlp.down_proj` across `24` contiguous layers of `32`, stored in `bfloat16`) and 64-D synthetic SiLU residual MLPs; Python exact-Q median slack on SmolLM2 `S3` (`190093757421211077006605181851323062604494040797919/359008469531250000000000000000000000000000000000000`) vs Lean integer-ceiling cert slack (`artifacts/smollm2_seq_depth_cert.lean`: `811100889/1531769470`) are reported honestly without eval back-fitting.

## 5. Formal Lean 4.36.0 & Artifact Digests

- `lean/PCWSCSeqDepthCert.lean`: `237` public theorems, sha256 `27e84e0cf0b95e76b643fae4b3f7a11a88d9212f6c7530122a581170c65302ae`
- `artifacts/smollm2_seq_depth_cert.lean`: `29` public theorems, sha256 `01ae56256e5a05b7d2ebb3087c7a4be1a4f509da5ebc9577aac4cb11bc3956b8`
- `artifacts/pcwsc_seq_synthetic_results.json`: sha256 `6ece51400352e96cad38cf6b8d021ff6375b2ed090e8950e910d3e9176f32d7d`
- `artifacts/pcwsc_seq_real_results.json`: sha256 `c312b8d0afde58eff1f24a3300d0c4ba7565b39f9a44f345e74bef848161c663`
