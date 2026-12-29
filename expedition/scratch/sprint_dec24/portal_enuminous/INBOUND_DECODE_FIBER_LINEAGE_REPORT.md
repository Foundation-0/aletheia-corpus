# VERDICT: DEFECT_FOUND

SphereMap’s CPU decoder matched the independent exact oracle. The Deconv v2 fused lookup breaks matching LUT/index relabeling, and the Gaussian quantizer breaks sign equivariance at exact ties. The LFM3 receipts contain **3 corpus roots in 1 frozen study lineage**, which triggers the study-level veto.

## Decode fiber

Stage A operator uses low nibble first, multiplies by one scale per 64 coordinates, rounds to binary16, then optionally applies normalized Walsh–Hadamard followed by column signs. The oracle uses integer/Fraction arithmetic, dense Walsh characters and exact ties-to-even rounding. The harness executed the pinned study and shipped runtime Python with CPU-only PyTorch. The fused witness uses integer interpretation of the pinned PTX lookup and an exact basis input. Accelerator execution and general fused accumulation are outside this CPU audit.

| Fixture | Study LUT4 max abs error | Deconv v2 max abs error | Exact observation |
|---|---:|---:|---|
| All 256 packed bytes across distinct rows/groups | 0 | 0 | Both nibble positions covered |
| Fixed bytes, scale multipliers +2 and −2 | 0 | 0 | Equivariance residual 0; negative rotated decode also matched |
| Fixed bytes, scale ×3/2 | 0 | 0 | Residual vs unrounded scale law 1/1024 |
| Fixed bytes, change one LUT entry / permute LUT alone | 0 | 0 | Output changes 1/2 and 1657/512 respectively |
| Matching LUT/index permutation, including whole CPU BF16 forward | 0 | 0 | Relabel residual 0 |
| Identity vs Hadamard, independent column signs, BF16 cast | 0 | 0 | Sign residual 0; reversed order differs by 50645/4096 |
| Zero-scale rows and quantized zero row | 0 | 0 | Packed zero tie bytes all `0x77`; effective weights zero |
| Binary16 subnormals and binary16/BF16 rounding ties | 0 | 0 | Tested both tie directions |
| Three full groups per row, plus 190-column partial group | 0 | 0 | 192 columns decode; 190 rejected by width guard |
| 15 synthetic quantizer midpoints and real Gaussian saturation/zero ties | 0 | 0 | Oracle verifies stored bytes, fitted scale, and decoded output under lower-bin ties |
| Gaussian quantize–decode oddness at midpoint | 10647/2048 | 10647/2048 | 63/64 codes fail complementation |
| 63 Deconv scale folds, including subnormal and binade edges | 0 | 0 | Stored mirror residual 0; decoded mirror residual 3/1024 after binary16 products |
| Fused PTX default Gaussian lookup, all 16 entries | — | 0 | Integer CPU interpretation |
| Fused PTX relabeled LUT, BF16 basis output | — | **207/64** | 16/16 modeled outputs differ from the oracle |

- **Fused defect.** The release dispatch omits the LUT buffer. With a 16×256 layer, unit scales, all-positive signs and basis activation `x[0]=1/8`, relabel code 2 to 13 and carry its centroid along. CPU forward and the oracle return `−207/128`. The fused lookup yields `+207/128`. Its default Gaussian table matched exactly.
- **Tie asymmetry.** In a normalized block with one ±8 and 63 zeros, lower-bin ties select code 7 for zero under either sign. The first packed bytes are `0x7f` and `0x70`. The midpoint rule reproduces the stored bytes exactly and breaks the requested end-to-end oddness.
- The fixed packed fixture hashes to `40aff2e9d2d8922e47afd4648e6967497158785fbd1da870e7110266bf944880`. The script emits distinct hashes for the canonical decode tuples.

## Source-aware lineage gate

Positive support means a strictly positive exact saved KL decrease against A. The gate requires three qualifying lineages by default, verifies source dependencies, and keeps unresolved evidence at `proposed`. Root IDs and raw-source hashes bind aliases. Seed, tokenizer and split family fingerprint the derivation. Study scope also merges the shared frozen evaluation family. The Zoo replay explicitly reused one group ID, yielding `insufficient`.

| LFM3 v2 split | Corpus lineage | Token offset | Targets | A − BEST (M2) KL, exact decimal |
|---|---|---:|---:|---:|
| wiki | WikiText-2 raw | 16384 | 2048 | 0.03544121003609871 |
| long | WikiText-2 raw | 0 | 16384 | 0.03070550101829555 |
| math | GSM8K main | 54376 | 2048 | 0.01551980828180295 |
| arc | ARC-Challenge | 15795 | 2048 | 0.01755320016677858 |

| GPU_STRIKE22 Dory split | Corpus lineage | Token offset | Targets | A − J85 KL, exact decimal |
|---|---|---:|---:|---:|
| eval_in | WikiText-2 raw | 180224 | 2048 | 0.01506305057397819 |
| eval_ood | GSM8K main | 0 | 2048 | 0.008697819523678473 |
| arc | ARC-Challenge | 0 | 2048 | 0.005609894615535374 |

LFM3 has **3/3 qualifying corpus roots** (`accepted` for the saved contrasts), **1/3 study lineages** (`vetoed_single_lineage`). Wiki and long are disjoint windows from the same pinned token stream. Dory also gives **3 roots and 1 study lineage**, with all three raw source hashes matching LFM3. Prior selection assessed Dory’s holdouts, so prospective applicability is `inapplicable`. Its original study decision was `KEEP_V1`.

To reach **3 study lineages**, add **2** independently preregistered evaluations of the frozen LFM3 candidate and A. Use a separately sourced held-out Python code-completion corpus for one and a separately sourced held-out biomedical QA corpus for the other. Pin each raw corpus, tokenizer, offsets, and analysis plan before scoring. Each needs a qualifying result and an independent provenance chain. The corpus-only count already meets three.

| Matched-null enumeration | Assignments | Naïve split count with clones | Gate with clones | Gate with independent roots |
|---|---:|---:|---:|---:|
| Three fair signs | 8 | 4/8 | 0/8 | 1/8 |
| Five fair signs | 32 | 16/32 | 0/32 | 1/32 |

Counts are exhaustive for the specified fair-sign null and require all counted roots to be positive. Tests also cover exact threshold equality, relabeled and transitive aliases, missing/withdrawn premises, and a valid alternate derivation.

## R4 and release gate

| Command flags | Fiber exit | Lineage exit |
|---|---:|---:|
| `python3 -I -B` | 1 (defect) | 0 |
| `python3 -I -O -B` | 1 (defect) | 0 |
| `python3 -I -B -W error` | 1 (defect) | 0 |

Each script’s stdout was byte-identical across modes and stderr was empty. Python 3.13.18, PyTorch 2.16.0+cpu, `CUDA_VISIBLE_DEVICES=""`, zero accelerator usage, zero bare asserts, zero host paths in the scripts, and zero new `__pycache__` or repository edits. Two unrelated Woodpecker caches predated the audit.

The joint release gate is blocked. The smallest kernel correction is to route custom LUTs through table-aware decode, retain the Gaussian fast path for the fixed table, and add the exact relabel and tie fixtures. Aletheia’s study-scope promotion stays vetoed at one lineage.

## Source pins

Paths are relative to `scratch/sprint_dec24`. **P** = `portal_enuminous`, **L** = `gpu_strike20_gauss_seidel_deconv/deliverable`, **D** = `gpu_strike22_dory_m2_deconv/deliverable`. Listed hashes cover the full files.

| File and entry lines | SHA-256 |
|---|---|
| P/ENUMINOUS_CROSS_POLLINATION_AND_ZOO.md:51,52,68,75 | `3e02d836cc388206adadb0503caafe5f0bb108dad8449fec655069161ac1534e` |
| P/cross_audit_evidence/run_spheremap_zoo.py:11,40,112 | `8025cd4dad54e2ac09d8cd0f9106c449d7860ad0237c472e7c78cebd9ca36ad3` |
| P/cross_audit_evidence/spheremap-zoo-dry-run/summary.json:68 | `b402f77367533ca1ebc9858ff623af4b7dec26f3c51e542b1e8add6f4d3500da` |
| gpu_strike20_gauss_seidel_deconv/SHIP_LFM3_V2_RECEIPT.md:3,10,12 | `e21defde29c135d2d69b5c871e75587480d30a1010914935d32234babae8574a` |
| L/lut4.py:48,118,158,189,212,283 | `351f7873a6d38dc07d6a9002eaf2d772331dfc555f79005abc50609a2fd96369` |
| L/runtime.py:37,73,133,173,204,227,297 | `a6ad651276b996139c37b02da9d1495f51dadb7b96faa6dc277dbc362cf28f6d` |
| L/stage.py:74,76 | `0d4135383162b3120f3b3f1c8b3e1c769e876257c7b239bf9beb6250c0d52e76` |
| L/inputs.py:32,62,75,81 | `cd8e620d16533e3466feab3b7d52fc21215f07a052ce9d9c9184f19b5a6bdab8` |
| L/PROTOCOL.md:3,15,19 | `c6e8b28471faa4ea85de7356549247cc6644b92f786f40f51576b724719f84ca` |
| L/evaluate.py:36,52,90,124 | `3e73eb0c6a7f808621bd00fbe3438f5bba55801e49f887ace3dec315465a8af3` |
| L/freeze.py:39,50 | `ea16a896d88a6587c5da8111abf02ffb27d40d3b106fd21ed1460ebe24e3cd1e` |
| L/pins.json:17 | `d139bea0a37a8856a960689f6e17998d03c8abbab8cdfb5f0f2ca407c66479cc` |
| L/SHA256SUMS:1 | `495ce769852abef114fdadd5a29fdc3f42a9136b4fb3051d33aa0f4fce0a9da7` |
| L/results/freeze.sha256:2,4,10 | `d4fdb95ca82a11e2ed792b92af74a3a59b1cb137ffbb8cdd5e63e2c6cc06e5a7` |
| L/results/selection.json:16,477 | `865e40d03d35777b31d2bf7acdd7ae2f2068ed394dd1a5cb0f3f67ca982e391c` |
| L/results/evaluation.json:10,333,334 | `c86a645d18c6982a05ae0c91b932ebb35f7adc545b9901c359174c44bdf18618` |
| L/results/overlap.json:3,30,34 | `4c9bc9829235534b9a0ba48357ed631bd196995c9f2e5261e98a41ed3f1c4f2f` |
| L/results/A.json:2,67,300,512 | `b3cc279494279021a10bba9ed62600e5f19104dd4ca1746582f84066d1c41229` |
| L/results/BEST.json:2,86,450,681 | `9843755a7d96b2fc8b8eb63d9af02e591336652328610c6417c6b8bcfe62cd6b` |
| D/textdata.py:6,12,24 | `7f84aa6aa7faf1c405e6bbe4b8b5edf2565db5933ca2c7df9053db9ba0ce4bc6` |
| D/data.py:25,29 | `eba02e46cd163bba9987b655089e75e55a4ee129d7f8aec6e545a5784f17f184` |
| D/evaluate.py:34,132,156 | `cdb2297ee9af07b789c808eb075f8df06886e6f255409c323217ec6f64429086` |
| D/overlap.py:27,44,50 | `de7e8118e1fcc10dff72fd825e4fbedaa5902c22a39518393fabccea2847103a` |
| D/freeze.py:9,39 | `49deb4234515b8e0a04d4b9d38a3ece344e146eb5655787ba9f8e2666e8acf45` |
| D/PROTOCOL.md:13,41 | `01653921dc921e0544dbb07f1f6156bf5b7f755febb026dafa7a4254293d6f9f` |
| D/pins.json:8,12 | `fe754a0e1d8a77a913b05a3bdfef3981560cd381a3ee10c2171e4bccf9e1975b` |
| D/SHA256SUMS:1 | `c3315ab8a0e2c883c5f9df9f02d7721bf3c07fbc53042837bdb0df81afa9fc3e` |
| D/results/freeze.sha256:9,21 | `f5344f988bce34c16b2f5e6454dd5799459706faa0d7437e440ded7ea5db426a` |
| D/results/select.json:1 | `4e254c0e731d2703dfe4ff95c99bba847b5c7048687c31d5ff8da9ce2436c3e2` |
| D/results/parity.json:1 | `406f6a30cf3cc37170428e21901d6fe4e0cc82e45a8e5599b6c5004912a6e3d1` |
| D/results/arms.json:1 | `89f0c7486988d66bd09ba36d3340a64f74ba204a5e0d60bfba93e608b37dde8d` |
| D/results/decision.json:2,3,561 | `84695fae11dced97b42dbc5a5ea9cbb93eaf13ade251a3b9c268086d6ef2f596` |
| D/results/overlap.json:1 | `de469a0f19b4e0dbf5dbceeabf69c408cd1eb67001c8cea135aeca5ca1ca72dc` |
| P/inbound_upgrades/test_decode_fiber_invariance.py:69,87,148,301,314 | `9ff3e07e484744716b0764692dd0b941cfd567976332ff5c9c9dbdcb3580cd2a` |
| P/inbound_upgrades/lineage_applicability_gate.py:54,121,163,265,298,331 | `25dc2e74cad381168fed9a630c48f62e9756aa82022c70742ea08c0fc0863753` |
