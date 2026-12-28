# LOCAL44 verification receipt, 27 December 2026

[Package](deliverable/README.md) · [Mathematics](deliverable/MATH.md) · [Hardware](deliverable/HARDWARE.md) · [Sources](deliverable/SOURCES.md)

Fourteen bilinear circuits passed 33,394 exact coefficient checks. No 48-product integer 4×4 or 22-product integer 3×3 circuit was found. The 48-product dyadic formula is prior work. Its factor denominator two is minimal for that list of terms.

| Product | Products | Additions |
|---|---:|---:|
| Integer 3×3 | 23 | 55 |
| Integer 2×4×4 and 3×4×4 | 26 and 38 | 81 and 122 |
| Integer 4×4 | 49 | 155 |
| Dyadic 4×4 | 48 | 200 plus 4 halvings |
| F₂ 4×4, original AlphaTensor maps | 47 | 177, down from 178 |
| F₂ 4×4, changed maps and published C3 | 47 | 169 and 166 |
| Symmetric 4×4 over integers, F₂ and dyadics | 32, 32 and 30 | 152, 121 and 186 |

For the selected maps 55 and 155 are minimum counts. Global additive optimality remains open. The [parity test](deliverable/Parity.lean) rules out lifting the 47-product seed modulo four. The separate Python check covers all 16,215 three-term choices within their spans and all 141 single-axis split families.

The scheduler passed 450 profiles and 144 additional clock comparisons. Stride 13 and XOR tied at zero bank replays. Consumer bubbles vanish when fetch fits inside compute. The long-latency controls did stall. Apple bank geometry is assumed.

The CPU-only run used hidden CUDA devices, OMP_NUM_THREADS=2 and disabled Python bytecode. No GPU calls were made. The offline CUDA assembler reported zero spills in 18 instances. Metal remains uncompiled. The Weft check matched 512 packed blocks.

C++17 search replay and the three isolated Python modes passed. Lean 4.37.1 passed the warning-strict build and fresh verbose replay of Circuits, Dial and Parity. Only Init was imported. All four study documents passed the strict duplicate and prose checks.

[SHA256SUMS](deliverable/SHA256SUMS) passed 76 of 76 checks. Its SHA-256 is `620b75d40672a069c8dff7a5048dcfcde2fb08e882c2609ce87c0311899667c7`.
