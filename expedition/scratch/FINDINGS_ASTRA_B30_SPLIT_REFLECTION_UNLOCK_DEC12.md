# Split parity six-cubes and packed SmolLM2 KV
[PR #121](https://github.com/Foundation-0/incentre-lattices/pull/121) at [ca191f9620a67fb610d4ae729a2796c8d54bdf86](https://github.com/Foundation-0/incentre-lattices/commit/ca191f9620a67fb610d4ae729a2796c8d54bdf86).
[CI](https://github.com/Foundation-0/incentre-lattices/actions/runs/49030886598) passed 3/3 on Python 3.11, 3.12 and 3.13. Clean-archive make verify also passed.
[Exact replay](https://github.com/Foundation-0/incentre-lattices/blob/ca191f9620a67fb610d4ae729a2796c8d54bdf86/studies/nonsimplex_sphere_cover/certificate.json) and [benchmark](https://github.com/Foundation-0/incentre-lattices/blob/ca191f9620a67fb610d4ae729a2796c8d54bdf86/studies/nonsimplex_sphere_cover/BENCHMARK.md).

m=4 at 23184/98209 gives L ≥ 11257501249/20365011074. The harmonic minimum is 68 at √5−2.
m=6 at 5/29 gives L ≥ 483/866. At 217/1250 it gives L ≥ 1797945/3219178 ≈ 0.55851059 > 41/74.
The latter passed 414,720 facet pairs and 475,983 generator tests over 1,647 representatives.
The shared-edge Gram ceiling is within 0.000005. The unrestricted optimum and human review remain open.

SmolLM2-135M, 30 layers, 512 WikiText-2 predictions. Uncompressed PPL 15.50.
| Format | 2.25 bpe PPL / KL | 3 bpe PPL / KL |
|---|---:|---:|
| raw_cover | 774.24 / 3.8315 | 538.90 / 3.4670 |
| chad64_axis8 | 782.58 / 3.8597 | 982.35 / 4.0271 |
| chad64_cube16 | 258.97 / 2.7348 | 232.42 / 2.6444 |
| chad64_parity16 | 284.51 / 2.8816 | 178.83 / 2.4300 |
| chad64_oct_crown16 | 284.71 / 2.9100 | 195.74 / 2.5061 |
| chad64_D4_24 | — | 91.72 / 1.6797 |
| chad64_E8_240 | — | 214.13 / 2.5788 |
| gt_thorp192_cube16 | 156.00 / 2.2790 | 119.92 / 1.9770 |
| gt_thorp192_D4_24 | — | 71.21 / 1.4632 |

WIN for centered crown over centered axis and raw cover at both rates. GT cube and GT D4 lead their respective rates.
All compressed formats have much higher PPL than the uncompressed baseline. The frozen K/V means cost 46,080 shared bytes and zero bits per additional token.
Strict C11, ASan/UBSan with leak detection, three isolated replays and safety scan passed. WEIGHTS=0.
Offline single-thread CPU, peak RSS 571,356 KiB. Only the study directory changed.
