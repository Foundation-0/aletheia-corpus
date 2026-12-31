# Molecular chirality study receipt

The [study report](bio_chirality_avgflow_u3p/STUDY_REPORT.md) and [mathematical derivation](bio_chirality_avgflow_u3p/MANUSCRIPT.md) cover 14 synthetic chiral pairs and six achiral controls. The calculations ran on CPU with the Python standard library. The two prescribed local references supplied mathematics. The printed equation was checked against [Harris, Kamien and Lubensky, version 2, page 6](https://arxiv.org/pdf/cond-mat/9901174#page=6). All implementations and test coordinates were independently constructed from the definitions.

## Results and kill gates

| Arm | Evidence | Decision |
|---|---|---|
| A | The rotation-averaged conditional velocity uses only squared edge lengths. All 14 mirror pairs tied with gap 0/1 and binary64 gap 0.0. Balanced accuracy is 50.0%. | KG-1 passed |
| B | Every selected odd score reversed sign on its mirror, giving 14/14 pairs separated (100.0%). All six controls vanished. Seven rational rotations gave 0/1 residual over 280 full scalar records and 3,360 harmonic components. | KG-2 passed |
| C | Measured and printed quartics gave -49 and -98 at (1,2,3), then **+21 and -63 at (1,2,4)**. The determinant 5145/1 excludes any constant rescaling. Four of seven parameter choices had opposite signs. | KG-3 passed |

The centered orbit contraction equals abc V (U - 3P). With the same prefactor, the printed factor U - 4P changes +90720 to -272160 at (1,2,4). The quartic alone is parity even. The sign comparison uses the same normalization in each column.

The free algebra excludes odd degrees 1, 3 and 5 at a fixed origin, and also 7 after centering. Four-point witnesses give -999/1 in degree seven and 6451200/1 in degree nine. The marked example uses weights 1, 2, 4, 7. Distinguishing pairs using class-specific channels does not calibrate a universal chemical L/D label. The parity obstruction concerns even inputs. Proper rotation averaging also preserves odd invariants.

On the five-angle grid, the naive ratio had 4 NaN outcomes and its angle slope had 4 infinite outcomes under explicit IEEE handling of division by zero. All stable outputs were finite. Maximum absolute matrix error was 1.009713856728258e-15 for ranks 1 through 4 and maximum rotation-vector error was 3.1947824015906196e-21. Identity error was zero. The two Pade denominator minima are 2/5 and 3/14 on [0,3/4].

## Reproduction and independent replay

Both `--write --jobs 2` and `--check --jobs 2` passed. The staged build used the four pinned sources and published the receipt last. Rendered artifacts and replay output agreed byte for byte under `-I -B`, `-I -O -B` and `-I -B -W error`.

```sh
cd bio_chirality_avgflow_u3p
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 PYCACHE=0
python3 -I -B run_r4.py --check --jobs 2
sha256sum --check SHA256SUMS.txt
```

```text
primary exact, binary64 and both documents verified
independent pairs=14 ties=14 separated=14 controls=6 rotations=280 components=3360 flips=4 anchor=+21/-63
{"exception_only": 0, "groups": {"data": 429, "encoding": 4, "logic": 19, "prose": 12, "refusal": 15}, "killed": 479, "misattributions": 0, "survivors": 0}
verified files=9 modes=3 byte-identical PYCACHE=0
```

The pinned suite rejected 479 mutations per mode. Raw text, decoded JSON and folded Python literals were checked across the nine files including the receipt. No forbidden identifiers, personal paths, excluded names, long dashes, bare assertions or bytecode caches were found. All eight entries in the manifest passed. The manifest itself has SHA-256 `6bdf368830317d03aec7db42ae45d86752ff58cb88d57847b7723bcbed53dc2e`.

## Full SHA256SUMS.txt

```text
ecee713e6543539fbe1e2ffcf4a47b0693d7a41038a51435ed3e3cad111fc5da  MANUSCRIPT.md
5310eb645fc4666521d1d749b2e292e667599572e3d385e0be8120914329a29d  R4_RECEIPT.json
97d55402f5b5fd2ae692576e1ddadf2476710712798f09601a500d4111c161cc  STUDY_REPORT.md
54db8388c1de549ef9fb00059520ee490d93db1a82c3e409c1b8a0db126002ad  bio_chirality_certificates.json
54926a6a9f66dda894cb523b8df8ce266f67b3fc4331925ddd9ff38b5d60f59e  independent_checks.py
927c8b39538d529154d1a7b83087ccc813292abc527a0ac983dfeeb4e17a444b  mutate_bio_chirality.py
49cd7c73247ad3fc87d440e952c3fc9581550e38cad03cfc7ef18e6d34da543f  run_r4.py
e7d11ea4705b12a9579dc3984959bfcf40d8487a1df3bd1c87700e86e491cb70  verify_bio_chirality.py
```
