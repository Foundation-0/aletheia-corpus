# Finish Puli 1.5 SOP-27 Why-Peel (`verify_puli15_bitbudget.py` Already Exists)

`verify_puli15_bitbudget.py` is already written in this directory (27 KB). Do NOT rewrite it from scratch.
1. Run `3x R4` on `verify_puli15_bitbudget.py` (`python3 -I -B`, `-I -O -B`, `-I -B -W error`): confirm exit 0, zero stderr, non-empty output, and identical SHA-256 across all 3 runs (only patch if a check fails or syntax/warning triggers).
2. Using the verified exact outputs from `verify_puli15_bitbudget.py` + `FINDINGS.md` + `PULI15_EXCAVATION_REPORT.md`, write:
   - **`SOP27_WHY_PEEL_PULI15.md`** covering:
     - Stage A -> B bare operator decomposition (`OP-1` base-3 5-trits/byte + 8x2b gain LUT + log2 scale; `OP-2` 512x512 FWHT + learned diagonal; `OP-3` low-rank residual `B@A`; `OP-4` mixed precision allocation; `OP-5` IEEE-754 FP16 `0xC000C000` bit-slip trick).
     - Mandatory **T1–T4 False-Bedrock Sieve** on Surprise A (90% claim with undisclosed QAT/distillation + unpacked 16-bit vLLM Terminal-Bench eval vs 2-prompt packed check) and Surprise B (`MuSR` 83% drop vs `Underdog Tool Bench` 99% retention). Tag each layer `T1`/`T2`/`T3`/`T4` or `FALSE_BEDROCK_SUSPECT` + open boundary.
     - Concrete engineering transfers for (a) M1 Max Apple Silicon (`Moissanite-Labs/kernels#52`: Metal FP16 bit-slip + 5-trits/byte + FWHT-512 + mandatory packed-vs-unpacked parity gate) and (b) our RTX 3080 / `SphereMap-v2` / `SiliQuant` pipeline (falsifiable Stage-1 kill gate for `8x2b` sub-block gain LUT + `B@A` low-rank residual under pure PTQ without private QAT).
   - **`FINDINGS_WHY_PEEL.md`** (`<=20` lines): exact verified numbers, `3x R4` SHA-256, T1–T4 verdicts, and top-2 testable experiments.

Zero `/home/` paths in output files, zero repo edits/pushes.
