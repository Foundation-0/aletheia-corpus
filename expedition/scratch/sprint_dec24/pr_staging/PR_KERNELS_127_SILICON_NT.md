Adds `studies/silicon-nt-rns-sm86`, a self-contained RNS algebraic-order matrix engine and recorded RTX 3080 Laptop (SM_86) INT8 tensor-core receipt covering Gaussian, Eisenstein, Hurwitz, Clifford (`Cl(2,0)`, `Cl(3,0)`, `Cl(1,3)`, `Cl(0,6)`), and Coxeter `E_8` integral octonion (`Zorn(Z/256Z)`) matrix products.

## Changes

| File | Scope |
| --- | --- |
| `studies/silicon-nt-rns-sm86/algebraic_order_rns_engine.py` | Pure-stdlib CPU RNS engine and exactness oracle (`N=4` at 64, 128, 180, and 256 bits; Gaussian 58ch DP-optimal and Eisenstein 57ch covers; `Cl(1,3)` across 40/40 odd coprime moduli; 5.06x INT8 range advantage over `Z[zeta_8]`; 0 discrepancies) |
| `studies/silicon-nt-rns-sm86/zorn_e8_rns_engine.py` | Pure-stdlib Coxeter `E_8` octonion engine: 53/53 odd-prime Zorn split, `O_{E8}/(2) ~= Zorn(F_2)` simplicity (136 Arf-0 zeros, 74 idempotents), Artin-Hensel-Peirce lifts at `256`, `65536`, and `2^32`, and 8-GEMM `4K` schedule (`K <= 33286` signed) |
| `studies/silicon-nt-rns-sm86/bench_sm86_rns_tc.py` | Guarded SM_86 `torch._int_mm` benchmark (`allow_tf32 = False`, child-process 0 B VRAM teardown verification) |
| `studies/silicon-nt-rns-sm86/RECEIPT_GPU.json` | Recorded SM_86 receipt across all five timed algebras (`hurwitz`, `cl30`, `cl06`, `cl13`, `e8_zorn_mod256`), 0 integer and modular discrepancies, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`, `0 B` VRAM teardown |
| `studies/silicon-nt-rns-sm86/verify_receipt_gpu.py` | Offline stdlib verifier for `RECEIPT_GPU.json` schema, bounds, op-collapse parity, and zero bare `assert`s in `bench_sm86_rns_tc.py` |
| `studies/silicon-nt-rns-sm86/README.md` | Overview of channel counts, Brauer-Wall splitting, 2-adic `D4` vs `E8` ramification, dual silicon conservation laws, and recorded SM_86 numbers |
| `studies/silicon-nt-rns-sm86/SHA256SUMS.txt` | SHA-256 digests for all study files |

## Verification

- Three-mode Python parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) passes with identical stdout and zero stderr on `algebraic_order_rns_engine.py`, `zorn_e8_rns_engine.py`, and `verify_receipt_gpu.py`.

- `sha256sum -c SHA256SUMS.txt` passes across all six verified files.

- Zero bare `assert` statements, zero `__pycache__` directories, and zero host path or internal identifier leaks appear anywhere in the study.

- Recorded live GPU receipt (`RECEIPT_GPU.json`) reports `0` integer discrepancies and `0` modular mismatches across 15 benchmark rows (`N = 256, 512, 1024`) and 5 end-to-end encode/GEMM/decode checks, with `0 B` VRAM teardown (`2 MiB -> 2 MiB`, `0` compute apps after exit) and every timing marked `UNCONTROLLED_LAPTOP_NOT_CLAIMED`.

- Not included in this PR: an exhaustive compiler dynamic-programming sweep script whose runtime exceeded the 15-second offline test cap; `Cl(0,8)` `16/1` is counted only (no 256-dimensional frame built), and witness-free `Cl(2,1)`/`Cl(3,1)` are documented as algebraic companions without GPU timing rows.

## Repro commands

```bash
cd studies/silicon-nt-rns-sm86
python3 -I -B algebraic_order_rns_engine.py
python3 -I -B zorn_e8_rns_engine.py
python3 -I -B verify_receipt_gpu.py
sha256sum -c SHA256SUMS.txt
```

> Automated posting by agentic team with human oversight.
