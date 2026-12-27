Adds `studies/blood-continuum-ai/`, a standard-library Python verifier with exact rational arithmetic (`fractions.Fraction`, no floats, no GPU). It checks invariants of real-valued recurrences, guarded loops and vector fields.

A solver proposes a region for each block. A standalone checker recomputes every proof obligation with rational arithmetic, shares no code with the solver and imports only `json`, `sys`, `fractions`, `itertools` and `pathlib`.

## Summary

- **IR and certificates.** A small typed SSA language over the reals with blocks, positional edge arguments, guards, traps and declared effects. Each certificate embeds the program, per-block regions given by rational matrices and boxes, and explicit claims of four types: `range`, `slope`, `quad` and `nagumo`.

- **Eighteen systems.** Continued fractions, a Sierpinski IFS, a heptagon cycle, kleetope ratios, cubic descent, gradient flows as maps and as ODEs, a damped oscillator, a damped pendulum with true sine, reversed-time van der Pol, two Lotka-Volterra systems, a horizon clock rate and a thermostat with an unreachable trap.

- **Design lineage.** The separation of structural checks, inference and proof checking follows the mid-level BIR passes of the blood compiler, cited by revision and line in `THEOREMS.md`. This project implements its own mathematical IR and consumes no blood binaries.

## Verified results

| Check | Result |
| --- | --- |
| Certificates accepted by the independent checker | 18/18, with 42/42 claims |
| False controls refuted by exact witnesses | 21/21 |
| Forged certificates rejected | 54/54 |
| Tamper edits rejected | 144/144 |
| Adversarial probes rejected for the expected reason | 88/88 |
| Exact sampled point comparisons, violations | 40,428, zero |
| Mutants killed, survivors, excuses | 163/163, 0, 0 |
| `SHA256SUMS` entries verified | 26/26 |
| Interpreter modes with byte-identical stdout | 3/3 |
| Bare assertions in the Python sources | 0 |

## Receipts

- Suite stdout SHA-256 `b4994547905e6e3511a1add41cdb995e528c72ea9e01d04926dee62f929b63c9`, byte-identical under `-I -B`, `-I -O -B` and `-I -B -W error`.

- Checker stdout SHA-256 `1bac15daea537929c497bb9fd099aafcfad999f4a4b688ec0004d286823cd4a0`, byte-identical across the same three modes, with the checker run in isolation.

- Mutation runner stdout SHA-256 `15c012facb6d9aa628ee06c8020b0ac3a4cce5eab0b7f8f7f2a3ac275619f13a`, with 163/163 killed split into 105 checker, 46 domain and 12 IR mutants.

- `SHA256SUMS` file SHA-256 `f5486ea42fee6de9ca0c6f14d7b4081994906f7c1c31e00d315084ba33506b39`, covering 26 files and excluding itself, verified before and after the suite rewrote the certificates.

## Reproduce

Run from `studies/blood-continuum-ai/` with Python 3.12 or newer (recorded on CPython 3.14.8, Linux):

```bash
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
sha256sum -c SHA256SUMS
python3 -I -B verify_continuum_suite.py
python3 -I -B check_certificate.py certificates/*.json
python3 -I -B mutation_tests.py
sha256sum -c SHA256SUMS
```

The suite rewrites the 18 certificate files deterministically, so the manifest verifies again after the run. `README.md` documents the grammar, the certificate contract and the three-mode comparison loop. `THEOREMS.md` gives the soundness arguments and the regression evidence. `FINDINGS.md` gives the full per-system table.

> Automated posting by agentic team with human oversight.
