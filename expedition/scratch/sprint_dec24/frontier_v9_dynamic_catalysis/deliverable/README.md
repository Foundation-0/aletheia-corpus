# Dynamic electrocatalysis audit

This CPU-only model tests whether periodic voltage improves nitrogen reduction at fixed energy cost. It includes a C solver, two independent Python checks and Lean proofs. The [summary](FINDINGS.md) gives the main result. The [audit](AUDIT_FINDINGS.md) explains the chemistry, failure cases and prior work.

## Numerical reproduction

Run these commands from the directory containing this file. The reference environment used Linux x86-64, CPython 3.14.8, GCC 16.2.1 and the system math library. Python uses only its standard library. The audit uses the POSIX fork start method. No installation or network access is required in that environment.

```sh
set -e
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
sha256sum -c SHA256SUMS
python3 -I -B run_all.py
python3 -I -O -B run_all.py
python3 -I -B -W error run_all.py
sha256sum -c SHA256SUMS
```

Each run checks Python syntax trees, compiles the library and boundary probes in a temporary directory, runs the seeded search, then runs both verifiers. It uses three search threads or up to four verification workers. Each mode passes its optimisation and warning settings to the child interpreters.

The runner compares all three fresh JSON files byte for byte with the sealed copies. Different compiler, math library or Python versions can change floating-point searches. To inspect another build, use `python3 -I -B run_all.py --out-dir ../local-results`. That command writes new copies after both verifiers pass.

| File | Contents |
|---|---|
| `results.json` | Search candidates, reference constants, phase certificate and ideal frequency response |
| `audit_results.json` | Independent static comparisons, nonlinear sweeps, energy balances, controls and refinements |
| `receipt.json` | Build flags, summaries and hashes of both numerical files |
| `SHA256SUMS` | Every shipped file except the manifest itself |

To check existing results without searching, run `python3 -I -B independent_verifier.py results.json` and `python3 -I -B audit_verifier.py results.json`. The second accepts `--out FILE`. Both read JSON and load no solver code.

The final numerical runs took 41.952, 42.182 and 39.129 seconds in the order above. An earlier build took 74.672 seconds under load. Runtime varies with hardware and contention. All three runs produced identical JSON files.

The optional memory and arithmetic probes passed locally. They need a compiler with AddressSanitizer and UndefinedBehaviorSanitizer.

```sh
set -e
tmp=$(mktemp -d)
cc -std=c99 -O2 -Wall -Wextra -Werror -ffp-contract=off -fno-fast-math \
  -fsanitize=address,undefined -fno-sanitize-recover=all kernel_checks.c -lm -o "$tmp/probe"
"$tmp/probe"
rm "$tmp/probe"
rmdir "$tmp"
```

## Offline Lean replay

[The proof guide](THEOREM_AND_LEAN_BLUEPRINT.md) maps the 25 statements to their assumptions. Replay is separate from the numerical runs. Use preinstalled Lean 4.34.1, its matching leanchecker and an existing Mathlib 4.34.1 checkout with compiled dependencies. The reference Mathlib revision is `d13f23b723b8a846827a245b89c10fc7d3f11612`.

If LEAN_PATH already points to the compiled libraries by absolute path, skip the two lines that set it. Otherwise set PROJECT to the absolute path of an existing Lean project whose package directory contains Mathlib and its dependencies. These commands read local files only.

```sh
set -e
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1
export PATH="$HOME/.local/bin:$PATH"
LEAN_PATH=$(printf '%s:' "$PROJECT"/.lake/packages/*/.lake/build/lib/lean)
export LEAN_PATH
log=$(mktemp)
./check_lean.sh > "$log"
cmp "$log" lean_replay.txt
rm "$log"
```

The script builds in a temporary directory and checks each theorem's printed axiom list against `propext`, `Classical.choice` and `Quot.sound`. It calls `leanchecker --fresh` on the module and its imports. This can take several minutes. The replay covers algebra. The floating-point results require the numerical tests above.
