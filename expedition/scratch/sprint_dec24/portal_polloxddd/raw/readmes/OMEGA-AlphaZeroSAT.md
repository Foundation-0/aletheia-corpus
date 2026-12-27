# OMEGA AlphaZero SAT Infinity

**One 1,954-parameter PyTorch checkpoint processes DIMACS formulas from 20 to
1,000,000 variables.** The public interface returns a policy over signed
literals and a scalar value. The solver uses policy hints in CaDiCaL and
checks every definitive answer independently.

The largest inference test has **1,000,000 active variables, 4,250,000 clauses
and 12,750,000 literal occurrences**. It produces 2,000,000 scores in one
global graph. This demonstrates input capacity. Search difficulty still
depends on the instance.

This project extends [dmeoli/AlphaZeroSAT](https://github.com/dmeoli/AlphaZeroSAT/tree/6329a5d84e52acaf9d8e3b0669068168799ff333).
The original CNNs, MiniSat MCTS and replay buffer are preserved. The new model
is registered as `sparse` in [models_torch.py](models_torch.py) and works with
[AZTrainer](alphazero_torch.py). See [provenance](docs/PROVENANCE.md) and
the [upstream README](README.upstream.md).

## Quick start

Use Linux, Python 3.12, a C/C++ compiler, make, Python headers and zlib
headers. Run the following commands from the repository root.

```bash
python3 -m venv .venv
source .venv/bin/activate
python -m pip install --index-url https://download.pytorch.org/whl/cpu torch==2.9.1+cpu
python -m pip install -r requirements-repro.txt
make all PYTHON=python

python -m omega solve examples/sat.cnf --out work/sat
python -m omega.verify examples/sat.cnf --model work/sat/assignment.sol

python -m omega solve examples/unsat.cnf --out work/unsat
python -m omega.verify examples/unsat.cnf --proof work/unsat/proof.drat
```

For inference alone, install `requirements.txt`. The optional `make io`
tokenizer accelerates numeric DIMACS files. Python handles compressed inputs
and uncommon syntax. `make verifier` builds the independent DRAT checker.
Only self-play needs `make legacy` and the training dependencies.

## Run a million-variable example

```bash
python -m omega.generate planted 1000000 work/large.cnf --seed 1008100 --ratio 4.25
python -m omega infer work/large.cnf --out work/policy --timeout 180
python -m omega.generate chain-unsat 1000000 work/chain.cnf
python -m omega solve work/chain.cnf --out work/chain --timeout 180
python -m omega.verify work/chain.cnf --proof work/chain/proof.drat
```

Use an empty `--out` directory for each command or omit the option for a new
directory under `artifacts/`. Each run writes `result.json`. The `infer`
command also saves `policy.npz` with `logits`, `policy` and `value`.
For variable `i` numbered from 1, the positive and negative scores occupy
indices `2*(i-1)` and `2*(i-1)+1`. Absent literals have zero probability.
A formula with no occurrences has an all-zero policy.

| Status | Meaning | Output |
|---|---|---|
| `INFERRED` | One policy/value evaluation | `policy.npz` |
| `SAT` | A complete assignment passed a clause-by-clause check | `assignment.sol` |
| `UNSAT` | DRAT-trim verified a refutation | `proof.drat` |
| `UNKNOWN` | A budget ran out, the input failed, or a certificate could not be verified | Reason in `result.json` |

The CLI exits with code 0 for a completed inference or verified answer,
and 2 for `UNKNOWN` or bad arguments. `--timeout` covers worker startup,
reading, inference, symbolic search and checking. `--conflicts` sets an
optional solver budget. `--chunk` bounds temporary edge gathers. Node states,
the sparse input and the policy still require memory proportional to their size.
The reference measurements use CPU with one thread. CUDA is optional.

## Reuse the exact same model in Python

```python
from omega.cnf import read_dimacs
from omega.inference import Predictor

net = Predictor()
for path in ["examples/sat.cnf", "work/large.cnf"]:
    formula = read_dimacs(path)
    pred = net.predict(formula)
    print(net.sha256, net.net.trainable_parameters, pred.policy.shape, pred.value)
```

`AZTrainer()` selects the sparse model when no dimensions are supplied.
Use `trainer.load("checkpoints/omega.pt")` and `trainer.predict(formula)`
to obtain batched raw logits and values. Existing calls to
`AZTrainer(120, 20)` still select Model3.

## Reproduce the experiments

```bash
python -m pytest -q
python -m omega.train --output work/retrained/omega.pt
python -m omega.scale --stem work/scaling
python -m omega.satlib --folder work/satlib
python -m omega.benchmark --satlib work/satlib --folder work/bench --stem work/benchmark
```

Each benchmark invocation needs a fresh run directory. For a short offline
check, use `python -m omega.benchmark --sizes 20 100 --folder work/small --stem work/small`.
The full suite uses independent workers, time limits and four engines.
Input generation is excluded from their clocks. The SATLIB download checks
archive hashes. Omit `--satlib` to run only the synthetic suite.

## Scope

* The [trained checkpoint](checkpoints/omega.pt) and [training log](checkpoints/omega.json)
  use the original small-game MCTS environment with a curriculum from 12
  through 20 variables. The existing game interface stays at 120 rows and
  20 variables. Bounds checks prevent feeding a large formula to it.
* Large inputs follow a separate sparse DIMACS path. The network supplies
  one preferred sign per active variable via PySAT's `set_phases`. CaDiCaL
  controls branching, propagation, backtracking and restarts. The value
  head participates in self-play and never certifies a formula.
* Growing the input leaves all trainable tensors unchanged. Neither a fast
  forward pass nor a short proof on a structured family implies a general
  linear-time SAT solver.

Read the [architecture and complexity notes](docs/ARCHITECTURE.md) and
[verification protocol](docs/VERIFICATION.md) for details.

## Attribution

Based on Wang and Rompf, [From Gameplay to Symbolic Reasoning](https://arxiv.org/abs/1802.05340),
the PyTorch AlphaZeroSAT port and MiniSat. The literal/clause representation
uses established message-passing ideas from [NeuroSAT](https://arxiv.org/abs/1802.03685).
See [LICENSE](LICENSE), [MiniSat's license](MCTSminisat/LICENSE) and the
[DRAT-trim license](third_party/drat-trim/LICENSE).
