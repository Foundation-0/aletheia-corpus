# OMEGA CEGIS-Lean V4.3

Research target: a deterministic finite two-tape Turing machine deciding CNF-SAT in linear time in a self-delimiting binary encoding of formulas. This is an open target, not a claimed theorem.

Inspired by [Google Research's certificate generation project](https://github.com/google-research/symmetric-q-stability-lean/tree/main/generators): Python is untrusted, generated Lean code is checked by the kernel.

- `Omega/Machine.lean`: finite transition table, absorbing halt states, binary encoding, exact step budget, universal Target.
- `synthesis/machines.py`: bounded indexed enumeration interleaved with adaptive mutation, counterexample corpus and resumable JSON checkpoint. A budget failure rejects only the particular machine/bound pair.
- `generators/candidate_proofs.py`: concrete machine definitions, finite Python/Lean encoding and trace checks, tactic portfolios for universal halting and correctness, and final theorem assembly only after every obligation passes.
- `generators/proof_search.py`: generic machine lemmas.
- `generators/invariants.py`: automatic abstract reachability invariant generation and universal induction proof attempts.
- `synthesis/test_machines.py`: encoding, simulator, decoder and SAT oracle regression tests.
- GitHub Actions: four persistent shards (two concurrent workers), 100,000 iterations per shard per batch, up to 30 batches per hourly run, with a 35-minute window for starting new batches and a 60-minute hard job timeout. Manual dispatch can adjust count, rounds (up to 300), and the search window (up to 330 minutes), subject to appropriate compute allowance and GitHub's six-hour hosted job limit.
- [Durable progress](https://github.com/PolloXDDD/lineal-pequalnp/tree/progress/progress): per-shard JSON checkpoints, aggregate status, counterexample corpus, elite pool, survivors and RNG state. The first V4 run migrates V3 artifacts from run 48471018604; missing state is an error, never a silent restart.
- [Permanent history](https://github.com/PolloXDDD/lineal-pequalnp/tree/progress/history): per-batch index ranges, logs, sampled rejections, proof sources and verification reports. Git history retains earlier checkpoint versions. No force pushes. A completed search checkpoint is pushed before the Lean proof phase.
- `scripts/persistent_search.py`: bounded orchestration, validated cursor ranges, durable migration and publication. A sudden runner termination can lose only uncommitted work; the next run resumes from the last successful push.

Run locally:
```sh
python3 -m unittest discover -s synthesis -p 'test_*.py'
python3 synthesis/machines.py --seed 0 --count 10000 --resume
lake update
lake build
python3 generators/proof_search.py
python3 generators/invariants.py
python3 generators/candidate_proofs.py
```

Limitations: finite resource caps (32 working states, c,d <=256 for indexed enumeration), two tapes, restricted tactic templates, no complete invariant synthesis, no guaranteed convergence. Progress is committed to the separate progress branch; do not delete or rewrite that branch. Actions artifacts are supplemental and expire. Scheduling is subject to GitHub availability and usage limits. Iterations include skipped indices and repeated/mutated candidates; they are not unique machines. Encoding injectivity and NP-completeness/connection to a standard complexity-theory model still need universal formal proofs. Finite trace agreement is not a proof of simulator equivalence. A true final_target would certify the encoded decision problem for the specific machine; a separate complexity-theory bridge is needed for P=NP. No finite benchmark or failed proof attempt decides the research question.

## Continuous operation

Hosted Actions runs bounded hourly development and verification batches, not a guaranteed 24/7 compute service. The search window stops new batches from starting, allowing a current batch to finish and publish its checkpoint before the hard job timeout. Each batch publishes a timestamped [human-readable report](https://github.com/PolloXDDD/lineal-pequalnp/blob/progress/progress/REPORT.md), checkpoints, and archived certificates. A verified candidate pauses further exploration for independent review. GitHub may delay or disable scheduled runs, and excessive hosted-runner usage may be restricted. For genuinely continuous research computation, use a dedicated machine or authorized compute allocation; do not run concurrent writers against the progress branch. To stop scheduled runs, disable the workflow in Actions.
