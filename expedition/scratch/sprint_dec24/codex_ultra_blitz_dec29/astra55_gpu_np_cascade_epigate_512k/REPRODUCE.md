# ASTRA 55 reproduction

## Verify a public copy

Use CPython 3.11 or newer with the standard library, from the study directory. No model, accelerator, external tokenizer, Snowball library or compilation is needed for these commands.

```sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C WEIGHTS=0
sha256sum -c SHA256SUMS
python3 -I -B verify_study55.py
python3 -I -B mutate_study55.py
```

The verifier checks the manifest, the order of registration, fitting, locking and test opening, every development hash, the full feasible parameter search, the shared proposal masks and the conditional stage-two routes. It regenerates the synthetic examples and every token-exact stream, reconstructs the GPU action tapes and packed tables with an independent Python dictionary, integrates NVML samples and regenerates the CSV tables and report. The mutator injects isolated faults into in-memory records at the corresponding check boundaries. Both exit successfully when the evidence is consistent, including when scientific targets were missed. See GATES.csv for one verdict per gate and GATE_CRITERIA.csv for the evidence behind each decision.

COVERAGE.csv distinguishes complete, incomplete and absent GPU phases. This release preserves 20 completed workers, one interrupted fresh Base worker and nine absent phases. A missing required measurement is a failed evidence requirement. Reconstructing input tokens on CPU cannot fill missing GPU inference, causality or synchronized energy measurements. The verified pools exclude the incomplete worker. Its readable clause records remain in METRICS.csv and PREDICTIONS.csv.gz with freeze_verified=False.

Default verification treats the logged model outputs, the frozen English stem table, the BPE subset and the historical extracts as pinned observations. It cannot independently authenticate the original clock, prove the absence of unpublished runs, reproduce neural activations or infer GPU power from a CPU. SHA256SUMS is an integrity inventory with no external signature.

## Optional checks on the experimental host

```sh
python3 -I -B verify_study55.py --check-local-weights
python3 -I -B -c 'import sys; sys.path.insert(0, "."); from bank55 import quarantine; print(quarantine(True)["english_types"])'
python3 -I -B publish55.py --verify-final
```

The first command also hashes both complete offline snapshots using the pinned revisions in MODELS.json and verifies the restricted BPE ranks against the local tokenizer. Tensor fingerprints hash parameter names in sorted order without the model prefix, a zero separator and exact contiguous BF16 bytes. The separate stem audit compares all 14,500 vocabulary entries against English libstemmer. The final command repeats local verification, all six Python flag modes and a manifest-only copy in a temporary directory with an empty home. That copy is deleted on exit.

The build runs both scripts in all three modes in a read-only manifest-only copy. It first verifies the evidence and core tables, then writes R4_PARITY.json, STANDALONE.json, GATES.csv, GATE_CRITERIA.csv and the report. These five files depend on the initial measurements. The builder reseals the manifest and repeats all six commands and the checksum test in another read-only copy including the five files. Each script must reproduce its captured bytes exactly. Both temporary copies and empty homes are removed. The optional local weight rehash runs outside the copies.

To rebuild derived artifacts from these saved GPU records on the original host, run `python3 -I -B publish55.py` with CUDA hidden. Among the CPU release commands, only the builder and optional snapshot audit read the external model cache. The two default verification commands above are read-only and have no snapshot dependency.

## GPU replication

Use the same offline environment as the recorded run, including the host resource guard, Qwen snapshots, English libstemmer, GPU virtual environment and the CUDA compiler for sm_86. From a working tree with executable shell scripts, run the following with an unused destination.

```sh
bash reproduce55.sh /tmp/reproduction55
```

The script copies the inputs and sources into an empty directory. It compiles the CUDA ledger from source, checks the quarantine, fits the heads, locks one model and arm, runs both banks serially, verifies and removes the six temporary head bundles and builds the release. Every GPU phase goes through guard.sh. It requires an idle GPU and at least 10 GiB available host RAM and uses a 900-second watchdog. A phase that is refused admission has no run receipt. The evaluation script checks for successful exit before skipping a completed phase on resume.

The score files and input rows in this release make any replication unblinded. Only the original preregistration applies to these findings. The report generation and diagnostic interpretation target the recorded hybrid winner. A new run with different evidence requires a fresh interpretation. Timings, power and serialized head digests can vary. Review the interpretation in the generated report before distributing results from a new run.
