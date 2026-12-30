# Reproduction and evidence

## Portable evidence audit

Unpack the release into a clean directory. Python 3.14 on Linux was used in the study. No weights, third-party modules, external inputs or network calls are needed for this check.

```sh
export WEIGHTS=0 CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
export PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
sha256sum -c SHA256SUMS
/usr/bin/python3 -I -B verify_study58.py
/usr/bin/python3 -I -B mutate_study58.py
/usr/bin/python3 -I -B run_r4.py
```

The last command copies only manifest entries plus the manifest into a temporary read-only directory. It runs both programs in six isolated subprocesses with empty homes, checks output parity and removes the copy. Three seed computations can run concurrently within a verification process. The verifier fails on missing or inconsistent evidence. Scientific failures are explicit rows. A successful verifier exit means those rows agree with the evidence.

## GPU replication

Work in a separate empty directory. Copy only the released Python, shell and CUDA sources, support, inputs, MODELS.json, bpe.gz, PROTOCOL.md, REPRODUCE.md and DATA.md into it. Create raw and build directories. The GPU runner expects the pinned RTX 3080 Laptop GPU, compatible CUDA and nvcc for sm_86, English libstemmer, the same Python environment with the packages imported in worker58.py and engine55.py, and the exact offline Hugging Face snapshots in MODELS.json. The relative locations below match the recorded launcher. The guard is supplied for a fresh environment. Verify its hash in MODELS.json before use. Preserve any existing guard installation.

```sh
mkdir -p raw build "$HOME/Projects/expedition/scripts"
test -e "$HOME/Projects/expedition/scripts/host_resource_guard.py" || cp support/host_resource_guard.py "$HOME/Projects/expedition/scripts/"
export PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
/usr/bin/python3 -I -B forensic58.py > FORENSICS.json
bash compile.sh
/usr/bin/python3 -I -B register58.py
./guard.sh fit_instruct
/usr/bin/python3 -I -B lock58.py
./evaluate58.sh
WEIGHTS=0 CUDA_VISIBLE_DEVICES="" /usr/bin/python3 -I -B release58.py
```

The guard invokes the GPU interpreter at `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`. The fit reconstructs the exact old seed archives from development data. The lock aborts on any archive drift. A different version of the runtime can change tensor serialization or arithmetic. The two old comparator tapes are included in inputs/history. OOD-58 comparator scores are measured directly. The Base check can be omitted by the schedule when less than 65 seconds remain before ASTRA58_DEADLINE, a Unix time in seconds. The original run used a common time budget. Running the evaluation without a deadline requests Base too.

The ledger is built locally. The development and model snapshot hashes, English Snowball outputs and registered sources are pinned. tokenizer58.py can regenerate bpe.gz after test opening using the offline tokenizer. The evidence build deletes only the three head archives after their hashes agree with the lock. It generates the CSV files and core receipts, adds the final tables and report, repeats all six checks and verifies every archive member. Package paths are relative. Original GPU timers, votes, operator environment and physical hardware cannot be independently recreated by a CPU verifier.
