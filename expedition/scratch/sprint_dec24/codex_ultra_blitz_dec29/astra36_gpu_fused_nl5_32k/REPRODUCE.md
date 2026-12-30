# Reproduction and audit

Use the current directory beside the read-only ASTRA-34 and ASTRA-32 archives. The standard-library audit reads their pinned model arrays, split files and historical comparison tapes. It imports no code from either sibling. It never calls CUDA.

```bash
export PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
py="$HOME/.venvs/aletheia-gpu/bin/python3"
sha256sum -c SHA256SUMS
"$py" -I -B verify_astra36_gpu.py
"$py" -I -B mutate_astra36_gpu.py
"$py" -I -B run_r4.py
```

The verifier performs a semantic replay of the recorded evidence. Decisions use integers and Decimal. The inherited PREREGISTRATION.json is the ASTRA-34 contract and data pin. This study adds the strict B=1 requirement. The follow-up calibration design was recorded after the initial LF stress test. Raw result names use base for original NL5, cal for LF and prose for NL5-cal. In tables, lf always denotes the LF ablation and cal denotes NL5-cal. N and E hold paired baseline and LF evidence. NP and EP hold the additional prose head results. D stores all six serving arms. Each raw .gz result is UTF-8 JSON. The source history folder retains earlier revisions referenced by completed workers.

The mutation campaign replaces every byte once in each of the three measured decision channels for all four augmented arms, against the corresponding bulk row. It changes each fused probe field, every archived and long target, each paired training loss, each causal digest pair, selected event operands, every metered interval and other declared fields. Kills require an explicit audit failure. The ledger contains family counts and an ordered rejection digest. It does not enumerate all possible coordinated edits.

R4 collection exercises the verifier's core evidence path before rendering. The final read-only R4 command runs both sealed tools under all three interpreter modes without extra arguments. It compares exit codes, stderr and stdout, then checks actual outputs against R4.json. SHA256SUMS excludes itself, the incoming brief and live session log.

## Fresh measurements

Use the same CUDA environment and pinned offline WikiText-2 raw v1 parquet snapshots as the archived experiment. The tested device is an 8 GiB RTX 3080 Laptop, SM 86, with nvcc 13.4, Torch 2.15.0+cu132 and Triton 3.9.0. The wrapper launches one Python interpreter per worker under the canonical heavy lock. It checks available RAM, idle GPU, synchronized torch cleanup and post-exit board memory. Run the following from this directory with a new output name.

```bash
set -euo pipefail
out=../astra36_replication
mkdir "$out"
cp *.py *.cu *.sh PREREGISTRATION.* CALIBRATION.md REPRODUCE.md "$out/"
cd "$out"
./reproduce.sh
```

Fresh timings and power vary. No result is selected from repetitions. Historical prose in publication.py describes the original experiment and should be checked against any replication before publication. The shared library is compiled by compile.sh and loaded only by GPU workers. The archive copies of inference.py and online.py have local changes for read-only router paths and the optional four-relation limit. Their defaults retain three hops. The fusion path selects the three-hop limit for the original G4 grid. The streaming stress check selects four.
