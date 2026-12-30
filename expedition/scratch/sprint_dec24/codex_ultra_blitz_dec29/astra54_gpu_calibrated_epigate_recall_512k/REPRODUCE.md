# Reproducing ASTRA 54

Run commands from this directory. The release uses relative paths to the original ASTRA 38 compressed prose, the ASTRA 44 generator, the ASTRA 48 and 52 archives and the two local Qwen snapshots. See the input pins in PREREGISTRATION.json and MODELS.json. No network download is used.

## Verify without running a model

The system Python needs a standard library with hashlib.file_digest. The verifier reads the cached BF16 files directly and checks the registered BPE tokenizer and all action records. It does not load a neural framework. The CPU mutation program injects individual faults in memory. It does not edit this release.

```bash
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
sha256sum -c SHA256SUMS
for script in verify_study54.py mutate_study54.py; do
  python3 -I -B "$script"
  python3 -I -O -B "$script"
  python3 -I -B -W error "$script"
done
```

The checkpoint SHA-256 in MODELS.json under files is a file hash. The opening, closing and CPU fingerprints hash sorted parameter names, a zero separator and the exact contiguous BF16 bytes. They differ from the file hash. The verifier imports no GPU libraries. The Snowball supplement can be independently regenerated in a scratch copy with the system libstemmer and stem_audit54.py. Its list contains hashes of additional excluded ID words. The pure standard library verifier checks the pinned list and computes explicit word and suffix intersections. The unmodified brief and changing session log are workspace inputs outside the release.

## Repeat the experiment

Use an empty sibling directory and preserve this evidence. The reproduction script refuses an occupied destination. Run `bash reproduce54.sh ../astra54_replication` on the original host. It copies the first discarded diagnostic's historic receipts for audit only. No model parameters from that diagnostic exist. It runs only the stricter diagnostic, then registers, fits, locks, opens, evaluates and removes the six new head files. Replications are unblinded with respect to the already published test evidence. They do not constitute independent preregistered discoveries.

The original CUDA toolchain, local GPU virtual environment, host guard and two offline model revisions are required. The script uses sequential guard admissions. When an admission is refused before a worker starts, resolve the availability issue and resume from the unstarted phase. evaluate54.sh checks completed receipts before skipping a phase. Never run two GPU phases together. The guard script checks admission again for every phase.

The held evaluation runs one model and seed at a time. Only Instruct produces deployed events. The Base diagnostics consume the identical saved pointer outputs with independently computed Base features and prompts. The GPU direct paths fork once at the last 224 tokens for each of seven streams. The separate CPU byte audit reconstructs all 35 paths from their beginnings. In the serving harness all input chunks are staged before the clock starts. The density fixture is separate from the two primary repeats.

publish54.py builds tables and injects faults, captures the six isolated executions, writes the report and seals the release. It then reruns all six modes against the final manifest and requires identical receipts. R4_PARITY.json records the common run data. The verifier distinguishes a first capture in a fresh build from final verification. New process times, power samples and checkpoint serialization hashes may differ between replications. The report generator includes this run's interpretation. Review any new numerical results before reusing its narrative.
