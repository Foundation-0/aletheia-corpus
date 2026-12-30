# Reproducing ASTRA-34-GPU

## Read-only verification

Run in this directory. Keep the sibling `../astra32_gpu_eq_window_nl4` archive read-only and in place. It supplies the six FP32 core files, the three diagnostic input tapes and original plan. No frozen model arrays are duplicated here. The only local weights are three small sets of learned router heads. The CPU verifier and mutator use the Python standard library. They require no live GPU.

```bash
export PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
py="$HOME/.venvs/aletheia-gpu/bin/python3"
sha256sum -c SHA256SUMS
"$py" -I -B verify_astra34_gpu.py
"$py" -I -B mutate_astra34_gpu.py
"$py" -I -B run_r4.py
```

The verifier regenerates all prompt bytes, checks model weight arrays, replays the recorded sparse role pointers, events, overwrite and shuffle logic, then compares the reconstructed tables and decisions with the released files. It checks all recorded causal-cut logits by digests and reported differences. It checks phase continuations directly, integrates NVML power samples and uses exact integer products for performance decisions. It does not rerun neural inference. All mutations are in memory. The two tools each reproduce their own stdout under all three interpreter modes.

## Fresh GPU measurements

Use a new empty sibling directory for a replication. The worker launchers reject existing measurements. Keep the original study unchanged. Use the same environment, Torch 2.15.0+cu132, Triton 3.9.0, Flash SDPA, an 8 GiB RTX 3080 Laptop GPU and the offline WikiText-2 raw v1 parquet files pinned in the plan. Set `WIKITEXT2_DIR` only if these are outside the locally cached snapshots. The wrappers call the resource guard in the research scripts directory with 10 GiB of available host RAM, idle GPU checks and a 2,400-second timeout per process. The full queue runs sequentially.

```bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
py="$HOME/.venvs/aletheia-gpu/bin/python3"
out=../astra34_fresh
mkdir "$out"
mkdir "$out"/{diag,raw,reference,weights}
cp *.py *.sh *.utf8.gz DEVELOPMENT.md DEVELOPMENT.sha256 "$out/"
cp reference/ASTRA32_DIFFERENCES.csv "$out/reference/"
cp -r reference/preflight "$out/reference/"
cd "$out"
./diagnostic.sh baseline no_reduction fp32_head fp32_mix workspace split_down split_down_qkv fp32_down no_splitk split_qkv_no_reduction
./diagnostic.sh dev
"$py" -I -B register.py
replication_seal=$(sha256sum PREREGISTRATION.json | cut -d " " -f 1)
sha256sum -c PREREGISTRATION.sha256
"$py" -I -B test_router.py
./queue.sh W24017 W24043 W24089 J24017 J24043 J24089 N24017 N24043 N24089 E24017 E24043 E24089 D24017 D24043 D24089
```

For an independent replication the timestamps and diagnostic files generate a different plan hash. Record and check the new seal before the first worker runs. The following commands bind only the replication copy of the audit to that recorded plan and leave the original study untouched. The report renderer includes discussion of the original preflight and results. Check all wording against the new measurements before using it for a replication.

```bash
test "$(basename "$PWD")" = astra34_fresh
test "$replication_seal" = "$(sha256sum PREREGISTRATION.json | cut -d " " -f 1)"
sed -i "s/^SEAL=.*/SEAL='$replication_seal'/" evidence.py
"$py" -I -B tables.py
"$py" -I -B mutate_astra34_gpu.py --collect
"$py" -I -B run_r4.py --collect
"$py" -I -B finalize.py
sha256sum -c SHA256SUMS
```

The fresh runs will have different timing and power traces. Do not overwrite an earlier measurement or mix runs. Keep the pilot and final records together. A failed scientific gate is reported as a result. A failed integrity check stops verification.
