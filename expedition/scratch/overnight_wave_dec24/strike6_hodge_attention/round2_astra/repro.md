## Reproduce the checks

Run from this directory on Linux with Bash, Python, NumPy and PyTorch. The exact checks and receipt verification use only Python's standard library and GNU coreutils.

```bash
sha256sum -c SHA256SUMS
./check_exact.sh
python3 -I -B verify_run.py
CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 python3 -B test_hodge.py -v
```

The rational suite must print 46 passes with empty stderr in each of three interpreter modes. Its stdout SHA-256 is `0a74742462fbbbf310c22c963ffcff2a2864765ccbc4e6daf7c4b5d573053189`. The separate tests exercise the sharp bound, switching example, weighted metric, initialization and frozen operator. A verified receipt can contain a failed scientific test.

### Train on a GPU

The recorded environment used Python 3.12.16, PyTorch 2.15.0+cu132, NumPy 2.5.5, CUDA 13.2 and driver 615.78.08. GPU training requires a visible NVIDIA device 0, NVML, `nvidia-smi` and the external `host_resource_guard.py` on PATH or supplied through `HOST_RESOURCE_GUARD`. The guard used here has SHA-256 `75524392f04a80e57df296c4daa33b43ccbc08f588f7f595fba0c6766f9a8f48`.

Run in a fresh directory to keep the recorded evidence intact.

```bash
set -euo pipefail
export BENCH_PYTHON="$(command -v python3)"
export HOST_RESOURCE_GUARD="${HOST_RESOURCE_GUARD:-$(command -v host_resource_guard.py)}"
work=$(mktemp -d)
cp gpu_bench_hodge_attention.py run_guarded.sh verify_run.py "$work/"
(
  cd "$work"
  ./run_guarded.sh --regime all --seeds 0,1,2,3,4
  python3 -I -B verify_run.py
)
```

The launcher requests the heavy pool, 10 GiB available host memory, an idle GPU, a 900 second wait and a 900 second execution limit. The program syncs the verdict file and its directory before CUDA cleanup, then records the final allocation and syncs again. Floating point runs and power traces can vary. No trained weights are saved.
