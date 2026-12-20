## Reproduction and numerical audit

Run from `scratch/lpi206_ml_campaign`. All probe executions use the 12 GiB host guard. The probe rechecks its AST, validates the W13-A hash `4b348cdd1f4c84bf6581ef16253bc2a28e76ccd0358657a47331d53aac4e5f54`, hashes each pinned checkpoint and runs offline CPU FP32 with six compute threads. FP64 is used for geometry and probability reductions. No Assert nodes occur in the probe. Timings live outside the sorted, newline-terminated JSON.

```bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1
export GOMP_CPU_AFFINITY='0-3 5-6' OMP_PROC_BIND=true
export MALLOC_MMAP_THRESHOLD_=536870912 MALLOC_TRIM_THRESHOLD_=1073741824
guard="$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py"
py=[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
probe=scripts/probe_w14a_unembed_scalpel_and_q_inversion.py
out=$(mktemp -d)
run_w14a_mode() {
  local mode=$1
  shift
  time python3 -I -B "$guard" --exec --min-mem-gib 12 -- "$py" "$@" "$probe"
  cp w14a_results.json "$out/$mode.json"
}
run_w14a_mode A -I -B
run_w14a_mode B -I -O -B
run_w14a_mode C -I -B -W error
cmp "$out/A.json" "$out/B.json"
cmp "$out/A.json" "$out/C.json"
cmp "$out/B.json" "$out/C.json"
sha256sum "$out"/*.json w14a_results.json "$probe"
python3 -I -B -c 'import ast,sys,pathlib
tree=ast.parse(pathlib.Path(sys.argv[1]).read_text())
print(sum(isinstance(n,ast.Assert) for n in ast.walk(tree)))' "$probe"
```

The first two error columns compare the deletion Δ log P to W13-A and the 30 selected clean logits to the unchanged suffix replay. Closure measures max |g − gᵥ − gᵍ|. Raw dots measure the raw complement against the 30 answer rows. Effective dots measure the strict complement against the 30 gain-weighted rows. FP32 columns use the cast patch before addition, so rounding of the recipient state is a separate source of error. Norm is maximum relative energy-control length error. Cosine is against the full contrast. For the R1 orthogonal edit the maximum cosine was 7.46 × 10⁻⁹ or less and relative norm error below 2.39 × 10⁻⁷. Exact orthogonality is a property of the mathematical operator. Floating-point execution is verified to tolerance.
