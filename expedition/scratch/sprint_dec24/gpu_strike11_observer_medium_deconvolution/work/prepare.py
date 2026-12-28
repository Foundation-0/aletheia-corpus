from pathlib import Path
p=Path('run_strike11.sh')
t=p.read_text().replace('src=../gpu','src=../../gpu').replace('mkdir "$out/src" "$out/tmp"', '''mkdir "$out/src"
mkdir -m 700 /tmp/g11_scratch
trap 'rm -rf -- /tmp/g11_scratch' EXIT''').replace('$out/tmp','/tmp/g11_scratch')
t=t.replace('sha256sum "$out"/src/*', '''sed -i 's/Board only, excluding/GPU board only, excluding/' "$out/src/telemetry.py"
# Retain timed 512-query warmups as separate telemetry.
sed -i '/^        row = timed(s, n, run)$/a\\        if n == 512:\\n            s.warmups = getattr(s, "warmups", []) + [row]' "$out/src/dispatch.py"
sed -i '/^        board=/i\\        warmups=getattr(s, "warmups", []),' "$out/src/launch.py"
sha256sum "$out"/src/*''')
t=t.replace('  time env CUDA_VISIBLE_DEVICES=0 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True', '''  export CUDA_VISIBLE_DEVICES=0
  set +e
  time env HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2''')
t=t.replace('  sleep 1','''  rc=$?
  set -e
  sleep 2''').replace('  echo "$mib"', '''  util=$("$GPU_SMI" --id=0 --query-gpu=utilization.gpu --format=csv,noheader,nounits)
  echo "post $stage $mib MiB $util % rc=$rc"
  echo "$util" > "strike11-$stage.util"
  [[ $util == 0 ]]
  echo "$mib"''').replace('done\nCUDA','  (( rc == 0 )) || exit "$rc"\ndone\nCUDA')
p.write_text(t)
