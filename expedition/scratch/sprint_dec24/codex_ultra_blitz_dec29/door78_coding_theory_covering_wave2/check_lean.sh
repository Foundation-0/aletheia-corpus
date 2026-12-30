#!/bin/bash
set -eu
source limits.sh
python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --status > receipts/guard.txt
cat receipts/guard.txt
lean --version
python3 -I -B - <<'PY'
import subprocess,resource,sys
cmd=['lean','-j1','-M','1500','-DwarningAsError=true','CodingTheoryCert.lean']
print(' '.join(cmd),flush=True)
rc=subprocess.call(cmd)
print('peak_RSS_KiB',resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
print('RC='+str(rc))
sys.exit(rc)
PY
