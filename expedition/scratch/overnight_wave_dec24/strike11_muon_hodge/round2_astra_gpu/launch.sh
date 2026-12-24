set -eo pipefail
export HOST_RESOURCE_GUARD="$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py"
export GPU_PYTHON="$HOME/.venvs/aletheia-gpu/bin/python3"
bash package/run_guarded.sh "$1" 2>&1 | tee "$1.log"
