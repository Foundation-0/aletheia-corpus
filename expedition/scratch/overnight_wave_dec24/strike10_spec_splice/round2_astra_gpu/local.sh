export HOST_RESOURCE_GUARD=$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py
export GPU_PYTHON=$HOME/.venvs/aletheia-gpu/bin/python3
bash pack/run_guarded.sh "$@"
