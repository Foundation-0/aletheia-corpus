export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1
export GOMP_CPU_AFFINITY='0-3 5-6' OMP_PROC_BIND=true
export MALLOC_MMAP_THRESHOLD_=536870912 MALLOC_TRIM_THRESHOLD_=1073741824
guard="$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py"
py="$HOME/.venvs/aletheia-gpu/bin/python3"
guarded_probe(){
 python3 -I -B "$guard" --exec --min-mem-gib 12 -- "$py" "$@"
}
