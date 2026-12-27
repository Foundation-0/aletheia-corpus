set -eu
export PATH=$HOME/.venvs/aletheia-gpu/bin:/opt/cuda/bin:$PATH OMP_NUM_THREADS=1 TRITON_CACHE_DIR=$W/.triton-cache
python3 -I -B extra56.py --phase compile > extra56comp.log && tail -3 extra56comp.log
