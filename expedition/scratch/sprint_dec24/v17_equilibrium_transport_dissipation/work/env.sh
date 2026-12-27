export PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4 NUMEXPR_NUM_THREADS=4
W=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v17_equilibrium_transport_dissipation
L=$W/deliverable/lean
cd $L
b() { timeout 100 lake build "$@" < /dev/null 2>&1 | grep -vE '^(✔|ℹ)' ; }
