# Settings of the Qwen3-0.6B TanPC run (Appendix E, Table 2). Sourced by run.sh.
# Batch of 192 sequences of 512 tokens; cosine learning-rate schedule over 2.5B tokens, stopped at 1.0B tokens.
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PY=${PY:-python}
DATA=${DATA:-$HERE/../data/fineweb_edu_qwen3_2p6B}
[ -z "$NGPU" ] && [ -f "$HERE/NGPU" ] && NGPU=$(tr -d ' \n\r' < "$HERE/NGPU")   # file NGPU, read at every launch
NGPU=${NGPU:-8}
TAG=${TAG:-qwen06b}
SEED=${SEED:-42}                                      # each run has its own seed; the validation set is the same
source "$HERE/../batch.sh"
SAVE_EVERY=${SAVE_EVERY:-100}
MILESTONES=${MILESTONES:-"500000000,1000000000"}

RECIPE="--preset perfect_cached_p --equil_iters 6 --equil_rho 0.60 --max_ladder 62.0 --local_cap 1 --ladder edge_floor \
 --beta 0.05 --lmin 0.38 --lmax_mult 0.88 --ticks 500 --min_ticks 68 --stop_tol 1e-2 --stop_every 4 --gate_tol 1.0 \
 --lr 6e-4 --muon_lr 0.02 --wd 0.1 --clip 1.0 --spec_cap 8.0 --warmup 100"
