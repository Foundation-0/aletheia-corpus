# Settings of the Qwen3-0.6B backpropagation twin (Appendix E, Table 2). Sourced by run.sh.
# Batch of 192 sequences of 512 tokens; cosine learning-rate schedule over 2.5B tokens, stopped at 1.0B tokens.
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PY=${PY:-python}
DATA=${DATA:-$HERE/../data/fineweb_edu_qwen3_2p6B}
[ -z "$NGPU" ] && [ -f "$HERE/NGPU" ] && NGPU=$(tr -d ' \n\r' < "$HERE/NGPU")   # file NGPU, read at every launch
NGPU=${NGPU:-3}
TAG=${TAG:-qwen06b}
SEED=${SEED:-123}                                     # each run has its own seed; the validation set is the same
source "$HERE/../batch.sh"

RECIPE="--lr 6e-4 --muon_lr 0.02 --wd 0.1 --clip 1.0 --spec_cap 8.0 --warmup 100"
