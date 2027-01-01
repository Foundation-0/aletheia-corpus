#!/usr/bin/env bash
set -euo pipefail
case "${1:-}" in
  fashion|omni|camvid|nyu) task=$1 ;;
  *) echo 'Usage: bash four-cv-tasks/train.sh fashion|omni|camvid|nyu' >&2; exit 2 ;;
esac
: "${TASK_DATA:?Set TASK_DATA to the folder containing the original dataset archives from sources.json}"
TASK_DATA=$(cd "$TASK_DATA" && pwd)
export TASK_DATA
export CUDA_VISIBLE_DEVICES=${CUDA_VISIBLE_DEVICES:-0,1}
cd "$(dirname "$0")"
[[ ! -e $task ]] || { echo "Use a fresh directory. $task exists." >&2; exit 1; }
python -B learn.py "$task"
case $task in
  fashion)
    python -B encode.py fashion train test
    python -B unchanged.py fashion
    python -B class_controls.py fashion
    python -B train_net.py fashion ;;
  omni)
    python -B encode.py omni train test background
    python -B one_shot.py omni
    python -B train_net.py omni ;;
  camvid|nyu)
    python -B encode.py "$task" train test testFlip
    if [[ $task == camvid ]]; then python -B maps.py camvid; else python -B precise.py nyu; fi
    python -B dense_net.py "$task"
    python -B metrics.py "$task" ;;
esac
