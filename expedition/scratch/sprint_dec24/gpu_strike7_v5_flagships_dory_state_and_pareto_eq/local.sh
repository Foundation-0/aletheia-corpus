#!/bin/bash
export HF_HUB_CACHE="$HOME/.cache/huggingface/hub"
export GPU_SMI="$(command -v nvidia-smi)"
export NVML_MODULE="$HOME/.cache/uv/archive-v0/X8UZq4GYaYf9MKdl/pynvml.py"
export PYTHON="$HOME/.venvs/aletheia-gpu/bin/python3"
export RESOURCE_GUARD_SCRIPT="$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py"
export HYBRID_ROOT="$HOME/hf-releases/dory-2.0-4b-spheremap-v4-lut4"
export HYBRID_RUNTIME=dory_lut4_v4 DENSE_RUNTIME=nemotron_lut4 DENSE_ROOT="$HOME/hf-releases/nemotron-3.5-decision-8b-spheremap-v3-lut4" TRITON_DEFAULT_FP_FUSION=1
export BLOCK_CACHE="$PWD/temporary"
if [[ "$1-$2" == decode-hybrid && ! -f deliverable/results/pipeline-branch.mib ]]; then
    ./retry.sh pipeline branch > pipeline.log 2>&1 || exit 1
    ./retry.sh cross hybrid > cross.log 2>&1 || exit 1
fi
if [[ "$1-$2" == decode-dense && ! -f deliverable/results/compact-batch.mib ]]; then
    ./retry.sh compact batch > compact.log 2>&1 || exit 1
fi
exec ./deliverable/stage.sh "$@"
