"""Replay the packed-mask regression and ideal-mixing identities with synthetic CPU inputs."""

import json
import os
from fractions import Fraction as Q
from pathlib import Path
import sys

if os.environ.get("CUDA_VISIBLE_DEVICES") != "" or os.environ.get("WEIGHTS") != "0":
    raise SystemExit("Set CUDA_VISIBLE_DEVICES='' and WEIGHTS=0 before replay")

import torch

source = Path(__file__).resolve().parent / "sources" / "Superintelligence-4" / "main"
sys.path.insert(0, str(source))
from config import Config
from model import Model, _sinkhorn_knopp


def require(condition, message):
    if not condition:
        raise SystemExit(message)


torch.set_num_threads(1)
torch.set_default_device("cpu")
torch.random.default_generator.manual_seed(829)
config = Config(
    vocab_size=16,
    d_model=8,
    n_layers=2,
    n_heads=2,
    n_kv_heads=1,
    d_ff=16,
    max_seq_len=8,
    sliding_window=4,
    global_attention_every=2,
    use_mtp=False,
    grad_checkpointing=False,
)
model = Model(config).eval()
tokens = torch.tensor([[2, 1, 4, 0], [3, 1, 4, 0]])
padding_mask = torch.tensor([[True, True, True, False]] * 2)
all_valid = torch.ones_like(padding_mask)
captured = []


def record_mask(_module, _args, kwargs):
    captured.append(kwargs["attn_mask"].clone())


hooks = [block.register_forward_pre_hook(record_mask, with_kwargs=True) for block in model.layers]
with torch.inference_mode():
    padded_logits = model(tokens, eos_token_id=1, key_padding_mask=padding_mask)
    separate_logits = model(tokens, eos_token_id=1, key_padding_mask=all_valid)
for hook in hooks:
    hook.remove()

padded_allows = [bool(mask[0, 0, 2, 0]) for mask in captured[:2]]
separate_allows = [bool(mask[0, 0, 2, 0]) for mask in captured[2:]]
padded_difference = float((padded_logits[0, 2] - padded_logits[1, 2]).abs().max())
separate_difference = float((separate_logits[0, 2] - separate_logits[1, 2]).abs().max())
require(padded_allows == [True, True], "Unexpected padded mask")
require(separate_allows == [False, False], "Unexpected same-document mask")
require(padded_difference > 1e-5 and separate_difference == 0, "Unexpected logit deltas")

logits = torch.tensor([[0, -1000, -1000, -1000]] * 4, dtype=torch.float32)
mix = _sinkhorn_knopp(logits)
row_defect = float((mix.sum(dim=-1) - 1).abs().max())
column_defect = float((mix.sum(dim=-2) - 1).abs().max())
require(row_defect == 0.75 and column_defect == 1, "Unexpected normalization defects")

matrix = ((Q(3, 4), Q(1, 4)), (Q(1, 4), Q(3, 4)))
vector = (Q(0), Q(1))
epsilon = Q(1, 10**8)
uniform_norm_entry = Q(1, 4) / (1 + epsilon)
uniform_column_sum = 4 * uniform_norm_entry


def transport(x):
    return tuple(sum(a * b for a, b in zip(row, x)) for row in matrix)


def quantize(x):
    return tuple(Q(v // Q(1, 2), 2) for v in x)


mixed = transport(vector)
require(sum(mixed) == sum(vector), "Exact transport must preserve the sum")
require(quantize(mixed) != transport(quantize(vector)), "Expected quantization commutator")

print(json.dumps({
    "device": str(tokens.device),
    "torch_version": torch.__version__,
    "packed_and_padded": {
        "input_ids": tokens.tolist(),
        "eos_token_id": 1,
        "key_padding_mask": padding_mask.tolist(),
        "query_index": 2,
        "key_index": 0,
        "layers": ["local", "global"],
        "mask_allows_prior_document_key": padded_allows,
        "all_valid_control_allows_prior_document_key": separate_allows,
        "max_abs_logit_delta": padded_difference,
        "all_valid_control_max_abs_logit_delta": separate_difference,
    },
    "sinkhorn_float32": {
        "logits": logits.tolist(),
        "iterations": 20,
        "matrix": mix.tolist(),
        "max_abs_row_sum_defect": row_defect,
        "max_abs_column_sum_defect": column_defect,
        "uniform_nonzero_column_sum_in_exact_epsilon_arithmetic": str(uniform_column_sum),
    },
    "ideal_rational_transport": {
        "matrix": [[str(v) for v in row] for row in matrix],
        "x": [str(v) for v in vector],
        "Mx": [str(v) for v in mixed],
        "Q_Mx": [str(v) for v in quantize(mixed)],
        "M_Qx": [str(v) for v in transport(quantize(vector))],
    },
}, indent=2, sort_keys=True))
