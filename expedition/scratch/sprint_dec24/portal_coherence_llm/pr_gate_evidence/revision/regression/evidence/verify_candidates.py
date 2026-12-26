"""CPU regression checks for the three proposed changes, using an unmodified or patched checkout."""

import argparse
from pathlib import Path
import sys

parser = argparse.ArgumentParser()
parser.add_argument("source", type=Path)
parser.add_argument("candidate", choices=("qk", "causality", "batch"))
args = parser.parse_args()
sys.path.insert(0, str(args.source.resolve()))

import torch

from coherence_llm import attach_fold_memory, attach_monoid_fold
from coherence_llm.memory import FoldKVCache, FoldKVConfig, MonoidFoldConfig, MonoidFoldLayer

torch.set_num_threads(1)
torch.manual_seed(19)


def require(condition, message):
    if not condition:
        raise AssertionError(message)


@torch.inference_mode()
def test_qk():
    from transformers import DynamicCache, Olmo2Config, Olmo2ForCausalLM
    from transformers import __version__ as transformers_version

    print(f"torch={torch.__version__} transformers={transformers_version}")
    config = Olmo2Config(
        vocab_size=32, hidden_size=32, intermediate_size=64, num_hidden_layers=2,
        num_attention_heads=4, num_key_value_heads=2, pad_token_id=0, eos_token_id=2,
    )
    config._attn_implementation = "eager"
    model = Olmo2ForCausalLM(config).eval().cpu()
    prompt = torch.tensor([[1, 7, 4, 15, 17], [7, 11, 19, 3, 6]])
    decode = torch.tensor([[13], [8]])
    reference_cache = DynamicCache(config=config)
    reference = [
        model(ids, cache=reference_cache, use_cache=True).logits
        for ids in (prompt, decode)
    ]
    failures = []
    for attach, options in (
        (attach_fold_memory, {"window_size": 32, "cold_bits": None}),
        (attach_monoid_fold, {"exact_window": 32}),
    ):
        try:
            with attach(model, **options) as cache:
                for ids, expected in zip((prompt, decode), reference):
                    got = model(ids, cache=cache, use_cache=True).logits
                    error = (got - expected).abs().max().item()
                    print(f"{attach.__name__} L={ids.shape[1]} max_abs={error:.9g}")
                    torch.testing.assert_close(got, expected, atol=1e-6, rtol=1e-6)
        except RuntimeError as exc:
            print(f"{attach.__name__} L={ids.shape[1]} RuntimeError: {exc}")
            failures.append(attach.__name__)
    require(not failures, f"public attach parity failed: {failures}")


def monoid_layer():
    layer = MonoidFoldLayer(layer_idx=0, head_dim=2, config=MonoidFoldConfig(
        exact_window=2, sink_tokens=0, auto_unfold_k=1, unfold_span=0,
    ))
    k = torch.tensor([[[[1., 0.], [0., 2.], [-2., 0.], [0., -1.], [0., 0.], [0., 0.]]]])
    v = torch.tensor([[[[10., 0.], [0., 20.], [0., 3.], [1., 5.], [0., 0.], [0., 0.]]]])
    layer.append_tokens(k, v, positions=torch.arange(6).float())
    require(layer.n_retained == 4, "four folded rows needed")
    return layer


@torch.inference_mode()
def test_causality():
    zero_rows = torch.zeros(1, 1, 2, 2)
    outputs = []
    unfolded_counts = []
    for suffix in ([1., 0.], [0., 1.]):
        layer = monoid_layer()
        query = torch.tensor([[[[1., 1.], suffix]]])
        result = layer.attend_chunk(query, query, zero_rows, zero_rows, torch.tensor([6., 7.]), scaling=1.0)
        outputs.append(result[0, 0, 0])
        unfolded_counts.append(layer.n_unfolded)
        print(f"suffix={suffix} first_output={outputs[-1].tolist()} unfolded={layer.n_unfolded}")
    delta = (outputs[0] - outputs[1]).abs().max().item()
    print(f"prefix max_abs_delta={delta:.9g}")
    layer = monoid_layer()
    query = torch.tensor([[[[1., 0.]]]])
    layer.attend_chunk(query, query, zero_rows[:, :, :1], zero_rows[:, :, :1], torch.tensor([6.]), scaling=1.0)
    print(f"single_query_unfolded={layer.n_unfolded}")
    require(layer.n_unfolded == 1, "single-query retrieval regressed")
    require(delta == 0.0, "changing the future query changed the prefix")

    require(unfolded_counts == [1, 1], "multi-query automatic retrieval regressed")
    layer = monoid_layer()
    q_prefix = torch.tensor([[[[1., 1.]]]])
    prefix_only = layer.attend_chunk(q_prefix, q_prefix, zero_rows[:, :, :1], zero_rows[:, :, :1],
                                     torch.tensor([6.]), scaling=1.0)
    for output in outputs:
        torch.testing.assert_close(output, prefix_only[0, 0, 0], atol=1e-6, rtol=1e-6)
    print("multi-query retrieval and prefix extension match")


@torch.inference_mode()
def test_batch():
    config = FoldKVConfig(
        block_size=2, sink_tokens=1, window_size=3, cold_bits=3,
        kivi_group_size=2, index_mode="ivf", ivf_clusters=1, rebase_positions=True,
        radar_mode="content_ir_box",
    )
    inv_freq = torch.tensor([1., 0.01])
    keys = torch.arange(2 * 1 * 10 * 4, dtype=torch.float32).reshape(2, 1, 10, 4)
    values = keys.flip(-1) * 0.25 - 4

    def make_cache(k, v):
        cache = FoldKVCache(num_layers=1, head_dim=4, config=config, inv_freq=inv_freq)
        cache.update(k, v, 0)
        return cache

    failures = []
    for operation, indices in (
        ("batch_select_indices", torch.tensor([1, 0])),
        ("batch_repeat_interleave", torch.tensor([0, 0, 1, 1])),
        ("reorder_cache", torch.tensor([1, 1, 0])),
    ):
        cache = make_cache(keys, values)
        layer = cache.get_layer(0)
        before_ivf = layer._ensure_ivf(torch.device("cpu"))
        require(before_ivf is not None, "IVF must be populated")
        fresh = make_cache(keys[indices], values[indices]).get_layer(0)
        getattr(cache, operation)(2 if operation == "batch_repeat_interleave" else indices)
        idx = torch.zeros(len(indices), 1, 1, 1, dtype=torch.long)
        print(f"{operation} expected_batch={len(indices)} hot={layer.k_window.shape[0]} "
              f"cold={layer.cold_blocks[0].k_codes.shape[0]} radar={layer.radar_centroids_pre[0].shape[0]}")
        try:
            for content_frame in (False, True):
                got = layer.unfold_blocks(idx, device=torch.device("cpu"),
                                          dtype=torch.float32, content_frame=content_frame)
                expected = fresh.unfold_blocks(idx, device=torch.device("cpu"),
                                               dtype=torch.float32, content_frame=content_frame)
                for actual, want in zip(got, expected):
                    torch.testing.assert_close(actual, want, atol=0, rtol=0)
            for attr in ("k_sink", "k_window", "keys", "values"):
                torch.testing.assert_close(getattr(layer, attr), getattr(fresh, attr), atol=0, rtol=0)
            for attr in ("radar_centroids_pre", "radar_centroids_lab", "radar_box_min", "radar_box_max"):
                for actual, want in zip(getattr(layer, attr), getattr(fresh, attr), strict=True):
                    torch.testing.assert_close(actual, want, atol=0, rtol=0)
            require(layer._ivf_index is None, "batch-0 IVF index was not invalidated")
            next_k, next_v = keys[indices, :, :1, :], values[indices, :, :1, :]
            layer.update(next_k, next_v)
            fresh.update(next_k, next_v)
            torch.testing.assert_close(layer.k_window, fresh.k_window, atol=0, rtol=0)
            print(f"{operation}: exact")
        except (AssertionError, IndexError, RuntimeError) as exc:
            print(f"{operation}: {type(exc).__name__}: {str(exc).splitlines()[0]}")
            failures.append(operation)
    require(not failures, f"inconsistent batch transforms: {failures}")


{"qk": test_qk, "causality": test_causality, "batch": test_batch}[args.candidate]()
print("PASS")
