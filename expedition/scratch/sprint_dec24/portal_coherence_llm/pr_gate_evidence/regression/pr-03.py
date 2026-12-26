import torch
from coherence_llm.memory import FoldKVCache, FoldKVConfig

cfg = FoldKVConfig(block_size=2, sink_tokens=1, window_size=3, cold_bits=3,
                   kivi_group_size=2, index_mode="ivf", ivf_clusters=1,
                   rebase_positions=True, radar_mode="content_ir_box")
k = torch.arange(80, dtype=torch.float32).reshape(2, 1, 10, 4)
v = k.flip(-1) * 0.25 - 4

def make_cache(k, v):
    cache = FoldKVCache(num_layers=1, head_dim=4, config=cfg,
                        inv_freq=torch.tensor([1., 0.01]))
    cache.update(k, v, 0)
    return cache

cache = make_cache(k, v)
cache.batch_repeat_interleave(2)
rows = torch.tensor([0, 0, 1, 1])
idx = torch.zeros(4, 1, 1, 1, dtype=torch.long)
opts = dict(device=torch.device("cpu"), dtype=torch.float32, content_frame=True)
got = cache.get_layer(0).unfold_blocks(idx, **opts)
want = make_cache(k[rows], v[rows]).get_layer(0).unfold_blocks(idx, **opts)
torch.testing.assert_close(got, want, atol=0, rtol=0)
