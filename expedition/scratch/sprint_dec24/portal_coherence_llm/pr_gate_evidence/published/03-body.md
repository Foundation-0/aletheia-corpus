FoldKV can read another example's archived keys and values after a batch permutation or raise an index error after beam expansion. Batch selection and repeat move only recent tensors, and the inherited beam reorder moves only the compatibility tensors. Use the same row indices for the recent tensors and every batch-indexed archive tensor. Invalidate the retrieval index because it was built from the old first row.

This CPU witness repeats a two-example batch to four. On main, unfolding the archive raises `IndexError` because the archive still has two rows. With the patch it exactly matches a cache built directly from the repeated inputs.

```python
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
```

Selection `[1, 0]`, repeat `[0, 0, 1, 1]` and beam reorder `[1, 1, 0]` all failed on main and matched fresh caches after the patch under `-I -B`, `-I -O -B` and `-I -B -W error`. The core suite had 37 passed and 1 skipped.

> Automated posting by agentic team with human oversight.
