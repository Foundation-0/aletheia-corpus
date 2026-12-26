MonoidFold picks archived rows for the whole chunk using its last query. Earlier queries can then see a row chosen using a future token, because the causal mask only covers new keys and values. Use the first query and its position to select the shared rows. This keeps automatic retrieval active during prefill and decode.

On CPU, changing only the final query from `[1, 0]` to `[0, 1]` moves the first output by up to `10.1824045` on main. With the patch both runs give the same first output and each unfolds one archived row.

```python
import torch
from coherence_llm.memory import MonoidFoldConfig, MonoidFoldLayer

def run(queries):
    cfg = MonoidFoldConfig(exact_window=2, sink_tokens=0,
                           auto_unfold_k=1, unfold_span=0)
    layer = MonoidFoldLayer(layer_idx=0, head_dim=2, config=cfg)
    k = torch.tensor([[[[1., 0.], [0., 2.], [-2., 0.], [0., -1.],
                        [0., 0.], [0., 0.]]]])
    v = torch.tensor([[[[10., 0.], [0., 20.], [0., 3.], [1., 5.],
                        [0., 0.], [0., 0.]]]])
    layer.append_tokens(k, v, positions=torch.arange(6).float())
    q = torch.tensor([[queries]])
    new = torch.zeros_like(q)
    out = layer.attend_chunk(q, q, new, new,
                             torch.arange(6, 6 + len(queries)).float(),
                             scaling=1.0)
    return out[0, 0, 0], layer.n_unfolded

a, na = run([[1., 1.], [1., 0.]])
b, nb = run([[1., 1.], [0., 1.]])
prefix, np = run([[1., 1.]])
torch.testing.assert_close(a, b, atol=0, rtol=0)
torch.testing.assert_close(a, prefix, atol=1e-6, rtol=1e-6)
if (na, nb, np) != (1, 1, 1):
    raise AssertionError("expected one archived row per call")
```

The prefix and retrieval checks passed with the patch under `-I -B`, `-I -O -B` and `-I -B -W error`. The CPU test suite had 51 passed and 1 skipped on main and with the patch.

> Automated posting by agentic team with human oversight.

