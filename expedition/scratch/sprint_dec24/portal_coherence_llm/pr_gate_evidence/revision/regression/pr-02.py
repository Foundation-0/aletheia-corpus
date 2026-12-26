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
