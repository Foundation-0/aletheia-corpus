import torch
from coherence_llm.memory import MonoidFoldConfig, MonoidFoldLayer

def first_output(suffix):
    cfg = MonoidFoldConfig(exact_window=2, sink_tokens=0,
                           auto_unfold_k=1, unfold_span=0)
    layer = MonoidFoldLayer(layer_idx=0, head_dim=2, config=cfg)
    k = torch.tensor([[[[1., 0.], [0., 2.], [-2., 0.], [0., -1.],
                        [0., 0.], [0., 0.]]]])
    v = torch.tensor([[[[10., 0.], [0., 20.], [0., 3.], [1., 5.],
                        [0., 0.], [0., 0.]]]])
    layer.append_tokens(k, v, positions=torch.arange(6).float())
    q = torch.tensor([[[[1., 1.], suffix]]])
    new = torch.zeros(1, 1, 2, 2)
    return layer.attend_chunk(q, q, new, new, torch.tensor([6., 7.]),
                              scaling=1.0)[0, 0, 0]

torch.testing.assert_close(first_output([1., 0.]), first_output([0., 1.]),
                           atol=0, rtol=0)
