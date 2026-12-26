import torch
from transformers import DynamicCache, Olmo2Config, Olmo2ForCausalLM
from coherence_llm import attach_fold_memory, attach_monoid_fold

torch.manual_seed(19)
cfg = Olmo2Config(vocab_size=32, hidden_size=32, intermediate_size=64,
                  num_hidden_layers=2, num_attention_heads=4,
                  num_key_value_heads=2, pad_token_id=0, eos_token_id=2)
cfg._attn_implementation = "eager"
model = Olmo2ForCausalLM(cfg).eval()
chunks = (torch.tensor([[1, 7, 4, 15, 17], [7, 11, 19, 3, 6]]),
          torch.tensor([[13], [8]]))
checks = ((attach_fold_memory, dict(window_size=32, cold_bits=None)),
          (attach_monoid_fold, dict(exact_window=32)))
with torch.inference_mode():
    cache = DynamicCache(config=cfg)
    ref = [model(x, cache=cache, use_cache=True).logits for x in chunks]
    for attach, opts in checks:
        with attach(model, **opts) as cache:
            for x, want in zip(chunks, ref):
                got = model(x, cache=cache, use_cache=True).logits
                torch.testing.assert_close(got, want, atol=0, rtol=0)
