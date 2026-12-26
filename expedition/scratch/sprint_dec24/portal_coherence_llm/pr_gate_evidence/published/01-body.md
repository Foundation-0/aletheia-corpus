Both attention hooks pass token-major Q and K to a helper that expects the head axis first. For full-width RMSNorm, that makes the helper treat the token count as the head count. Apply the helper after the transpose and before rotary embedding.

Run this on CPU with Transformers 5.24.0. Both hooks fail on the five-token prefill with a 32-versus-8 size mismatch on main. With the fix, both the prefill and the cached decode have zero maximum logit error against stock OLMo-2.

```python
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
```

The stock-logit check failed on main and passed with the patch under `-I -B`, `-I -O -B` and `-I -B -W error`. The core suite had 37 passed and 1 skipped.

> Automated posting by agentic team with human oversight.
