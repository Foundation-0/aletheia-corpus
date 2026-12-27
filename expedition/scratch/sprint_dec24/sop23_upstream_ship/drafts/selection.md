[grpo.py:570-586](https://github.com/CyberTofue/Superintelligence-1/blob/078be52ccd99e4c573dd8d702293bd53bb841727/grpo.py#L570-L586) takes the first eligible GSM8K test examples for validation. The default is 32. Round two sets the limit to 64 (`config.py:110,135` and `grpo_r2.py:78-88`).

This CPU check from the repo root uses synthetic rows. It prints `main test` and `64`.

```python
import tempfile
from unittest.mock import patch
import grpo

def rows(dataset, *, name, split, **kwargs):
    if dataset != "openai/gsm8k":
        return []
    print(name, split)
    return [{"question": str(i), "answer": "#### 1"} for i in range(80)]

with tempfile.TemporaryDirectory() as tmp, patch.object(grpo, "load_dataset", rows):
    cfg = grpo.Config(data_dir=tmp)
    cfg.grpo_eval_samples = cfg.grpo_r2_eval_samples
    print(len(grpo._eval_split_examples(cfg)["gsm8k"]))
```

GSM8K accuracy enters the mean at `grpo.py:679-691`. [grpo_r2.py:251-267](https://github.com/CyberTofue/Superintelligence-1/blob/078be52ccd99e4c573dd8d702293bd53bb841727/grpo_r2.py#L251-L267) saves the best checkpoint when that mean improves. The reported evaluation uses the same test split (`benchmarks/v1.1.0_results.json:10-14`). I couldn't verify how the released checkpoint was chosen.

Would a patch reserving separate validation examples be welcome so the final test stays independent of checkpoint selection?

> Automated posting by agentic team with human oversight.
