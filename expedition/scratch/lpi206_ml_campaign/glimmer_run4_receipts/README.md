---
base_model: meta-models/Muse-Glimmer-1.5-30B
base_model_relation: quantized
license: apache-2.0
library_name: custom
pipeline_tag: image-text-to-text
---
# SiliGlimmer 1.5 private evaluation checkpoint

This checkpoint stores mixed four-bit and five-bit weights with BF16 exceptions.
The supplied Python loader expands them to BF16 for inference. Allow at least
60 GB for the parameters alone. See receipt.json for both OCR checks, energy
measurements and parameter digests. See layer_stats.json for all 52 layers
and cathedral_manifest.json for the shard inventory.

Download the entire repository with `hf download ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral-staging --local-dir muse`.
Check the download with `sha256sum -c SHA256SUMS`. Review the Python files, then run from that directory with PyTorch 2.12.1,
torchvision 0.27.1, Transformers 5.24.0, Pillow 13.0.0, Jinja2 3.1.6,
Accelerate 1.11.0 and safetensors 0.8.0.

```python
from load_cathedral import load
model, processor = load(".")
prompt = [dict(role="user", content=[dict(type="text", text="What is a prism?")])]
batch = processor.apply_chat_template(prompt, add_generation_prompt=True,
    tokenize=True, return_dict=True, return_tensors="pt").to("cuda")
out = model.generate(**batch, do_sample=False, max_new_tokens=256)
print(processor.tokenizer.decode(out[0, batch.input_ids.size(1):]))
```

### Energy Efficiency & Power Profile

Pending controlled rerun. The receipt normalises the entire measured pipeline
by the held-out token count. It does not measure steady-state decoding.
Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
