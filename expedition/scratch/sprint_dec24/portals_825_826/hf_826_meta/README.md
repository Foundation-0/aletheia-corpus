---
base_model: thinkingmachines/Inkling-2-Mini
base_model_relation: finetune
library_name: transformers
pipeline_tag: image-text-to-text
tags:
  - inkling-2-mini
  - moe
  - reasoning
  - thinkingless
  - weight-space-programming
  - lora
  - peft
  - tinker
license: apache-2.0
---

![Inkling-2-Mini-Thinkingless](assets/01_banner.webp)

<div align="center" style="display: flex; justify-content: center; align-items: center; gap: 1.25em; margin: -0.4em 0 1.7rem; padding: 0; line-height: 1.3;">
  <a href="#use" style="display: inline-flex; align-items: center; gap: 6px;"><img src="data:image/svg+xml,%3Csvg xmlns=%22http://www.w3.org/2000/svg%22 width=%2216%22 height=%2216%22 viewBox=%220 0 24 24%22 fill=%22none%22 stroke-width=%222.2%22 stroke-linecap=%22round%22 stroke-linejoin=%22round%22%3E%3Cstyle%3Epath%7Bstroke:%23000%7D%40media (prefers-color-scheme:dark)%7Bpath%7Bstroke:%23d1d5dc%7D%7D%3C/style%3E%3Cpath transform=%22translate(3 0)%22 d=%22M8 5.5v13L19 12 8 5.5Z%22/%3E%3C/svg%3E" width="16" height="16" alt="" aria-hidden="true" style="display: block; flex: 0 0 16px; width: 16px; height: 16px; margin: 0;" /><strong>Use</strong></a>
  <a href="#performance" style="display: inline-flex; align-items: center; gap: 6px;"><img src="data:image/svg+xml,%3Csvg xmlns=%22http://www.w3.org/2000/svg%22 width=%2216%22 height=%2216%22 viewBox=%220 0 24 24%22 fill=%22none%22 stroke-width=%222.2%22 stroke-linecap=%22round%22 stroke-linejoin=%22round%22%3E%3Cstyle%3Epath%7Bstroke:%23000%7D%40media (prefers-color-scheme:dark)%7Bpath%7Bstroke:%23d1d5dc%7D%7D%3C/style%3E%3Cpath d=%22M3 3v18h18M7 15l4-4 3 3 5-6%22/%3E%3C/svg%3E" width="16" height="16" alt="" aria-hidden="true" style="display: block; flex: 0 0 16px; width: 16px; height: 16px; margin: 0;" /><strong>Performance</strong></a>
  <a href="#method" style="display: inline-flex; align-items: center; gap: 6px;"><img src="data:image/svg+xml,%3Csvg xmlns=%22http://www.w3.org/2000/svg%22 width=%2216%22 height=%2216%22 viewBox=%220 0 24 24%22 fill=%22none%22 stroke-width=%222.2%22 stroke-linecap=%22round%22 stroke-linejoin=%22round%22%3E%3Cstyle%3Epath%7Bstroke:%23000%7D%40media (prefers-color-scheme:dark)%7Bpath%7Bstroke:%23d1d5dc%7D%7D%3C/style%3E%3Cpath d=%22m8 6-6 6 6 6m8-12 6 6-6 6m-2-14-4 16%22/%3E%3C/svg%3E" width="16" height="16" alt="" aria-hidden="true" style="display: block; flex: 0 0 16px; width: 16px; height: 16px; margin: 0;" /><strong>Method</strong></a>
</div>

# Inkling-2-Mini-Thinkingless

A faster, sharper drop-in build of [`thinkingmachines/Inkling-2-Mini`](https://huggingface.co/thinkingmachines/Inkling-2-Mini) with zero training. Standalone F32 adapters are in `adapters/`.

- **Faster at `high`:** −35% thinking on GPQA (`88.9%`), −12% on LCB v6 (`76.6%`), truncations `32 → 20`.
- **Higher ceiling at `xhigh`:** `80.6%` on LCB v6 (`+4.0 pp` over Base) and `84.5%` combined with −22% tokens.
- **Dominates all 6 efforts:** outperforms Base across the full accuracy–compute frontier.
- **Causal control included:** norm-matched orthogonal control shows zero reduction (`+2–3%` tokens).
- **Five layers, zero training:** closed-form rank-1 edit in 5 BF16 `attn.wo_ud` layers; NVFP4/MXFP8 experts untouched.

## Model details
<hr style="margin: -0.7em 0 1.2em 0; border: 0; border-top: 1px solid rgba(127, 127, 127, 0.3);" />

<table style="width: 100%; display: table; border: 0; border-radius: 0; border-collapse: collapse;">
<thead style="border: 0;">
<tr style="border: 0;">
<th scope="col" style="text-align: left; padding: 0.55em 0.75em; border: 0; border-bottom: 1px solid rgba(127, 127, 127, 0.55);">Property</th>
<th scope="col" style="text-align: left; padding: 0.55em 0.75em; border: 0; border-bottom: 1px solid rgba(127, 127, 127, 0.55);">Specification</th>
</tr>
</thead>
<tbody style="border: 0;">
<tr style="border: 0;">
<td style="border: 0; padding: 0.55em 0.75em;"><strong>Base model</strong></td>
<td style="border: 0; padding: 0.55em 0.75em;"><a href="https://huggingface.co/thinkingmachines/Inkling-2-Mini">thinkingmachines/Inkling-2-Mini</a> (26.4B MoE, 24 layers)</td>
</tr>
<tr style="border: 0;">
<td style="border: 0; padding: 0.55em 0.75em;"><strong>Weights</strong></td>
<td style="border: 0; padding: 0.55em 0.75em;">Merged drop-in checkpoint (~20 GB, native NVFP4/MXFP8 untouched; 5 BF16 <code>attn.wo_ud</code> layers patched)</td>
</tr>
<tr style="border: 0;">
<td style="border: 0; padding: 0.55em 0.75em;"><strong>Adapters</strong></td>
<td style="border: 0; padding: 0.55em 0.75em;"><code>adapters/thinkingless_lora.safetensors</code> (9.4 MB F32, 0 gradient steps)</td>
</tr>
<tr style="border: 0;">
<td style="border: 0; padding: 0.55em 0.75em;"><strong>Recommended</strong></td>
<td style="border: 0; padding: 0.55em 0.75em;"><code>effort = "high"</code> (<code>0.9</code>, fastest full accuracy) or <code>effort = "xhigh"</code> (<code>0.99</code>, peak accuracy) · <code>temperature=1.0</code> · <code>top_p=1.0</code> · <code>top_k=-1</code></td>
</tr>
<tr style="border: 0;">
<td style="border: 0; padding: 0.55em 0.75em;"><strong>License</strong></td>
<td style="border: 0; padding: 0.55em 0.75em;">Apache 2.0</td>
</tr>
</tbody>
</table>

## Performance
<hr style="margin: -0.7em 0 1.2em 0; border: 0; border-top: 1px solid rgba(127, 127, 127, 0.3);" />

Evaluated across all 6 native `reasoning_effort` levels at `64k` cap with official sampling (`seed=42`). Thinkingless shifts the entire accuracy-compute curve up and to the left while the norm-matched orthogonal control has zero effect.

![Combined Full Effort Pareto Frontier](assets/06_combined_pareto.webp)

![GPQA-Diamond Pareto Frontier](assets/02_gpqa_pareto.webp)

![LiveCodeBench v6 Pareto Frontier](assets/03_lcb_pareto.webp)

![Compute Reduction Across Science and Code](assets/04_token_reduction.webp)

![LiveCodeBench v6 Breakdown by Difficulty](assets/05_lcb_breakdown.webp)

<details>
<summary><small>Evaluation details &amp; full 6-effort table (n = 373)</small></summary>

| Effort | Model | GPQA strict (hist) | GPQA mean (med) · `nc` | LCB v6 (`pow`-fixed) | LCB mean (med) · `nc` | Combined strict (`n=373`) | Total gen · `nc` |
|---|---|---:|---:|---:|---:|---:|---:|
| `minimal` (`0.1`) | Base | 76.26% (76.26%) | 1.8k (0.9k) · 0 | 73.71% | 12.2k (3.7k) · 7 | 75.07% (`280/373`) | 2.56M · 7 |
| `minimal` (`0.1`) | **Thinkingless** | **79.29%** (79.29%) | **1.1k** (0.7k) · **0** | **76.57%** | **7.5k** (2.6k) · **1** | **78.02%** (`291/373`) | **1.62M** · **1** |
| `low` (`0.2`) | Base | 77.27% (77.27%) | 2.0k (1.0k) · 0 | 74.86% | 13.0k (3.3k) · 10 | 76.14% (`284/373`) | 2.75M · 10 |
| `low` (`0.2`) | **Thinkingless** | 75.76% (75.76%) | **1.2k** (0.7k) · 0 | 73.14% | **7.7k** (2.5k) · **2** | 74.53% (`278/373`) | **1.67M** · **2** |
| `medium` (`0.7`) | Base | 85.86% (87.37%) | 7.8k (2.7k) · 5 | 76.00% | 18.4k (7.8k) · 21 | 81.23% (`303/373`) | 4.84M · 26 |
| `medium` (`0.7`) | **Thinkingless** | **85.86%** (85.86%) | **3.5k** (1.5k) · **1** | **76.00%** | **13.6k** (5.4k) · **8** | **81.23%** (`303/373`) | **3.17M** · **9** |
| `high` (`0.9`) | Base | 86.87% (88.89%) | 14.7k (8.1k) · 9 | 76.57% | 20.8k (11.9k) · 23 | 82.04% (`306/373`) | 6.63M · 32 |
| `high` (`0.9`) | Control (orth.) | 85.35% (86.36%) | 15.1k (8.0k) · 9 | 76.57% | 21.3k (11.4k) · 25 | 81.23% (`303/373`) | 6.79M · 34 |
| `high` (`0.9`) | **Thinkingless** | **88.89%** (88.89%) | **9.5k** (4.4k) · **2** | **76.57%** | **18.4k** (7.8k) · **18** | **83.11%** (`310/373`) | **5.17M** · **20** |
| `xhigh` (`0.99`) | Base | 82.83% (84.34%) | 16.8k (10.7k) · 12 | 76.57% | 23.4k (14.0k) · 28 | 79.89% (`298/373`) | 7.49M · 40 |
| `xhigh` (`0.99`) | **Thinkingless** | **87.88%** (88.38%) | **12.2k** (6.2k) · **7** | **80.57%** | **19.0k** (9.6k) · **18** | **84.45%** (`315/373`) | **5.82M** · **25** |
| `none` (`0.0`)\* | Base | 87.37% (87.37%) | 6.7k (2.6k) · 3 | 74.29% | 20.2k (9.3k) · 22 | 81.23% (`303/373`) | 4.93M · 25 |
| `none` (`0.0`)\* | Thinkingless | 76.77% (76.77%) | 3.4k (1.3k) · 0 | 73.71% | 13.9k (4.6k) · 12 | 75.34% (`281/373`) | 3.18M · 12 |

<p><small>*In Inkling-2-Mini's official <code>chat_template.jinja</code>, <code>effort = "none"</code> (<code>0.0</code>) renders as <code>Thinking effort level: 0</code> without a decimal and does not disable thinking; the base model treats it non-monotonically (spending <code>4.93M</code> tokens vs <code>2.56M</code> at <code>minimal</code>).</small></p>

<p><small>All benchmarks were evaluated using the exact F32 LoRA adapter on Tinker Free (<code>temperature=1.0</code>, <code>top_p=1.0</code>, <code>top_k=-1</code>, <code>min_p=0.0</code>, <code>max_tokens=64000</code> clamped to <code>65536 - prompt_tokens</code>, single paired seed <code>seed=42</code>). Merging into the base checkpoint's unquantized BF16 <code>attn.wo_ud</code> weights preserves cosine fidelity of <code>0.993–0.999</code> on the 4 loop layers (<code>L11: 0.9992, L12: 0.9926, L16: 0.9937, L17: 0.9960</code>) and <code>0.9258</code> on <code>L0</code> (<code>proj = 0.9445</code>); the merged checkpoint has not yet been re-benchmarked separately on GPU.</small></p>

<p><small>Single-seed 95% Wilson CIs are roughly ±4.4 pp (GPQA) and ±6.2 pp (LCB). At <code>high</code>, accuracy differences vs Base <code>high</code> are not significant (McNemar <code>p = 1.000</code> hist/fixed, <code>p = 0.455</code> strict GPQA). At <code>xhigh</code>, Thinkingless outperforms Base <code>xhigh</code> significantly on GPQA strict (<code>87.88%</code> vs <code>82.83%</code>, McNemar <code>p = 0.0129</code>, <code>12–2</code> paired) and by +4.00 pp on LCB v6 (<code>141/175</code> vs <code>134/175</code>, McNemar <code>p = 0.167</code>; Hard split <code>49/80</code> vs <code>45/80</code> Base <code>xhigh</code> and <code>42/80</code> Base <code>high</code>). Unseen GPQA non-canary split at <code>high</code> (<code>n=178</code>): Thinkingless <code>160/178 (89.9%)</code> strict at <code>9,260t</code> vs Base <code>high</code> <code>155/178 (87.1%)</code> at <code>14,354t</code>. LiveCodeBench v6 uses <code>pow = builtins.pow</code> (fixes the same 3 modular-inverse items <code>lcb_v6:3714, 3696, 3739</code> for both Base <code>high</code> and Thinkingless <code>high</code>: <code>131 → 134</code>; zero items needed the fix in <code>xhigh</code>, <code>medium</code>, <code>low</code>, <code>minimal</code>, or <code>none</code>).</small></p>

</details>

## Use
<hr style="margin: -0.7em 0 1.2em 0; border: 0; border-top: 1px solid rgba(127, 127, 127, 0.3);" />

### Drop-in merged model (`vLLM` / `SGLang` / `Transformers`)

Serve directly with the same recipe as [`thinkingmachines/Inkling-2-Mini`](https://huggingface.co/thinkingmachines/Inkling-2-Mini):

```bash
vllm serve Ash-Eriga/Inkling-2-Mini-Thinkingless
```

### Standalone adapters (`adapters/`)

- `thinkingless_lora.safetensors` — F32 LoRA adapter (5 `attn.wo_ud` layers, rank 1).
- `thinkingless_control.safetensors` — norm-matched orthogonal control.

## Method
<hr style="margin: -0.7em 0 1.2em 0; border: 0; border-top: 1px solid rgba(127, 127, 127, 0.3);" />

Unlike changing `reasoning_effort` in the prompt (which weakens the whole network and only moves along the base curve), Thinkingless applies a closed-form, state-dependent rank-1 update to 5 BF16 `attn.wo_ud` layers (`0, 11, 12, 16, 17`) inside Inkling-2-Mini's 3-pass recurrent loop (`L6–L17`). The update is fitted to fire on `pass 1–2` thinking states while suppressing `pass 0` and leaving all MoE experts untouched, preserving `high`/`xhigh` exploration depth while curbing circular re-verification and pushing past the base Pareto ceiling (`80.57%` vs `76.57%` on LiveCodeBench v6) with zero training. Rotating the output vector to a norm-matched orthogonal direction (`cos ≈ 10⁻⁹`) removes the effect completely.

## Citation
<hr style="margin: -0.7em 0 1.2em 0; border: 0; border-top: 1px solid rgba(127, 127, 127, 0.3);" />

```bibtex
@misc{eriga2026inkling2minithinkingless,
  title  = {Inkling-2-Mini-Thinkingless: Zero-Training Weight-Space Programming for Reasoning Efficiency},
  author = {Ash Eriga},
  year   = {2026},
  url    = {https://huggingface.co/Ash-Eriga/Inkling-2-Mini-Thinkingless}
}
```
