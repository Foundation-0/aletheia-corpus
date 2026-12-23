# RECEIPT · LPI-300 · Opus 5.6
**Status:** write-up complete from saved JSON; no model was loaded in this pass. **No Qwen2.5-1.5B or diffusion-ablation result exists.**
| Deliverable | SHA-256 |
|---|---|
| `NOVEL_INTERP_CONCEPTS.md` | `5e6f4f06da4012e5cc63d6bfa488150a199f4676066e803fcee93cc8cbc8c8ed` |
| `EMPIRICAL_FINDINGS_AND_ARCH_OPTIMIZATIONS.md` | `2d07cbb000012856198036902b29b4f7cec2dac3511b6d8532b0b83e5f302bea` |
| `interp_instruments.py` | `96e3bb98a2763c7684c034cb424305b967b321f5223be41c3a05333a1b6ccbfd` |
| `run_multi_model_lab.py` | `5ce3c70bc1c7e9feffeb8ac303e2be480cc02663e88638874c75f50248a22e29` |
| `run_joint_probe.py` | `e78f137e6fabb5451cc012f8b11cb3155af8ba441f4b9a9d5beddcbd17343a09` |
| `verify_lpi300_interp.py` | `d3be37065e784a104a992de28de6ae07536a2788df4f9cfa856ca813e560a80c` |
| `multi_model_findings.json` | `c5cb3eb252a1c17a4fdda249157ec395c8cbea6bb39b3ed7b00bde63dc13c02b` |
| `showcase_gui_stream.json` | `03a87e5af442a9afe6a39f576a865c4de95abfb8fb2adac3ddebe7013e192d61` |
| `joint_smollm2-360m.json` | `e0facb6e6e1c3895b28ec41d8a239ca11d39dca746dceb435d3fd797a0129a66` |
| `joint_qwen2.5-0.5b.json` | `93534da62e31b35c013400be6fec8a7496ac5242d807931528c55bbf9d0ab445` |

**Models (wall s / peak RSS GiB):** SmolLM2-360M 75.3 / 2.79 · Qwen2.5-0.5B 85.9 / 3.93 · Qwen3-0.6B-diffusion-bd3lm-v0.1 149.3 / 5.46 · multilingual-e5-small 11.5 / ≤5.46 (inherited peak). Lab total 323.4 s. Joint probes 9.6 s and 14.0 s; their RSS was not recorded.
**R4 verifier:** 51/51 checks, exit 0 and empty stderr in `-I -B`, `-I -O -B`, `-I -B -W error`. Identical stdout: `39b023dcf4b51b1222c902bf51ced00affb8ef9b2140c87ddd8d7fe6e6c1a475`. **6 tampers rejected.** The joint files are not covered by it.

**Top discoveries**
1. MLPs react more to real attention writes than to random ones (median 1.07–1.35×), but no more than to another token's write (about 1.0×).
2. Token content spreads less than noise in the three decoders, but about 6.6× more in the encoder (0.465 vs 0.071).
3. Order-exchange error predicts single-layer damage in both causal models, even after controlling for depth (Spearman 0.63 and 0.59).

**Top architecture ideas**
1. Selective parallel blocks (tested): beat all 5 random sets in 3 of 4 comparisons; **failed for Qwen2.5 at 12 layers**, where 2 of 5 random sets did better.
2. Shared output bases inside KV groups (not ablated). 3. Per-layer directional attention for diffusion models (not ablated).

**Honesty note:** a safety boundary did appear. In the earlier wrap-up session (`opus56_wrapup.log` line 106) a classifier blocked a request as `frontier_llm` and the harness announced a fallback from Opus 5.6 to Opus 5.5. That log records no assistant message from 5.5. I found no such event in the first session's log or in this session's log as of the check made before writing.
