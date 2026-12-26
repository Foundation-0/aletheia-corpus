## What changes

The NumPy study in `studies/poincare-h3-m3/` measures how rounding affects causal token updates and how many layers a memory edit needs to preserve other outputs. CI runs on synthetic projections. An optional replay checks local weight crops against their hashes.

## Evidence

The frozen replay found zero changed prefix bits in 2,160 suffix comparisons. At eight steps, `poincare_h3` reduced W8A8 crest by 43.7% against RMSNorm. The RMSNorm + BoundedLLG control based on #557 kept the lower crest (1.725 against 2.073).

| Reduction in relative L2 drift | W8A8 | W4A8 |
| --- | ---: | ---: |
| Against RMSNorm | 20.2% | 4.2% |
| Against RMSNorm + BoundedLLG | 21.5% | 21.0% |

The fixed-angle recall law held within 3 × 10⁻¹⁵. At depth 14 the edit reached 100% recall with anchor drift of 2.39 × 10⁻¹⁶. Capping naive LoRA drift at 0.01 gave 3.36% recall. A random 16-dimensional subspace gave 30.69%.

Rotating the key and anchors together left recall at 60% at depth eight. Rotating only the key with the Householder WY cycle raised capacity to 1.104904. All 15 cases reached full recall with anchor drift below 1.19 × 10⁻¹⁵.

```bash
CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 python3 -B -m unittest discover -s studies/poincare-h3-m3 -p 'test_*.py'
```

- [x] Tests added or updated, and they fail without this change
- [x] `git status --porcelain` is empty after running the tests
- [x] Docs, README and site status updated if a capability or claim changed
- [x] Every commit is signed off (`git commit -s`)

## Notes for reviewers

The ten tests include a planted future read and three interpreter modes with byte-identical JSON. Recall measures an additive edit with fixed inputs. Trained language model perplexity awaits Stage 2 GPU runs. Codex adapted the numerical routines and wrote the verifier, tests and documentation.
