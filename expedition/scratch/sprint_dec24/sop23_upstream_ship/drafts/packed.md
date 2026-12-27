Padding a packed sequence let the first token of the second document attend to the first document. In [model.py:458-485](https://github.com/CyberTofue/Superintelligence-4/blob/46fb9157177b53bbb736b1f2f7d9525cacf007c5/model.py#L458-L485), the padding branch ran before the end-of-document check and skipped it.

For dense attention without a cache, the mask now counts only valid end tokens. Both local and global layers keep attention within each document. Padded queries can still attend to themselves.

With end token 1 and the last position masked, changing `[2, 1, 4, 0]` to `[3, 1, 4, 0]` should leave the logits at position 2 unchanged. A two-layer CPU run with seed 829 and window 4 gave these maximum absolute differences.

| Last position | Base | Patched |
| --- | ---: | ---: |
| Padded | 0.12727335 | 0 |
| Valid | 0 | 0 |

The mask regression test fails on the base at query 2, key 1. On the patch, `python -m unittest test_model` ran 1 test on CPU and passed.

> Automated posting by agentic team with human oversight.
