# PR Draft: `lamm-mit/ByTheirOwnMaking`

**Target:** `https://github.com/lamm-mit/ByTheirOwnMaking` (`Apache-2.0`, `isPrivate: false`, `isArchived: false`, 0 open PRs/issues)  
**Patch:** `ByTheirOwnMaking.patch`

**Title:**
`fix(lora): guard degenerate k <= 0 and empty chunks in finalize_reference_capture`

**Body:**

In `src/alchemi_rsi_experiment.py`, `OrthogonalExpandingLoRALinear.finalize_reference_capture` computes:

```python
k = min(max_k, max(32, n_req), valid_pos, self.in_features // 2)
U_top = U[:, -k:]
inv_s = torch.rsqrt(torch.clamp(evals_pos[-k:], min=1e-8))
```

When `valid_pos == 0` (for example on an all-zero activation capture), `max_k <= 0`, or `self.in_features < 2`, `k` becomes `0`, so Python evaluates `U[:, -0:]` as `U[:, 0:]` and `evals_pos[-0:]` as `evals_pos[0:]`. Instead of leaving `self.V_in_ref` empty, QR orthonormalizes all `M` zero-mode columns and stores an `(in_features, M)` subspace. An empty concatenated tensor `X.shape[0] == 0` also raised `IndexError` at `evals_pos[-1]`, and calling `finalize_reference_capture()` with no chunks left any prior `self.V_in_ref` intact.

This patch resets `self.V_in_ref` to an empty `(self.in_features, 0)` tensor and clears `self.ref_chunks` whenever `ref_chunks` is empty, `X.shape[0] == 0`, or `k <= 0`, and adds unit tests in `tests/test_reference_capture.py`.

### Verification

- Ran `tests/test_reference_capture.py` (`4` tests covering zero-activation chunks, empty-row and zero-chunk captures, non-positive `max_k` / `in_features == 1`, and orthonormal non-degenerate recovery + re-capture reset) across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`: all `4/4` pass in each mode.
