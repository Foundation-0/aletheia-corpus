# PR Draft: `Hleephilip/ProbFormer_public`

**Target:** `https://github.com/Hleephilip/ProbFormer_public` (`MIT`, `isPrivate: false`, `isArchived: false`, 0 open PRs/issues)  
**Patch:** `ProbFormer_public.patch`

**Title:**
`fix: preserve softmax shift-invariance in attention variance, include image seed in diversification, and fix GainCache byte accounting`

**Body:**

Three concrete bugs in the diagonal moment propagation and FLUX diversification paths change variance estimates and sampling diversity independently of the representative forward pass:

1. **Softmax shift-invariance in attention variance (`moments/diagonal.py`, `backbones/flux.py`):**
   Because attention weights sum to 1 ($\sum_j a_{ij} = 1$), shifting all value tokens by a constant $v_j \mapsto v_j + c$ leaves $\sum_j a_{ij} v_j$ shifted by $c$ with zero change in sensitivity to $Q$ or $K$. Computing output variance via `av @ v^2` omits the negative off-diagonal softmax covariances $\operatorname{Cov}(a_{ij}, a_{im})$ ($j \neq m$): for a constant value tensor ($V \equiv 10.0, u^V = 0$), `attention_moments_eager` and `attention_variance` returned non-zero variance, and on $V \sim \mathcal{N}(5, 1)$ against float64 Monte Carlo (`50,000`–`100,000` samples) the pre-fix operator inflated variance by `32.02x` mean (`156.81x` max) at $u^V = 0$ and `9.12x` mean (`14.08x` max) at $u^V = 10^{-3}$.
   Replacing that step with a shared shift-invariant factorized $Q+K$ operator (`_query_key_attention_variance`, `_query_key_attention_cov`) around mean-centered keys and values separates independent per-key logit contributions $\sum_j a_{ij}^2 (v_j - m_i)^2 z^K_{ij}$ from the shared-query Jacobian $J^Q_i = d_h^{-1/2} \sum_j a_{ij} (v_j - m_i) k_j^\top$ (and the analogous paired conditional/unconditional cross-covariance), yielding exact `0.0` variance on constant $V$, invariance to arbitrary constant shifts in $V$, and `0.9975x`–`0.9991x` mean agreement (`1.50%`–`1.88%` max relative error) against float64 Monte Carlo without materializing $N \times N$ tensors across query chunks.

2. **`ImageDiversification` omitting `self.seed` (`applications/img_diversify.py`):**
   While `candidate_seed` passed `self.seed` into `auxiliary_seed(...)`, `noise_seed` used `self.token_seed` directly at the first intervened step and `auxiliary_seed(self.token_seed, step, 0, "flux-diversity-token")` afterward. Every `image_seed` in `range(seed, seed + count)` therefore drew the exact same directional perturbation $\epsilon$ at `sample_block`. Passing `self.seed` into `auxiliary_seed(self.token_seed, self.seed, step, "flux-diversity-token")` gives each image seed and intervened step an independent perturbation.

3. **`GainCache.bytes` leak on recycled `id(weight)` overwrites (`backbones/flux.py`):**
   When an expired weakref entry remained in `self.entries` and a new weight tensor reused the same `id(weight)`, `self.entries[key] = ...` overwrote the slot without subtracting the evicted tile's bytes from `self.bytes`. Popping the stale entry before inserting keeps `self.bytes` equal to the cached tile footprint so the LRU limit does not drift downward.

4. **Lazy package import and CPU unit tests (`__init__.py`, `tests/test_probformer.py`):**
   Moved top-level `ProbFormer` / `diffusers` imports to lazy `__getattr__` / function scope so `probformer.moments` and CPU tests run without `diffusers` installed, without changing `from probformer import ProbFormer`. *(Note: `ImageDiversification._capture` still calls `native_prediction` inside the outer transformer hook; capturing `initial_depth - 1` directly during the outer pass is left untouched here to keep this fix minimal.)*

### Verification

- Added 6 CPU unit/Monte Carlo regression tests in `tests/test_probformer.py` covering constant-$V$ zero variance, shift invariance, `40,000`-sample float64 Monte Carlo agreement (including paired CFG `cross_cov`), `GainCache` weakref overwrite accounting, per-image `noise_seed` independence across seeds `0..7` at steps `1..3` (with mocked pipeline/backbone), and lazy package import.
- Ran `pytest tests/test_probformer.py -v` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`: `6 passed` in all three modes (`diffusers` GPU checkpoints SD3/FLUX were not run locally).
