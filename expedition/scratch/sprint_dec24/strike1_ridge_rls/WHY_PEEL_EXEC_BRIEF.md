# Exec Brief: SOP-27 Why-Peel on Strike 1 (Streaming Ridge / Sqrt-RLS)
Full report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike1_ridge_rls/SOP27_WHY_PEEL_STRIKE1_RIDGE_RLS.md`
**Verdict:** Compound **~70% T1 (fixable) + ~30% T2 (real linear rank-64 ceiling) + T3 (7 un-fused FP32 cuSOLVER calls vs 1 BF16 Flash kernel)**. Intra-chunk blindness is **FALSE** (`ops.py:31-37` is exact token-causal RLS, `432/432` prefix checks).

## 1. Root Causes of Surprise A (`100%` MQAR Win vs `3.171/2.418 vs 2.312 BPB` CPython Fail)
- **T1-1 (Primary):** `gamma=0.98` is per 64-byte chunk (`0.98^{1/64}=0.999684/tok`, half-life **`2,196` tokens**). At `L=2048` (`N_eff=1,524 >> d=64`), RLS gain on a new local byte collapses to **`4.0%`** (`11.8%` at `512`), whereas `DeltaNet` (`beta=1`) overwrites at `100%` gain with `44`-tok half-life (`+0.70 BPB` over Ridge).
- **T1-2 (RoPE Scrambling):** `models.py:48` applies RoPE before `ridge()`. At `dt=512..1536`, `65.6%..75.0%` of RoPE pairs rotate `>=90 deg` (`mean cos +0.185..-0.050`), scrambling long-range content keys & accelerating `A_t` saturation.
- **T1-3 (3-Layer Depth Tax):** Replacing Layer 2 in `window-ridge-window` costs a flat `+0.102..+0.108 BPB` from `first512` through `after1024` (zero horizon gain extracted; yet Hybrid still beat DeltaNet `+0.0542 BPB` on 3/3 seeds in `1.48x` less time).
- **T1-4 (Tile Confound):** Direct audit of `email/*.py` (`25,998` IDs at `pos>=512`): `46.85%` repeat within `<512B`, **only `10.55%`** repeat solely in `[512, 2048)`, while `20.31%` came from earlier `2,048B` tiles erased by `language.py:12`!
- **T2 (Irreducible Wall):** Linear rank-`64` L2 regression averages colliding `n`-grams (`N_eff >> d`), whereas softmax (`tau^{-1}=8.0`) selects sharp sparse winners. Pure Ridge cannot replace local softmax for discrete byte syntax.

## 2. Root Cause of Surprise B (T3 Hardware Wall: `14.898 ms = 6.49x` Flash at `L=4096`)
- `ridge()` issues **7 un-fused FP32 cuSOLVER/trsm calls** (`7.085 ms` alone; **`63.6%` = `4.505 ms` inside `innovations()`**) + `6` prefix `torch.cat` copies vs **1 fused BF16 Flash kernel** (`2.296 ms`). Measured crossover: **`L* ~ 44.7K`** (`~6.3K-12.7K` fused; deleting `innovations()` + `C=128` cuts `7 -> 2` solves in PyTorch immediately!).

## 3. Actionable Next Steps (T4)
- **Ship `weft` PR #1 NOW (`PR_PLAN.md`):** Honest verified `N0/N1` benchmark (`100% vs 12.7%/2.7%` MQAR win + honest CPython/latency/conditioning boundaries, `0` hype).
- **Run 15-min Preregistered Stage-1b (RTX 3080, seeds `17,29,43`, `1.58M` params):** Multi-scale `gamma_h=(0.25,0.70,0.96)` + **NoPE on Ridge** + **parallel gated chunk-boundary Ridge (`C=128`, no `innovations`)** on `L=4096` doc-continuous CPython + cross-window correlated recall. **Kill gates:** pure Ridge `>=+0.40 BPB` (`<=2.77`); parallel hybrid `>=+0.05 BPB` past `512` on `L=4096` (else retire Ridge from raw-byte LM -> `PY-Gauge`); cross-window recall `>=90%` (`Window<5%`); latency `<=2.5x` Flash at `4096` (`<=1.35x` at `8192`).
