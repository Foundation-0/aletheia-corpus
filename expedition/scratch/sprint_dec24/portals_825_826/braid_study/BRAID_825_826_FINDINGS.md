# Portals 825 & 826 Exact-Q Frontier Braid Findings (`H4=0`, `WEIGHTS=0`)

**Verifier:** `verify_braid_825_826.py` (CPU-only, `0` GPU/Lean, `0` bare asserts, `3x R4` byte-identical `542740d9124d`, payload `3d4e891ccd80`). Full T1–T4 analysis: `SOP27_WHY_PEEL_825_826.md`.

## 1. Portal 826 (`Inkling-2-Mini-Thinkingless`, Apache-2.0): Zero-Leakage Pass-Selective Surgery
- **Exact-$\mathbb{Q}$ Ridge Leakage Theorem:** Under ridge penalty $\gamma \| \Delta W X_0 \|_F^2 + \lambda \|\Delta W\|_F^2$, exact pass-0 leakage ratio is $\rho_{\mathrm{leak}}(\gamma,\lambda,\theta) = \frac{\lambda \cos\theta}{\gamma \sin^2\theta + \lambda}$. At $\cos\theta = 9701/9901$ (`0.9798`), $\lambda=0.01$, $\gamma=1.0$, ridge leaks **`0.1960`** (matching `Thinkingless` `L11` `0.2121`), and patching non-loop `L0` directly explains the `low` (`74.53%<76.14%`) & `none` (`75.34%<81.23%`) regressions.
- **Exact-$\mathbb{Q}$ Schur-Complement / Null-Space Projector (`0` Floats):** With $P_0^\perp = I - X_0(X_0^\top X_0)^+X_0^\top$ and $\widetilde{X}_+ = P_0^\perp X_+$, $\Delta W_{\mathrm{null}} = Y_+ \widetilde{X}_+^\top (\widetilde{X}_+ \widetilde{X}_+^\top + \lambda I)^{-1} P_0^\perp$ achieves **exact `0/1` pass-0 leakage** (vs ridge `0.0540` at `1.213x` norm). **Honest `Law-4` obstruction:** if $\mathrm{span}(X_+) \subseteq \mathrm{span}(X_0)$ (e.g., non-loop `L0`), $\widetilde{X}_+ = 0 \implies \Delta W_{\mathrm{null}} = 0$ identically.
- **Real Cached `Dory 2.0 4B` `L19.o_proj` Block-Quant Survival & `LPI-376` Subspace Cert (`4/4` forgeries rejected):**

| Quant Format (Merged `W + ΔW_null`) | `pass12_cos` ↑ | `pass12_rel_err` ↓ | Induced Pass-0 Leak ↓ | `LPI-376` Subspace Bound ↓ | Cert `@0.25` / `@0.50` |
|---|---:|---:|---:|---:|:---:|
| **`BF16`** (`Thinkingless` target) | **`0.99999`** | **`0.00449`** | **`0.00474`** | **`0.00808`** | **PASS / PASS** |
| **`MXFP8 [32,32]`** (`Inkling L20–23`) | **`0.99535`** | **`0.09721`** | **`0.10331`** | **`0.17575`** | **PASS / PASS** |
| **`H_64 + TFP6 IH-4`** (Tier 2 `4.25b`) | **`0.96826`** | **`0.25362`** | **`0.28036`** | **`0.46781`** | FAIL / **PASS (sole 4b!)** |
| **`H_64 + S63-4b`** (Tier 1 `4.25b`) | `0.95362` | `0.31192` | `0.31942` | `0.54410` | FAIL / FAIL |
| **`NVFP4 [1,16]`** (`Inkling L0–19`) | `0.94084` | `0.35650` | `0.36828` | `0.63446` | FAIL / FAIL |

- **Transfer Rule (`Dory 2.0 4B` `L15–L36`):** Apply Schur/null-space surgery strictly inside looped core layers (never `L0`), either as a `<1 MB` unmerged F32/BF16 LoRA sidecar OR merged only into `BF16`/`W8`/`MXFP8` (`--pin-loop-out-w8`), never into `NVFP4`/`S63` 4-bit weights.

## 2. Portal 825 (`ais523` `(2,14)` UTM): Exact $\mathbb{F}_2$ Möbius / Reed-Muller Butterfly $M_k$ vs `H_64`
- **Live TM & Algebraic Verification:** Executing `ais523`'s exact 6-transition left-half (`e p P q`) TM reproduces **`292/292`** programs (`k=1..3` exhaustive `4+16+256` + `16` at `k=4`) incl. the deterministic `q`-tail spurious-`1` quirk; $M_k = \begin{pmatrix}1&1\\0&1\end{pmatrix}^{\otimes k}$ satisfies $M_k^2 = I$ (`k=1..6`, `192` XOR gates at `n=64`), $(M_k)_{i,j} = [(i \mathbin{\&} j) == i]$, and running-XOR order $R^{2^k} = I$.
- **Law-4 / Law-5 Split (Kill vs Genuine Transfer):** **KILL** $M_k$ over $\mathbb{R}$ as a weight rotation: exact condition number **$\kappa(M_6) = \phi^{12} = 321.9969$** (vs orthogonal `H_64` $\kappa = 1.0000$). **ADOPT** strictly in pure $\mathbb{F}_2$: zero-multiplier `192`-XOR self-inverse butterfly for balanced weight-32 degree-1 Reed-Muller sign masks, burst-parity coding, and power-of-2 running-XOR schedules (`EIM-1` / `Weft`).
