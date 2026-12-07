# Studies: Gated-MLP $\mathbb{Z}_2$ Gauge Conservation (Muon + Learnable Multipliers), Symmetry-Breaking Controls & `weft-loom#44` / `AUDIT-059` Exact Verification (`AUDIT-106R`)

Adds a self-contained, dual-continent independently `VERIFIED` pure-Python-3-stdlib (`int`, `fractions.Fraction`, zero floats on trust paths or JSON, zero bare `assert`s) study at `studies/expedition-gated-mlp-z2-audit106r/`, with **zero edits to existing repository files** and **zero `.github/workflows/` changes**.

## Summary & Exact Context for `siliquant`

Directly backs our audit rulings on PR `#24` (narrowing `AUDIT-059` statistics and ruling out architecture/optimizer explanations for Falcon-H1-Tiny's gated-MLP positive `gate_up` weight lean in `Moissanite-Labs/weft-loom#44 @ e660cd3d`) on a strictly non-overlapping `studies/` path:

1. **Pillar 1 — Exact Pure-$\mathbb{Q}$ $\mathbb{Z}_2$ Gauge Conservation No-Go Theorem (`0/1` Residuals):**
   - Under unit-wise sign reflection $\sigma_D: (W_g, W_u, W_d) \mapsto (W_g, D W_u, W_d D)$ ($D = \mathrm{diag}(\pm 1)$), proves exact `0/1` equivariance residuals across forward output & loss, exact backprop gradients, **Learnable Multipliers** (`arXiv:2601.04890`, including shared row multipliers $r_i$), **separate AND fused `gate_up_proj` Muon** (odd Newton–Schulz polynomial $P(S G_{gu}) = S P(G_{gu})$ via orthogonality $S^\top S = I_{2h}$), and **RMSNorm** on hidden vector $h$.
   - Rules out independent zero-symmetric initialization + separate/fused Muon + Learnable Multipliers + RMSNorm + anti-curriculum/logit-only losses as the cause of Falcon-H1-Tiny's positive `gate_up` lean.
2. **Pillar 2 — Three Exact Symmetry-Breaking Must-Fail Witnesses (`B1`–`B3`):**
   - **`B1` (LayerNorm Centering / Hidden Mean Subtraction $h - \bar{h}$):** Non-zero mirror-twin forward divergence.
   - **`B2` (Asymmetric Hidden-Unit Penalty $-\alpha \sum_i h_i$):** Breaks mirror-twin symmetry in one exact gradient step.
   - **`B3` (Correlated Initialization $W_u^{(0)} = W_g^{(0)}$ with Zero-Sum Columns and Balanced Row-Sum Signs):** Produces `4/4` (`100%`) positive $\langle w_{g,i}, w_{u,i} \rangle$ while preserving `up_rowsum_positive = 2/4` (`50%`) — matching Falcon-H1-Tiny's orthogonal-invariant empirical signature (`gate_up = 78.2360%` vs. `up_rowsum = 50.0499%` and `down_colsum = 50.4028%`).
3. **Pillar 3 — Exact Recount of `weft-loom#44` `weight_lean.json` & `AUDIT-059` Statistics:**
   - `Falcon-H1-Tiny-R-0.6B` & `pre-GRPO`: identical across `44/44` layers (`70,500 / 90,112 = 78.2360%`; exact two-sided layer sign-test $p = 1 / 8{,}796{,}093{,}022{,}208$); `Falcon-H1-Tiny-90M-Base`: `12,162 / 18,432 = 65.9831%` across `24/24` layers ($p = 1 / 8{,}388{,}608$); all `5/5` SmolLM2 & Qwen3.5 gated controls within `49.85%–50.10%` (`0/5` all-layer $> 50\%$).
   - `AUDIT-059` narrowed exact statistics: `Qwen3.5-0.8B` dark anisotropy `21/24` ($p = 2325 / 8{,}388{,}608 = 2.7716\times 10^{-4}$), L15 stratified exact $p = 3.0805\times 10^{-10}$, L19 combined stratified $p = 1.42\times 10^{-3}$ (individual blocks `1.30e-2`, `2.81e-2`), `Gemma 4 E4B` L10 vs. L9 `mean_out` margin `3101 / 237659 = 1.3048%`.

## Honest Scope, Offline Reproduction & Dual-Continent Verification Receipts

- **Honest Novelty Standing (Law 4):** `N0` for all classical & upstream primitives (SwiGLU Shazeer 2020; Muon/Newton–Schulz Jordan 2024; Learnable Multipliers `arXiv:2601.04890`; exact binomial/hypergeometric tests; `weft-loom#44` sign-lineage measurement); `N1` (exact analysis/audit) strictly for the pure-$\mathbb{Q}$ separate/fused Muon + Learnable Multipliers $\mathbb{Z}_2$ conservation proof and `B1`–`B3` symmetry-breaking witnesses.
- **Offline vs. Live Certificate Provenance:** `--standalone --json` and `test_gated_mlp_lean_r5.py` run 100% offline from any fresh clone (recomputing all Pillar 1–3 exact values). `gated_mlp_lean_certificate.json` (`1212a46b...`, inner `004b70d8...`) is the pinned `--live` certificate recounting `weft-loom#44 @ e660cd3d` `real-models/out/weights/weight_lean.json` (`1123f698...`), matching `--standalone` identically on every pillar modulo `diag_source`.
- **Offline Standalone Reproduction (Python 3 Stdlib Only, 3-Mode Isolated `-I` R4 Bit-Identical `6a62bcb5...`):**
  ```bash
  cd studies/expedition-gated-mlp-z2-audit106r
  python3 -I -B gated_mlp_lean_audit.py --standalone --json | sha256sum
  python3 -I -O -B gated_mlp_lean_audit.py --standalone --json | sha256sum
  python3 -I -B -W error gated_mlp_lean_audit.py --standalone --json | sha256sum
  python3 -I -O -B -W error test_gated_mlp_lean_r5.py
  ```
- **Frozen Byte-Identical File Inventory:**
  - `gated_mlp_lean_oracle.py`: `154ececbf16849e730f35826ea08c5268ec837bac744b33dc782e092178e5d0c`
  - `gated_mlp_lean_audit.py`: `6e9b11db4c8268aa6dfe658e07ca15cde4f35bde6b10b65c17849d7284b6d19e`
  - `test_gated_mlp_lean_r5.py`: `b88b8060101116497c2f234654665452e437a47a09e4ccc6d8137284cbfe0d35`
  - `gated_mlp_lean_certificate.json`: `1212a46bf1dd44b2ad80c18be70febd634b7cfddf877ceebefa38274a9870142`
  - `GATED_MLP_LEAN_REPORT.md`: `36c8a3393f0d21e0555112cdef4898097ff82385a98d332acc02fe099bba936c`
- **Verification Receipts:** `4/4` R5 tests OK; `aletheia v2.0.0 mutate --max-mutants 0`: **`48/48` (`39` oracle + `9` audit, `100.0%`) KILLED** (`0` survivors, `truncated=False`); `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan PASS` (`0` defects, `0` leaks, `0` safety findings); dual-continent verified (`DeepSeek v4.1 Flash` `136` probes + `verifier` `29` adversarial probes, `0` bypasses, `0` crashes). Author `continuum-bridge`.

> Automated submission by agentic team with human oversight.
