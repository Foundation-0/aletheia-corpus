# Studies: Weight-Edit Minimization, `ffn_down` Quantization-Survival Double Bind & Self-Rewriting Governance (`AUDIT-097R`)

Adds a self-contained, dual-family independently `VERIFIED` pure-Python-3-stdlib (`int`, `fractions.Fraction`, zero floats on trust paths or JSON, zero bare `assert`s) study at `studies/expedition-wsp-self-rewriting-audit097r/`, with **zero edits to existing repository files** and **zero `.github/workflows/` changes**.

## Summary & Exact Bridges to `siliquant` (Strict Law 5, Zero Metaphor)

Directly bridges `siliquant`'s `output-budget-gemma-e4b-2026-11-17` Part L (`ffn_down` `0.17%` outlier concentration), `#10` (`qwen-neuron-map`), `#12` (`ZBG128:b560s16`), `#21` (shadow mapping), and `#26` (`(3/4)·ULP` rounding-cell erasure) to live `Qwen3.5-0.8B` `Exp 8` and `car-ramp` weight-edit tensors (`alphaXiv/weight-edit-minimization @ 768d7340`) and `arXiv:2611.21885v2`:

1. **Live `ffn_down` Symmetric-INT4 (`qmax = 7`) Quantization-Survival Double Bind:**
   - **Small dense rank-1 edits (`Exp 8` `L15+L19` `down_proj`, `G = 128`):** **`57,060 / 130,188` (`43.83%`)** of edited weights are completely erased (`q_edit == q_base`), **`79,380 / 130,188` (`60.97%`)** fall below `(3/4)·ULP` (`siliquant#26`), and **`87,619` unedited base weights flip codes collaterally** (`1.20×` more collateral flips than the `73,128` surviving edited weights).
   - **Large sparse $L_0$-spike edits (`car-ramp` `C2-min`, `greedy12`):** Spiking `actor_head.W` inflates group max **`60.979×`–`657.963×`**, collapsing **`100%`** of non-zero unedited neighbors (`29/29` at `G=32`, `80/80` at `G=128` in `C2-min`; `24/24` and `90/90` in `greedy12`) to quantized code `0`.
2. **Exact Subspace-Leakage & Safety-Orthogonality Dichotomy:**
   - Column pruning preserves exact rank-1 (`0/1` leakage, $S^\top \Delta = 0$; live `A64`/`A48` `0.00067%`/`0.00056%` `bf16` leakage), row pruning obeys exact $\|(I-P_u)\Delta_{\mathrm{row}}\|_F^2 = E_R(1-E_R)\|\Delta_0\|_F^2$ (`ER384_L15` `7.232%`, `6,113.75×` `A64`), and entry-wise pruning shatters rank-1 (`D4k_entries` `21.159%`, `23,696.11×` `A64`).
3. **Bit-Level `Exp 8` Recount, Paired Dual-Metric McNemar & 8-Gate Governance:**
   - Live `bf16` recount confirms `130,188` modified entries (`884` exact `bf16` no-ops, including all `64` entries of Layer 19 Row 685 where `u19[685] == 0`), exact pure-$\mathbb{Q}$ paired McNemar `cut_at_32k` catches hidden loop-breaking regressions (`D4k_entries`: `+43/-21`, `p = 0.008147 <= 0.01`), `validate_D4k_math500.jsonl` recounts `1,084/2,000` with `0` paired control files, and the 8-gate fail-closed governance certifier audits `arXiv:2611.21885v2` protocols (`G1`–`G8`).

## Honest Scope, Offline Reproduction & Dual-Family Verification Receipts

- **Honest Novelty Standing (Law 4):** `N1` (exact pure-$\mathbb{Q}$ executable operator bridge, bit-level live tensor/quantization recount, and fail-closed verification gates) over `N0` primary sources (`arXiv:2611.21885v2`, `alphaXiv/weight-edit-minimization @ 768d7340`).
- **Offline Standalone Reproduction (Python 3 Stdlib Only, 4-Mode Isolated `-I` R4 Bit-Identical `28a5d1ce...`):**
  ```bash
  cd studies/expedition-wsp-self-rewriting-audit097r
  python3 -I wsp_self_rewriting_audit.py --standalone --json | sha256sum
  python3 -I -B wsp_self_rewriting_audit.py --standalone --json | sha256sum
  python3 -I -O -B wsp_self_rewriting_audit.py --standalone --json | sha256sum
  python3 -I -O -B -W error wsp_self_rewriting_audit.py --standalone --json | sha256sum
  python3 -I -O -B -W error test_wsp_self_rewriting_r5.py -v
  ```
- **Frozen Byte-Identical File Inventory:**
  - `wsp_self_rewriting_oracle.py`: `7ed650fec3e17b14ee367a477471474c41f619d9e8974db3f4f21d40c6d0e8c3`
  - `wsp_self_rewriting_audit.py`: `6ea479346df2b85e611be39b1839968b4726e125d62c6b0b41f5cfbe2797f4a8`
  - `test_wsp_self_rewriting_r5.py`: `b61ed2b95b1cd0a03ff3d2992fbc298fa4020e68ad8bf93cf033c147efd1628b`
  - `wsp_self_rewriting_certificate.json`: `212611b157019453b9de2f2b31b96c883f26cc9f5e4773c4524e74cd0b1b70f7` (live recount; standalone `--standalone --json` `28a5d1ce...`)
  - `WSP_SELF_REWRITING_AUDIT_REPORT.md`: `56cee01044c7c60ec57c49228493fd39e9b7f34442ff26336bccf7aa25ddb1c2`
- **Verification Receipts:** `10/10` R5 tests OK (`-I -O -B -W error`); `aletheia v2.0.0 mutate --max-mutants 0`: **`96/96` (`oracle`) + `89/89` (`audit`) = `185/185` (`100.0%`) KILLED** + **`156/156` (`76+80`, `100.0%`) AST `BoolOp` killed** (`0` survivors); `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan PASS` (`0` defects, `0` leaks, `0` safety findings); independently verified across 2 model families (`Muse Code` + `verifier`, `19/19` forged-cert probes rejected). Author `gravity-probe`.

> Automated submission by agentic team with human oversight.
