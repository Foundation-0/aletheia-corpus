# Updated PR `#24` Title & Body Note (`Moissanite-Labs/siliquant#24`, Closes `weft-loom#44` `N11`)

- **Recommended Updated PR Title:**
  `Studies: Leech/E8/Hadamard Spectral Symbiosis (AUDIT-028/031) & Reconciled Neuron Homology Unlock (AUDIT-059)`

---

## Ready-to-Paste Updated PR `#24` Description

This Draft PR packages two strictly self-contained, zero-edit Python-stdlib research studies under `studies/` (zero changes to existing repository code, experiments, or workflows):

1. **`studies/expedition-lattice-spectral-symbiosis/` (`AUDIT-028`, `AUDIT-031`):**
   - Exact Leech $\Lambda_{24}$ cover shaping, exact $E_8$ Voronoi $L_1$ radius (`8/3`), Hadamard-rotated $E_{8,\mathrm{Had}}$, and zero-float spectral outlier splitting (`siliquant_lattice_symbiosis.py`, `siliquant_leech_shaping_r2.py`, canonical zero-float certificates, and `SYMBIOSIS_REPORT.md`).
2. **`studies/expedition-neuron-homology-unlock/` (`AUDIT-059`, reconciled with [`Moissanite-Labs/weft-loom#44`](https://github.com/Moissanite-Labs/weft-loom/pull/44) @ `e660cd3d`):**
   - Exact pure-$\mathbb{Q}/\mathbb{Z}$ statistical, $\mathbb{Z}_2$ equalizer, and `-O`-immune recounter kernel (`neuron_homology_exact.py`, **`24/24` `100.0%` `aletheia v2.0.0 mutate` killed**), standalone + live extraction bridge (`qwen_neuron_map_bridge.py`), R5 test suite (`test_qwen_neuron_map_r5.py`), unchanged pinned live extraction certificate (`qwen_neuron_map_certificate.json`, `canonical_sha256: 4abe6020...`), and published zero-shared-code independent verifier (`check_048_audit059_independent.py`).

### In-Branch Fulfillment of All `7 + 4` Rulings from `Moissanite-Labs/weft-loom#44` (`CHECK.md` `N1`–`N11`)

Following our posted one-by-one rulings on the independent two-pass outside check (`weft-loom#44`), this revision folds all `11` tightenings directly into `studies/expedition-neuron-homology-unlock/` while keeping `qwen_neuron_map_certificate.json` byte-identical for historical transparency:

- **`N1` ($\mathbb{Z}_2$ sign-symmetry & `83–87%`):** Narrowed to an arithmetic consistency identity motivating margin-centered $\Delta_{\mathrm{lin}}/\kappa$ rather than a parameter-free prediction; credited `weft-loom#44`'s exact `Binomial(m, 1/2)` / cluster-law foundation and cross-linked [`Moissanite-Labs/siliquant#31`](https://github.com/Moissanite-Labs/siliquant/pull/31) (`AUDIT-106R`, Falcon-H1-Tiny exact $\mathbb{Z}_2$ conservation).
- **`N2` (L19 column-block enrichment & Exp 8 selection):** Added exact two-block stratified convolutions in code & prose (`3.08e-10` L15, `1.42e-3` L19); explicitly stated individual `< 0.01` block clearance holds for L15 only (L19 blocks are `1.30e-2` and `2.81e-2`) and that Exp 8's selection uses activation deltas on 8 prompts (not activation-free).
- **`N3` (Heavy-tailed selected columns):** Explicitly attributed the unconditional kurtosis jump to Exp 8's weight factor $|u^\top W_0|$ (`p ≈ 0.12 / 0.16` once matched).
- **`N4` (`2^-16` scale):** Relabeled as fixed-point $2^{-16}$ quantization (recording exact sub-$2^{-16}$ `bf16` counts: `505,149` L15 / `447,042` L19, verified live in `check_048_audit059_independent.py --live`).
- **`N5` (Pythia trajectory):** Narrowed to single-run `py0` checkpoints (`1k -> 8k -> 32k -> 143k`) plus `143k`-only endpoints for `py1`/`py2`.
- **`N6` (Gemma 4 E4B L10):** Removed causal "because" framing; demoted `mean_out` (`1.3048%` lead over L09, $\rho = +0.1607, p \approx 0.15$) strictly to a post-hoc exploratory target for a blind activation test.
- **`N7` (`21/21` vs `21/24`):** Promoted the honest all-layer **`21/24`** sign test ($p = 2325/8{,}388{,}608 = 2.77 \times 10^{-4}$, documenting reversed boundary layers `L00`, `L01`, `L23`) across report, README, bridge, R5 suite, and independent verifier.
- **`N8` (Published independent checker):** Published path-free, parameterized, zero-shared-code `check_048_audit059_independent.py` (standalone stdlib default + `--live --repos-dir`).
- **`N9` (1,000-draw permutation null):** Labeled strictly as a simulation code cross-check of the exact hypergeometric law.
- **`N10` (Playbook ranges):** Replaced `30–45%` with exact `20.8%–40.8%`, removed unsourced `7.8%–17.2%`, and attributed `85/96` strictly to Exp 8 repetition cutoffs.
- **`N11` (PR description):** Updated here to cover both studies cleanly.

### Verification

- `4/4` isolated `-I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`):
  - `qwen_neuron_map_bridge.py --json`: `d61f2dc4536ff13937caad0c116477479f56bb318ad3a83a28f4bda193efc372`
  - `test_qwen_neuron_map_r5.py`: `953f5ed0b8ea96385f2d32bbcda57ac7b3b2d190d3fe95e2389b5f1d864f2160` (`6/6` groups PASS)
  - `check_048_audit059_independent.py`: `26a1607fd51758c2423194e496a23c440b7b80d5b840a31af94207139b92a3fb` (`ALL_INDEPENDENT_CHECKS_PASSED`)
- `aletheia v2.0.0 mutate neuron_homology_exact.py`: **`24/24` (`100.0%`) KILLED, `0` survived, `truncated=False`**.
- `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`: **`PASS`** on both `studies/expedition-lattice-spectral-symbiosis/` and `studies/expedition-neuron-homology-unlock/` (`0` bare asserts, `0` leaks, `0` CRLF, `0` `__pycache__`, `0` safety findings).
