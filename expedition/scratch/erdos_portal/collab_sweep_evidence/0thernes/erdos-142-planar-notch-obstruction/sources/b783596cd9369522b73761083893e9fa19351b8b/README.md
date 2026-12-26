# All-$\beta$ Planar Notched-Domain Midpoint-Potential Obstruction and Exponential Arbitrary-Deletion Lower Bounds

[![CI](https://github.com/0thernes/erdos-142-planar-notch-obstruction/actions/workflows/ci.yml/badge.svg)](https://github.com/0thernes/erdos-142-planar-notch-obstruction/actions/workflows/ci.yml)

Lean 4.37.0-rc1 + Mathlib formalization and AMS-LaTeX paper proving all-beta (1/12, 1/8] planar notched-domain midpoint-potential impossibility and exponential Lebesgue-outer-measure arbitrary-deletion lower bounds.

**Active** · Version `1.0.0` · 15 December 2026 · **Unrefereed** · **Erdős Problem #142 remains OPEN**

- **Author:** Alexander Stephen Donahue ([ORCID `0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648), Independent Researcher, Spokane, Washington)
- **Contact / Web / GitHub:** `0_0@0thernes.art` · `https://0thernes.art` · `https://github.com/0thernes`
- **Toolchain:** `leanprover/lean4:v4.37.0-rc1` (pinned Mathlib commit `c47f9ad906c5ec32a953f99911b446cd26dcc123` (`MATHLIB_PIN.txt`)); `autoImplicit = false`, `relaxedAutoImplicit = false`
- **Licenses:** `Apache-2.0` (Lean/Python code) · `CC-BY-4.0` (manuscript & documentation)

[**Quickstart**](#quickstart) · [**Usage**](#usage) · [**Claims & Falsification**](CLAIMS.md) · [**Limitations**](LIMITATIONS.md) · [**Replication**](REPLICATION.md) · [**Architecture**](docs/architecture.md) · [**White Paper**](paper/Donahue_2026_planar_notch_obstruction.pdf) · [**License**](LICENSE)

## Main Results (All $\beta \in (\tfrac{1}{12}, \tfrac{1}{8}]$)

Directly over Mathlib's real plane `Pt := ℝ × ℝ` and two-dimensional Lebesgue outer measure `MeasureTheory.volume` (requiring **zero** measurability assumption on the retained set $S$ or potential $f$):

1. **Theorem 1 (`PlanarNotch.Palomar.all_beta_uniform_gap_exponential`):** For every $\beta \in (\tfrac{1}{12}, \tfrac{1}{8}]$, uniform high-strip gap $g \ge 0$ ($\beta + g \le \tfrac{1}{8}$), multiplicative notch scaling $\lambda \in (0,1]$, and step $\eta > 0$ with $g + (1-\lambda) \le \eta \le (12\beta - 1)/5120$, any midpoint potential $f$ on `UniformRetained β g lam` obeys $K \ge (2^{n(\beta,\eta)} - 1)/36$ where $n(\beta,\eta) = \lfloor (12\beta - 1)/(800\eta) \rfloor$.
2. **Theorem 2 (`PlanarNotch.Palomar.all_beta_full_domain_impossibility`):** For every real $\beta \in (\tfrac{1}{12}, \tfrac{1}{8}]$ (including both $\beta = \tfrac{1}{10}$ and the exact upper endpoint $\beta = \tfrac{1}{8}$), there exists no bounded midpoint potential on the full planar notched domain $R_\beta = L_\beta \cup H_\beta \cup N_\beta$.
3. **Theorem 3 (`PlanarNotch.Palomar.all_beta_finite_grid_obstruction`):** For every $\beta \in (\tfrac{1}{12}, \tfrac{1}{8}]$ and integer scale $L_0 \in \mathbb{N}$ with $\eta = 2^{-L_0} \le (12\beta - 1)/5120$, there exists an explicit finite grid witness set $F \subset D\mathbb{Z}^2$ ($D = \eta/384$) whose translates along $U_\eta = \{(p,q) : 0 \le q \le p \le \eta/1024\}$ lie inside $R_\beta$, have pairwise disjoint footprints, and force $K \ge (2^{n(\beta,\eta)} - 1)/36$ on any subset $S \subseteq R_\beta$ containing $F + u$.
4. **Theorem 4 (`PlanarNotch.Palomar.all_beta_arbitrary_measurable_deletion_exponential`):** For every $\beta \in (\tfrac{1}{12}, \tfrac{1}{8}]$, $L_0 \in \mathbb{N}$ with $\eta = 2^{-L_0} \le (12\beta - 1)/5120$, and **any** subset $S \subseteq R_\beta$ (not assumed measurable) with $\mu_2(R_\beta \setminus S) < \eta^2 / (2 \cdot 1024^2)$, any midpoint potential $f$ on $S$ obeys $K \ge (2^{n(\beta,\eta)} - 1)/36$ (hence $K \ge \exp(\Omega_\beta(\delta^{-1/2}))$ as $\delta \downarrow 0$).


## Quickstart

Prerequisites: Lean `leanprover/lean4:v4.37.0-rc1` (`elan`) and Python `3.12+`.

```bash
python3 tasks.py setup
python3 tasks.py test
python3 tasks.py reproduce
python3 tasks.py audit
```

## Usage

### Common path (exact-arithmetic check)

```bash
python3 scripts/verify_suite2.py
```

### Full Lean + kernel + negative-control path

```bash
lake build
lake env lean VerifyAxioms.lean
lake env lean PalomarChallenge.lean
lake env leanchecker PalomarSolution
lake env leanchecker NonVacuity
python3 scripts/verify_suite2.py --check-lean
```

### Documented failure / negative-control path

Running Lean directly on any negative control in `Falsify/` must fail with a non-zero exit code (confirming the theorems cannot bypass $\beta \in (1/12, 1/8]$ or assert impossible bounds):

```bash
lake env lean Falsify/BadBetaAtTwelfth.lean    # expected: non-zero exit code (type error)
lake env lean Falsify/BadBetaAboveEighth.lean  # expected: non-zero exit code (type error)
lake env lean Falsify/BadBound.lean            # expected: non-zero exit code (type error)
```


## Limitations

See [LIMITATIONS.md](LIMITATIONS.md) for the full epistemic, formalization, and verification boundaries. In particular, this work is **unrefereed**, prepared with AI assistance under human direction, and does **not** resolve Erdős Problem #142.

## Citation & Integrity

Cite via [CITATION.cff](CITATION.cff) · [GitHub Release `v1.0.0`](https://github.com/0thernes/erdos-142-planar-notch-obstruction/releases/tag/v1.0.0) · Software Heritage `swh:1:snp:dac7824be476c5582d1dbaa4040cd7d7050c3c52` (request `2764072`). All tracked files are checksummed in [SHA256SUMS.txt](SHA256SUMS.txt) (`python3 tasks.py checksums`).
