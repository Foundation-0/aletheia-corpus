# Sharp All-$k$ Uniform Interval Doubling and Binary-Tree Cantor Packing for $r_k(N)$

[![CI](https://github.com/0thernes/erdos-142-uniform-doubling-k/actions/workflows/ci.yml/badge.svg)](https://github.com/0thernes/erdos-142-uniform-doubling-k/actions/workflows/ci.yml)

Zero-Mathlib Lean 4.35.0 formalization and AMS-LaTeX paper proving sharp all-k uniform interval doubling bounds and exact binary-tree Cantor packing for r_k(N).

**Active** · Version `1.0.0` · 15 December 2026 · **Unrefereed** · **Erdős Problem #142 remains OPEN**

- **Author:** Alexander Stephen Donahue ([ORCID `0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648), Independent Researcher, Spokane, Washington)
- **Contact / Web / GitHub:** `0_0@0thernes.art` · `https://0thernes.art` · `https://github.com/0thernes`
- **Toolchain:** `leanprover/lean4:v4.35.0` (zero Mathlib / zero external Lean dependencies); `autoImplicit = false`, `relaxedAutoImplicit = false`
- **Licenses:** `Apache-2.0` (Lean/Python code) · `CC-BY-4.0` (manuscript & documentation)
- **Software Heritage SWHID:** [`swh:1:snp:39471a954d48990597ad9fc37df16690cb95633d`](https://archive.softwareheritage.org/swh:1:snp:39471a954d48990597ad9fc37df16690cb95633d) (request `2765473`, `accepted/succeeded/full`, 2026-12-15)

[**Quickstart**](#quickstart) · [**Usage**](#usage) · [**Claims & Falsification**](CLAIMS.md) · [**Limitations**](LIMITATIONS.md) · [**Replication**](REPLICATION.md) · [**Architecture**](docs/architecture.md) · [**White Paper**](paper/Donahue_2026_all_k_uniform_doubling.pdf) · [**License**](LICENSE)

## Main Results (All Machine-Checked in `PalomarSolution.lean`)

Let $r_k(N)$ denote the maximum size of a $k$-term arithmetic-progression-free subset of $\{0, 1, \dots, N-1\}$.

1. **Theorems 1–2 (`all_k_cantor_doubling`, `all_k_general_multiplier_cantor`) — Exact Integer Binary-Tree Cantor Packing:**
   Using `treeGap k s := if s ≤ k - 1 then 0 else (s - 2) / (k - 2)`, for every multiplier $M \ge 2$, $k \ge M+2$, depth $d$, and leaf count $1 \le m \le 2^d$ with $M m (k-1)^d \le (k-1-M)(k-2)^d$, $(mM+1)r_k(N) \le (m+1)r_k(MN)$ for every $N \ge 1$.
2. **Theorem 3 (`universal_ceiling_all_M`) — Exact Universal Upper Ceiling:**
   For every $M \ge 2$ and $k \ge M+1$, $N_0 = \lceil k/M \rceil$ gives $\inf_{N \ge 1} r_k(MN)/r_k(N) \le M - 1/\lceil k/M \rceil$.
3. **Theorems 4–5 (`all_k_exact_first_order_rate`, `inf_doubling_tends_to_two`) — Exact First-Order Rate & Limit 2:**
   For every $k \ge 10$ and $N \ge 1$, $\inf_{N \ge 1} r_k(2N)/r_k(N) \ge 2 - 2/k - O(\log k / k^2)$, matching the universal ceiling to the exact $2/k$ leading term and proving $\lim_{k\to\infty} \inf_{N\ge 1} r_k(2N)/r_k(N) = 2$.
4. **Theorem 6 (`small_k_sharp_all_N_bounds`) — Sharp All-$N$ Dual Certificates:**
   Unconditional bounds for every $N \ge 1$: $k \ge 6 \Rightarrow 17/11$, $k \ge 7 \Rightarrow 21/13$, $k \ge 8 \Rightarrow 5/3$, $k \ge 9 \Rightarrow 32/19$, $k \ge 10 \Rightarrow 19/11$, $k \ge 12 \Rightarrow 16/9$, $k \ge 16 \Rightarrow 11/6$, plus $15/8$ ($k \ge 20$), $25/13$ ($k \ge 32$), $57/29$ ($k \ge 64$), and $119/60$ ($k \ge 128$).


## Quickstart

Prerequisites: Lean `leanprover/lean4:v4.35.0` (`elan`) and Python `3.12+`.

```bash
python3 tasks.py setup
python3 tasks.py test
python3 tasks.py reproduce
python3 tasks.py audit
```

## Usage

### Common path (exact-arithmetic check)

```bash
python3 scripts/verify_suite1.py
```

### Full Lean + kernel + negative-control path

```bash
lake build
lake env lean VerifyAxioms.lean
lake env lean PalomarChallenge.lean
lake env leanchecker PalomarSolution
lake env leanchecker NonVacuity
python3 scripts/verify_suite1.py --check-lean
```

### Documented failure / negative-control path

Running Lean directly on any negative control in `Falsify/` must fail with a non-zero exit code (confirming the theorems cannot prove false ratios or unguarded $k=3$ hypotheses):

```bash
lake env lean Falsify/BadCeiling.lean       # expected: non-zero exit code (type error)
lake env lean Falsify/BadGap.lean           # expected: non-zero exit code (type error)
lake env lean Falsify/BadMonotonicity.lean  # expected: non-zero exit code (type error)
```


## Limitations

See [LIMITATIONS.md](LIMITATIONS.md) for the full epistemic, formalization, and verification boundaries. In particular, this work is **unrefereed**, prepared with AI assistance under human direction, and does **not** resolve Erdős Problem #142.

## Citation & Integrity

Cite via [CITATION.cff](CITATION.cff) · [GitHub Release `v1.0.0`](https://github.com/0thernes/erdos-142-uniform-doubling-k/releases/tag/v1.0.0). All tracked files are checksummed in [SHA256SUMS.txt](SHA256SUMS.txt) (`python3 tasks.py checksums`).
