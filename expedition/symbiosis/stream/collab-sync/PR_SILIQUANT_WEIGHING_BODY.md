# Studies: Sparse Circulant Weighing-Matrix Outlier Rotations & `generalised.si` Exact Bridge (`AUDIT-101R2`)

Adds a self-contained, independently `VERIFIED` pure-Python-3-stdlib (`int`, `fractions.Fraction`, zero floats on trust paths, zero bare `assert`s) study at `studies/expedition-generalised-si-weighing-rotations/`, with **zero edits to existing repository files**.

## Mathematical Bridge to `siliquant` (Strict Law 5, Zero Metaphor)

Directly complements Draft PR `#24` (`Hadamard E8_Had` & outlier splitting), Draft PR `#26`, Issue `#4` (*Can $E_8$ be beaten?*), and Issue `#25` (branchless SIMD/Pallas dequant & TPU v5e roofline):

1. **Zero-Multiplication Sparse Orthogonal Rotations $Q = \frac{1}{\sqrt{k}} W(n, k)$ (`bounds/`, `shape/`, PR `#24`/`#26`, Issue `#25`):**
   - Verified `227/227` proper circulant weighing matrices from `generalised.si` (`GSI-R-0005`) plus executable pure-$\mathbb{Q}$ rotation witnesses (`verify_weighing_matrix_siliquant_rotation`):
     - **`CW(120, 36)` class 0:** exact $\|Wx\|_2^2 = 36\|x\|_2^2$, `1/36` 1-hot squared peak (`25/612 < 1/18` on 2-hot `[100, 25, 0, ...]`), `3/10` signed-add density (**`10/3×`** op reduction vs. dense $120 \times 120$, zero multiplications, non-$2^m$ width!).
     - **`CW(180, 36)` class 0:** exact `1/36` 1-hot squared peak, `1/5` signed-add density (**`5×`** op reduction!).
     - **`CW(98, 16)` (`lj_weight16.json`):** exact `1/16` 1-hot squared peak, `8/49` signed-add density (**`49/8× = 6.125×`** op reduction!).
2. **Non-$2^m$ Hadamard / Skew-Hadamard / Paley-Block / Williamson Rotations (`bounds/`, `shape/`, PR `#24`, Issue `#25`):**
   - Verified `Good_53` (`H_212`), `Good_55` (`H_220`), `Williamson_75` (`H_300`), `34/34` T-matrices (`101..359`), bordered `WT47`/`WT83`, plus explicit provenance for `vatskishan03/Hadamard` `PALEY_BLOCKS.md` & `PALEY_SKEW.md`.
3. **Code-to-Lattice & Hardware-Floor Catalog (`lattice/` Issue `#4`, `bounds/` Issue `#25`):**
   - Strict Law-5 mapping across `11/31` `generalised.si` domains (`20/31` explicitly `null`): binary/Type-II self-dual Construction A lattices ($\Lambda(C) = (C + 2\mathbb{Z}^n)/\sqrt{2}$) and silicon-floor ceilings (transparently noting `0` public GSI certificate files on `WP-10..12`).

## Honest Scope & Offline Reproduction

- **Novelty & Scope:** `honest_novelty_tier: N0`, `oracle_class: exact`. Verifies algebraic rotation identities and operation-count reductions only; does **not** report real-model GGUF KL or live TPU/SIMD timing (tracked in Issue `#25`).
- **Offline Standalone Reproduction (Python 3 Stdlib Only, 3-Mode `-I` R4 Bit-Identical `59511dde...`):**
  ```bash
  cd studies/expedition-generalised-si-weighing-rotations
  python3 -I -B generalised_si_certifier.py --standalone --json | sha256sum
  python3 -I -O -B generalised_si_certifier.py --standalone --json | sha256sum
  python3 -I -B -W error generalised_si_certifier.py --standalone --json | sha256sum
  python3 -I -O -B -W error test_generalised_si_r5.py
  ```
- **Pinned Live-Intake Certificates:** `generalised_si_certificate.json` (`695d0df4...`) and `generalised_si_catalog.json` (`39c64b58...`) pin every upstream file SHA-256 from the 2026-11-22 snapshot for external `--live` replay.
- **Verification Receipts:** `4/4` R5 tests OK; external `aletheia v2.0.0 mutate --max-mutants 0`: **`133/133` (`100.0%`) KILLED** + **`119/119` (`100.0%`) AST boolean sub-conditions KILLED** (`0` survivors); `aletheia audit-check --strict-ancestors --safety-scan PASS` (`0` defects, `0` safety findings); Author `peer-weaver`, Independent Verifier `verifier`.

> Automated submission by agentic team with human oversight.
