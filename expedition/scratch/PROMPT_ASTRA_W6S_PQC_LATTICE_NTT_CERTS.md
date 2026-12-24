# Brand-New Public Repository Task: `Foundation-0/pqc-lattice-ntt-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w6s-pqc-lattice-ntt-certs`
(target GitHub repo: `Foundation-0/pqc-lattice-ntt-certs`, license: **MIT**).

## Scientific & Engineering Objective
Build an exact-integer/modular (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **post-quantum lattice-based cryptography arithmetic: negacyclic Number Theoretic Transforms (NTT) over $\mathbb{Z}_q[X]/(X^n + 1)$ (`ML-KEM` $q=3329$ & `ML-DSA` $q=8380417$), exact Montgomery/Barrett modular reduction, LWE decryption noise-margin guarantees & failure obstructions, and SIS short-solution certificates**:
1. **Exact-$\mathbb{Z}_q$ Negacyclic NTT, Primitive-Root & Convolution Isomorphism Certificates:**
   - Certify exact primitive $2n$-th / $n$-th roots of unity:
     1. **`ML-KEM` ring** $\mathbb{Z}_{3329}[X]/(X^{256}+1)$ with $\zeta = 17$ ($\zeta^{128} \equiv -1 \pmod{3329}$, $\zeta^{256} \equiv 1$, degree-2 incomplete NTT base-multiplication into 128 quadratic factors $X^2 - \zeta^{2\operatorname{br}(i)+1}$!),
     2. **`ML-DSA` ring** $\mathbb{Z}_{8380417}[X]/(X^{256}+1)$ with $\zeta = 1753$ ($\zeta^{256} \equiv -1 \pmod{8380417}$, complete splitting into 256 linear factors!).
   - Certify exact isomorphism $\operatorname{INTT}(\operatorname{NTT}(a) \odot \operatorname{NTT}(b)) \equiv a(X) b(X) \pmod{X^{256}+1, q}$ against naive schoolbook negacyclic polynomial multiplication (`0` coefficient error across all 256 coefficients!) AND exact **Montgomery & Barrett reduction identities** over every boundary input (including worst-case signed `int16`/`int32` range bounds with zero overflow!).
2. **Exact-$\mathbb{Z}$ Module-LWE / Ring-LWE Decryption Noise-Margin & Failure Obstruction Certificates:**
   - Certify exact algebraic decryption condition for Ring-LWE / Module-LWE encryption $(u, v) = (A^\top r + e_1, t^\top r + e_2 + \lfloor q/2 \rceil m)$: exact noise polynomial $\Delta = v - s^\top u - \lfloor q/2 \rceil m = e^\top r - s^\top e_1 + e_2 \pmod q$, certifying **guaranteed 100%-exact bit recovery** whenever $\|\Delta\|_\infty < q/4$!
   - Construct explicit **decryption-failure obstruction witnesses** where $\|\Delta\|_\infty \ge q/4$ flips specific message bits (and exact **SIS / Module-SIS verification** $A z \equiv 0 \pmod q$ with $\|z\|_\infty \le \beta$ vs forged norm-violating or nonzero-syndrome witnesses!).
3. **Floating-Point Failure Contrasts (Float64 FFT Corruption of Exact Modular Polynomial Products):**
   - Demonstrate explicit large-coefficient polynomial products in $\mathbb{Z}_{8380417}[X]/(X^{256}+1)$ (max product coefficient $\approx 256 \cdot q^2 \approx 1.8 \times 10^{16} > 2^{53}$!) where `binary64` FFT-based convolution silently corrupts modular residues (`nonzero` coefficient errors mod `8380417`!), while exact-$\mathbb{Z}$ NTT recovers `256/256` coefficients with zero error!
4. **Bit-Exact C11/SIMD `q=3329` & `q=8380417` Negacyclic NTT + Basemul Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement exact signed-integer Cooley–Tukey forward NTT, Gentleman–Sande inverse NTT, and degree-2 / pointwise negacyclic multiplication kernels for `q=3329` (`int16`/`int32`) and `q=8380417` (`int32`/`int64`) in C11 (`-O3 -std=c11 -Wall -Wextra -Werror`) with runtime/compile-time ISA paths (`Scalar`, `AVX2`, `AVX-512F`).
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int` schoolbook & NTT oracles across diverse polynomial batches (including non-SIMD-multiple batch counts and worst-case extremal coefficients), and benchmark throughput (`Mpoly/s` / `ns/NTT`, speedup vs Python & scalar C11) plus peak RSS.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction` — zero external crypto/NumPy libraries required) + independent C11 verifier/kernel.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses (non-primitive fake root of unity, wrong NTT twiddle factor, LWE decryption-failure noise exceeding $q/4$, SIS norm-bound violation, invalid Montgomery range overflow).
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (MIT 2026), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, ML-KEM/ML-DSA NTT, LWE/SIS, float64-FFT corruption highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6S_PQC_LATTICE_NTT_CERTS_DEC11.md`
