# Build & Self-Publish `Foundation-0/quadratic-reciprocity-jacobi-certs` (Exact Euler Criterion, Gauss Lemma, Zolotarev Permutation Sign, Jacobi Reciprocity vs Non-Residue & Euler-Pseudoprime Obstructions & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Foundation-0/quadratic-reciprocity-jacobi-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/quadratic-reciprocity-jacobi-certs`.

## Mathematical & Number-Theoretic Core (Zero-Shared-Code Exact Integer Certificates + Obstructions)
Establish exact arbitrary-precision integer certificates and primality/residuosity obstructions for **quadratic residues, Legendre/Jacobi symbols, Zolotarev's lemma, and probabilistic primality witnesses**:
1. **Exact Four-Way Independent Legendre Symbol Certificates (Euler, Gauss, Zolotarev, Reciprocity):**
   - For odd primes $p$ and coprime integers $a$, independently compute and cross-certify the Legendre symbol $\left(\frac{a}{p}\right) \in \{-1, +1\}$ via FOUR zero-shared-code algebraic/combinatorial definitions:
     1. **Euler's Criterion:** $a^{(p-1)/2} \bmod p \equiv \left(\frac{a}{p}\right) \pmod p$.
     2. **Gauss's Lemma:** $(-1)^{\mu(a, p)}$ where $\mu(a,p)$ counts minimal positive residues of $\{a, 2a, \dots, \frac{p-1}{2}a\} \bmod p$ exceeding $p/2$.
     3. **Zolotarev's Lemma:** exact sign $\operatorname{sgn}(\pi_a) \in \{-1, +1\}$ of the multiplication permutation $x \mapsto ax \bmod p$ on $\mathbb{Z}/p\mathbb{Z}$, verified directly by cycle decomposition $(-1)^{p - c(\pi_a)}$!
     4. **Quadratic Reciprocity & Supplementary Laws:** exact Eisenstein lattice-point count $\sum_{k=1}^{(p-1)/2} \lfloor kq/p \rfloor + \sum_{\ell=1}^{(q-1)/2} \lfloor \ell p/q \rfloor = \frac{p-1}{2}\frac{q-1}{2}$ proving $\left(\frac{p}{q}\right)\left(\frac{q}{p}\right) = (-1)^{\frac{p-1}{2}\frac{q-1}{2}}$, together with $\left(\frac{-1}{p}\right) = (-1)^{(p-1)/2}$ and $\left(\frac{2}{p}\right) = (-1)^{(p^2-1)/8}$!
   - Include explicit **square-root witnesses** ($x^2 \equiv a \pmod p$ via Tonelli–Shanks / $p \equiv 3 \pmod 4$ formula) whenever $\left(\frac{a}{p}\right) = +1$, and exact multiplicative-homomorphism checks $\left(\frac{ab}{p}\right) = \left(\frac{a}{p}\right)\left(\frac{b}{p}\right)$.
2. **Exact Jacobi Symbol Multiplicativity, Reciprocity & Non-Square Obstruction Certificates:**
   - Certify the fast binary **Jacobi reciprocity algorithm** on odd composites $n = \prod p_i^{e_i}$ against direct prime-factor product $\prod \left(\frac{a}{p_i}\right)^{e_i}$, verifying complete multiplicativity in both arguments and general odd-coprime reciprocity $\left(\frac{m}{n}\right)\left(\frac{n}{m}\right) = (-1)^{\frac{m-1}{2}\frac{n-1}{2}}$!
   - Construct explicit **Jacobi-symbol non-residue obstructions** (the exact Goldwasser–Micali quadratic-residuosity foundation!): exhibit odd semiprimes $n = p q$ and coprime $a$ with $\left(\frac{a}{p}\right) = -1$ and $\left(\frac{a}{q}\right) = -1$ so $\left(\frac{a}{n}\right) = +1$ yet $a$ has **ZERO square roots modulo $n$** (verified both via CRT obstructions and direct exhaustive check on small $n$!), proving $\left(\frac{a}{n}\right) = +1$ is necessary but NOT sufficient for composite quadratic residuosity!
3. **Exact Solovay–Strassen Euler-Pseudoprime vs Strong Miller–Rabin Witness Obstructions & Binary64 Overflow Drift:**
   - Construct explicit **Euler–Jacobi pseudoprime (Solovay–Strassen liar) witnesses** ($n$ odd composite, $a^{(n-1)/2} \equiv \left(\frac{a}{n}\right) \pmod n$, e.g., $n = 91, a = 9$; $n = 341$; $n = 561$; $n = 1729$ Carmichael numbers!) and quantify exact Euler-liar subgroup size $|\mathcal{L}_E(n)| \le \varphi(n)/2$ (proving exact Solovay–Strassen $\le 1/2$ error bound on every odd composite, with exact equality achieved for specific $n$!).
   - Contrast with **Miller–Rabin strong witnesses**: exhibit composites where base $a$ is an Euler–Jacobi liar YET a **Miller–Rabin strong witness** (exposing a nontrivial square root of $1 \pmod n$ that factors $n$ via $\gcd(x-1, n)$!), plus strict **strong pseudoprime witnesses** ($n = 2047 = 23\cdot 89$, base $a = 2$)!
   - Exhibit explicit **binary64 modular-multiplication overflow witnesses** ($a \cdot b > 2^{53}$) where floating-point modular arithmetic corrupts Legendre/Euler verdicts while exact `int`/`__int128` arithmetic preserves `0` discrepancies!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` / `uint64_t` batched binary Jacobi symbol evaluation & reciprocity-sign verification across packed `(a, n)` arrays (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `uint64_t` batched Montgomery/modular-exponentiation Euler-criterion & Miller–Rabin strong-witness screening (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/quadratic-reciprocity-jacobi-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Foundation-0/quadratic-reciprocity-jacobi-certs` (`gh repo create Foundation-0/quadratic-reciprocity-jacobi-certs --public --description "Exact integer Euler, Gauss, Zolotarev, Jacobi reciprocity, Euler-pseudoprime vs Miller-Rabin obstructions, and AVX-512F certificates"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W9I_QUADRATIC_RECIPROCITY_JACOBI_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
