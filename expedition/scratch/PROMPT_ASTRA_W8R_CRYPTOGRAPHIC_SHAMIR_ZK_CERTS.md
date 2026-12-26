# Build & Self-Publish `Foundation-0/cryptographic-shamir-zk-certs` (Exact $\mathbb{F}_p$ Shamir Threshold Secrecy, BGW MPC Homomorphism, Schnorr 2-Special Soundness & Nonce-Reuse Obstruction + AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Foundation-0/cryptographic-shamir-zk-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/cryptographic-shamir-zk-certs`.

## Mathematical & Cryptographic Core (Zero-Shared-Code Exact Prime-Field $\mathbb{F}_p$ Certificates + Attack Obstructions)
Establish exact finite-field $\mathbb{F}_p$ algebraic certificates and formal cryptographic failure obstructions for **threshold secret sharing and $\Sigma$-protocol zero-knowledge proofs**:
1. **Exact $(t, n)$-Threshold Shamir Reconstruction & Information-Theoretic $(t-1)$-Secrecy Certificates:**
   - Over exact prime fields $\mathbb{F}_p$ (both small exhaustive-secrecy primes e.g. $p = 17, 257$ and 61-bit/31-bit production primes e.g. $p = 2^{31}-1$):
     - Certify exact Lagrange interpolation reconstruction $f(0) = \sum_{i=1}^t y_i \ell_i(0) \bmod p$ across ALL $\binom{n}{t}$ subsets of $t$ shares (`0` residual!), exact Lagrange Kronecker delta $\ell_i(x_j) \equiv \delta_{ij} \pmod p$, and partition of unity $\sum_{i=1}^t \ell_i(0) \equiv 1 \pmod p$!
     - Certify exact **information-theoretic $(t-1)$-secrecy**: given ANY $t-1$ shares, prove exhaustively over small primes (and algebraically via Vandermonde invertibility over large primes!) that EVERY candidate secret $s' \in \mathbb{F}_p$ yields a unique degree-$(t-1)$ polynomial consistent with the $t-1$ shares (exact uniform distribution over all $p$ secrets!).
2. **Exact BGW Additive/Multiplicative Homomorphism & Degree-Overflow / Duplicate-$x$ Obstructions:**
   - Certify exact **additive homomorphism** ($\text{Share}(a) + \text{Share}(b) = \text{Share}(a + b)$ at degree $t - 1$) and **multiplicative degree-doubling** ($\text{Share}(a) \cdot \text{Share}(b)$ reconstructs $a b$ uniquely from any $2t - 1$ shares whenever $2t - 1 \le n$!), alongside exact **degree-overflow obstruction** (reconstructing a product share from only $t$ shares yields an explicit wrong secret when $t \ge 2$!) and **duplicate-$x$ Vandermonde-singularity / tampered-share detection** witnesses!
3. **Exact Schnorr $\Sigma$-Protocol Completeness, 2-Special Soundness Extraction & Nonce-Reuse Key-Recovery Obstruction:**
   - Over exact multiplicative prime-order subgroups $G \subset \mathbb{F}_p^*$ of prime order $q \mid (p - 1)$ with generator $g$:
     - Certify exact **completeness** ($g^z \equiv a \cdot h^e \pmod p$ for $a = g^k, h = g^x, z = k + e x \bmod q$),
     - Certify exact **honest-verifier zero-knowledge simulator** indistinguishability (simulated $(g^z h^{-e}, e, z)$ passes the exact verification equation identically!),
     - Certify exact **2-special soundness witness extraction**: from any two accepting transcripts $(a, e_1, z_1)$ and $(a, e_2, z_2)$ with $e_1 \not\equiv e_2 \pmod q$, recover exact secret $x \equiv (z_1 - z_2)(e_1 - e_2)^{-1} \pmod q$ and certify $g^x \equiv h \pmod p$ (`0` residual!),
     - Construct explicit **nonce-reuse private-key leak obstructions** (reusing nonce $k$ across two distinct challenges/messages leaks the exact secret signing key $x$ in one modular division!) and **zero-challenge / malleable-transcript forgery obstructions**!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact modular (`p = 2147483647 = 2^31 - 1` Mersenne prime!) batched Horner polynomial share generation $f(x_j) \bmod p$ & Lagrange inner-product reconstruction (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact modular batched Vandermonde-consistency & BGW additive/multiplicative share verification (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/cryptographic-shamir-zk-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Foundation-0/cryptographic-shamir-zk-certs` (`gh repo create Foundation-0/cryptographic-shamir-zk-certs --public --description "Exact prime-field, Shamir threshold secrecy, BGW homomorphism, Schnorr 2-special soundness, and AVX-512F certificates"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W8R_CRYPTOGRAPHIC_SHAMIR_ZK_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
