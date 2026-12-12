You are an autonomous frontier-mathematics & exact-verification research engineer building a brand-new standalone public repository for `Foundation-0`:

- **Target Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5j-clifford-stabilizer-certs`
- **Target GitHub Repo (local init only — DO NOT push, DO NOT create remote, DO NOT call `gh`):** `Foundation-0/clifford-stabilizer-certs`
- **License:** MIT (`LICENSE` file with copyright `Foundation-0 Contributors`, 2026)

### Mission — Exact Clifford/Stabilizer Tableaux, Cyclotomic $\mathbb{Z}[\frac{1}{\sqrt{2}}, i]$ $T$-Gate Verification, Contextuality & Bell–Tsirelson Exact Certifier
Build an exact, zero-float, zero-external-dependency (`stdlib` Python `int`/`fractions.Fraction` + standalone C11 checked `__int128` / `uint64_t` bitpacked verifier & SIMD-accelerated tableau engine) certificate engine covering exact algebraic quantum computation, contextuality, and nonlocality:

1. **Exact Symplectic Clifford Group & Aaronson–Gottesman Stabilizer Tableaux over $\mathbb{F}_2$:**
   - Exact representation of $n$-qubit Pauli operators $(x, z, r) \in \mathbb{F}_2^n \times \mathbb{F}_2^n \times \mathbb{Z}_4$ with exact symplectic commutator $[P_1, P_2] = x_1 \cdot z_2 + z_1 \cdot x_2 \pmod 2$.
   - Exact symplectic group certificates for Clifford generators (`H`, `S`, `CNOT`, `CZ`, `SWAP`): certify $M^\top \Omega M \equiv \Omega \pmod 2$ on $\mathrm{Sp}(2n, \mathbb{F}_2)$, exact group orders ($|\mathrm{Sp}(2, \mathbb{F}_2)| = 6$, $|\mathrm{Sp}(4, \mathbb{F}_2)| = 720$, 1-qubit Clifford group $|C_1/U(1)| = 24$, 2-qubit $|C_2/U(1)| = 11{,}520$), and exact `H^2=I`, `S^4=I`, `(HS)^3 = e^{i\pi/4} I` phase-tracked Clifford relations!
   - Exact **multi-qubit stabilizer circuit certification** up to $n = 64$ qubits (GHZ states, 2D cluster/graph states, `[[5,1,3]]` five-qubit code encoder, `[[7,1,3]]` Steane encoder, `[[9,1,3]]` Shor code encoder, surface-code $d=3$ plaquette stabilizers): certify full pairwise commutativity, exact full rank $n$ over $\mathbb{F}_2$, exact projective measurement outcome probabilities (`0`, `1`, or exact `1/2`), and exact post-measurement stabilizer updates — plus negative controls (non-commuting pair, rank-deficient tableau, phase flip).
   - **High-Speed Bitpacked C11 Symplectic Tableau Engine:** implement bitpacked `uint64_t` (with AVX2/AVX-512F where available, guarded by runtime CPU feature check + forced scalar parity mode!) Clifford gate & stabilizer verification for $n = 64$ and $n = 256$ qubit circuits, benchmarking C11 vs Python and verifying **exact bit-for-bit parity**!

2. **Exact Cyclotomic Ring $\mathbb{Z}[\frac{1}{\sqrt{2}}, i]$ ($T$-Gate / Universal Clifford+$T$) Unitary & Amplitude Certifier:**
   - Exact algebraic ring arithmetic over $\mathbb{Z}[\omega] / \langle \omega^4 + 1 \rangle \otimes \mathbb{Z}[1/2]$ where $\omega = e^{i\pi/4}$ ($\omega^2 = i$, $\omega + \omega^{-1} = \sqrt{2}$, so every Clifford+$T$ gate entry is an exact tuple $(a + b\omega + c\omega^2 + d\omega^3) / 2^k$ with $a,b,c,d \in \mathbb{Z}$!).
   - Certify exact unitarity $U^\dagger U = I$ over $\mathbb{Z}[\omega][1/2]$ for `H`, `S`, `T`, `CNOT`, **`CCZ` / Toffoli** (explicit 7-$T$-gate exact decomposition certified to have **ZERO** error against the exact permutation matrix!), **Ross–Selinger / Clifford+$T$ synthesis witnesses**, and exact **Born-rule probabilities** $|\langle x | \psi \rangle|^2 \in \mathbb{Z}[\sqrt{2}][1/2]$ summing identically to `1`!
   - Certify exact **$T$-count / non-stabilizer witness** (showing $T |+\rangle$ is NOT stabilized by any non-identity Pauli with eigenvalue $\pm 1$, and exact stabilizer-rank / phase-polynomial witness).
   - Include sharp negative controls: drop 1 $T$-gate from Toffoli, flip $T \to T^\dagger$, corrupt one denominator exponent $k$, or alter one $\omega$-coefficient by `±1` — all rejected identically by Python and C11.

3. **Exact Contextuality Certificates (Mermin–Peres Magic Square & Mermin 3-Qubit GHZ Star):**
   - **Mermin–Peres Magic Square (2-qubit `3×3` Pauli observables):**
     - Certify every row and column of the `3×3` observable grid consists of mutually commuting 2-qubit Paulis,
     - Certify the exact algebraic product of all 3 rows is $+I$, the first two columns is $+I$, and the third column is **$-I$**,
     - Certify the exact **$\mathbb{F}_2$-linear Farkas / parity obstruction** showing that ANY noncontextual hidden-variable assignment $v \in \{\pm 1\}^9$ satisfies $\prod_{\text{rows}} \cdot \prod_{\text{cols}} = +1 \ne -1$ (so maximum classical satisfaction is `5/6`, whereas quantum mechanics achieves `6/6` state-independently!).
   - **Mermin 3-Qubit GHZ Paradox:**
     - Certify the 4 commuting 3-qubit Pauli strings $\{XXX, XYY, YXY, YYX\}$ stabilize $|GHZ_3\rangle = \frac{1}{\sqrt{2}}(|000\rangle + |111\rangle)$ with exact eigenvalues $(+1, -1, -1, -1)$ (product $-1$), whereas any local hidden-variable model satisfies $(x_1 x_2 x_3)(x_1 y_2 y_3)(y_1 x_2 y_3)(y_1 y_2 x_3) = (x_1 x_2 x_3 y_1 y_2 y_3)^2 = +1$ (classical bound `2` vs quantum exact `4` on the Mermin polynomial $M_3 = XXX - XYY - YXY - YYX$!).

4. **Exact Bell–CHSH Inequality & Sum-of-Squares (SOS) Tsirelson Bound $2\sqrt{2}$ Certificate:**
   - **Classical Local Polytope Bound:** certify all `16` deterministic strategies $(a_0, a_1, b_0, b_1) \in \{\pm 1\}^4$ satisfy $|S| = |a_0 b_0 + a_0 b_1 + a_1 b_0 - a_1 b_1| \le 2$, plus exact facet certificate.
   - **Exact Quantum Achievement ($S = 2\sqrt{2}$):** certify exact singlet/Bell state $|\Phi^+\rangle$ with Clifford+$T$ measurements in $\mathbb{Z}[\omega][1/2]$ achieves exact expectation $\langle S \rangle = 2\sqrt{2}$ (exact element `0 + 2\sqrt{2}` in $\mathbb{Q}(\sqrt{2})$!).
   - **Exact Algebraic Sum-of-Squares (SOS) Tsirelson Upper-Bound Certificate:** certify the exact operator identity in the free involutive algebra ($A_i^2 = B_j^2 = I$, $[A_i, B_j] = 0$):
     $$2\sqrt{2}\, I - (A_0 B_0 + A_0 B_1 + A_1 B_0 - A_1 B_1) = \frac{1}{\sqrt{2}} \left(A_0 - \frac{B_0 + B_1}{\sqrt{2}}\right)^2 + \frac{1}{\sqrt{2}} \left(A_1 - \frac{B_0 - B_1}{\sqrt{2}}\right)^2$$
     (cleared to exact $\mathbb{Z}[\sqrt{2}]$ polynomial identity $4\sqrt{2} I - 2 S = \sqrt{2}(A_0 - \frac{B_0+B_1}{\sqrt{2}})^2 + \dots$, i.e. exact identity $4\sqrt{2} - 2 S = \sum_k c_k R_k^\dagger R_k$ over $\mathbb{Z}[\sqrt{2}]$ with $c_k > 0$, ZERO floats!) AND prove the PR-box algebraic bound $S = 4$ strictly violates quantum realizability!

5. **Exact `binary64` Floating-Point Drift Contrast:**
   - Contrast naive `binary64` simulation of a repeated 100-step Clifford+$T$ sequence (showing cumulative unitarity/phase drift) against exact $\mathbb{Z}[\omega][1/2]$ arithmetic (`0` error identically).

### Strict Engineering, Verification & Hygiene Standards
- **Zero floats anywhere in verification logic** (only in the isolated non-verifying `binary64` drift contrast).
- **Zero shared verification code between Python and C11:**
  - `python/` (stdlib-only, `int`, `fractions.Fraction`, `math.gcd`; **0 bare `assert`** statements anywhere in runtime or verifier code — use explicit `if not ...: raise ValueError(...)`).
  - `c/` standalone C11 (`-std=c11 -O3 -Wall -Wextra -Werror` AND `-fsanitize=address,undefined -fno-omit-frame-pointer`) with checked `__int128` arithmetic + bitpacked `uint64_t` tableau engine (explicit overflow guards!), verifying the exact same serialized canonical certificate corpus independently and producing **byte-for-byte identical verification digest** (`SHA-256`).
- **4-mode Python parity:** run full verification under `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, and `python3 -I -O -B -W error` + both C11 builds (`-O3` and ASan/UBSan).
- **Adversarial Mutation & Boundary Audit:**
  - Dedicated mutation harness mutating both **certificate records** AND **source predicates/guards** across Python and C11, achieving **100% mutant kill rate** with `0` sanitizer errors.
- **Benchmarking:** measure median wall-clock speedup of standalone C11 `-O3` vs Python on both the full verification corpus AND the `64`/`256`-qubit Clifford tableau benchmark (3 runs after warmup) and verify peak RSS `< 250 MiB` (`OMP_NUM_THREADS=1 CUDA_VISIBLE_DEVICES=""`).
- **Repository Hygiene & Prose Style:**
  - Initialize clean git repo on branch `main`, write clean, grounded README (natural technical prose, NO hype/marketing fluff, NO internal sprint/track/wave IDs, NO absolute `[REDACTED_SECRET:unix_home_path]` paths anywhere in tracked files, `WEIGHTS=0`, exact Law-4 novelty tag: `N0` mathematics, `N1` engineering candidate for independent cross-language exact certification).
  - Generate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` passes 100%.
  - **DO NOT** run `gh`, **DO NOT** push, **DO NOT** touch any file outside `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5j-clifford-stabilizer-certs` except writing the final receipt.
- **Final Receipt:** Write a compact (`<= 30` lines) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W5J_CLIFFORD_CERTS_DEC11.md` containing: repo path, commit SHA, manifest SHA-256, exact theorem/record counts, verified mathematical highlights (including any self-corrections), 4-mode Python + C11 byte-for-byte digest, exact mutant kill counts, C11 speedup, peak RSS, and Law-4 novelty tag.
