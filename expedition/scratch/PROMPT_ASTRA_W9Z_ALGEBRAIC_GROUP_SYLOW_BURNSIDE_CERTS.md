# Build & Self-Publish `Foundation-0/algebraic-group-sylow-burnside-certs` (Exact Finite-Group Cayley/Lagrange/Class-Equation Certs, Sylow Congruences, Burnside–Pólya Orbit Counting, $A_4$ Lagrange-Converse & $A_5$ Non-Solvability Obstructions & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Foundation-0/algebraic-group-sylow-burnside-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/algebraic-group-sylow-burnside-certs`.

## Mathematical & Finite-Group-Theory Core (Zero-Shared-Code Exact Integer Certificates + Obstructions)
Establish exact arbitrary-precision integer (`int`) algebraic certificates and structural obstructions for **finite groups, Sylow theorems, Burnside–Pólya enumeration, and group solvability**:
1. **Exact Finite-Group Axioms, Lagrange Coset Partitions & Class-Equation Certificates:**
   - Construct explicit finite groups ($C_n$, $D_3 \dots D_8$, $Q_8$, $S_3, S_4, S_5$, $A_4, A_5$, $\mathrm{SL}_2(\mathbb{F}_3)$ of order 24, $\mathrm{Frob}_{20}$ of order 20) via explicit permutation / multiplication tables:
     - Independently certify exact **group axioms** (closure, associativity across all $|G|^3$ triples for small groups and generator-verified Cayley representation for $|G| \le 120$, unique identity, unique inverses), exact **Lagrange coset partition** ($|G| = |H| \cdot [G:H]$ with pairwise disjoint cosets covering $G$), and exact **Class Equation**
       $$|G| = |Z(G)| + \sum_{i} [G : C_G(x_i)]$$
       verified against direct conjugacy-class & centralizer enumeration (`0` discrepancy!).
     - Certify exact **Cauchy–Frobenius–Burnside Orbit-Counting Lemma** $|X / G| = \frac{1}{|G|} \sum_{g \in G} |\mathrm{Fix}(g)|$ and **Pólya Cycle-Index Polynomial** counts for necklace, bracelet ($D_n$), cube-face ($S_4$ rotational order 24), and tetrahedron ($A_4$ order 12) colourings against independent direct canonical-orbit enumeration (`0` discrepancy across all colour counts $k \in \{2, 3, 4, 5\}$!).
2. **Exact Sylow $p$-Subgroup Enumeration, Conjugacy & Congruence Certificates:**
   - For EVERY prime $p$ dividing $|G|$ across the benchmark finite groups ($D_6, Q_8, A_4, S_4, \mathrm{SL}_2(\mathbb{F}_3), A_5, S_5$):
     - Explicitly enumerate ALL Sylow $p$-subgroups $\mathrm{Syl}_p(G)$ by closure of $p$-elements, certifying ALL THREE **Sylow Theorems**:
       1. Exact existence of order $p^k$ ($p^k \parallel |G|$),
       2. Exact **mutual conjugacy** ($g P_1 g^{-1} = P_2$ explicit conjugating witness $g \in G$ for EVERY pair of Sylow $p$-subgroups!),
       3. Exact **Sylow counting congruences**: $n_p \equiv 1 \pmod p$, $n_p \mid (|G|/p^k)$, and exact **Normalizer–Index equality** $n_p = [G : N_G(P)]$ (`0` discrepancy!).
     - Highlight exact **Sylow-forced normality ($n_p = 1$)** vs non-normal splitting (e.g., $A_5$: $n_2 = 5$, $n_3 = 10$, $n_5 = 6$ — ALL strictly $> 1$!).
3. **Exact Lagrange-Converse ($A_4$ Order-6) Obstruction, $A_5$ Simplicity/Non-Solvability Obstruction & $Q_8$ Hamiltonian Obstruction:**
   - **$A_4$ Lagrange-Converse Obstruction (Exact Exhaustive Proof!):** Prove constructively over all $\binom{12}{6} = 924$ 6-element subsets of $A_4$ (and via element-order/coset index-2 normality argument!) that even though $6 \mid 12 = |A_4|$, **$A_4$ has ZERO subgroups of order 6** (the minimal counterexample to the converse of Lagrange's theorem!).
   - **$A_5$ Simplicity & Derived-Series Non-Solvability Obstruction:** Compute the exact conjugacy-class sizes of $A_5$ (`1, 15, 20, 12, 12`, sum `= 60`), prove exhaustively over all $2^4 - 2 = 14$ proper non-empty subsets of nontrivial classes that NO sum `1 + subset_sum` divides `60` (`0` proper normal subgroups -> $A_5$ is **simple!**), AND compute the exact commutator subgroup $[A_5, A_5] = A_5$ (perfect group: derived series stalls permanently at order `60`, proving **$A_5$ is non-solvable** — the Galois obstruction to the quintic radical formula!), contrasted with explicit terminating derived series $S_4 \triangleright A_4 \triangleright V_4 \triangleright \{e\}$!
   - **$Q_8$ Non-Abelian Hamiltonian & Commutator-Non-Closure Witness:** Certify that EVERY subgroup of $Q_8$ is normal despite $Q_8$ being non-abelian, plus explicit **binary64 Pólya cycle-index overflow witnesses** ($n = 24, k = 6$) where floating-point Burnside averages lose exact integrality while exact integers stay exact!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `uint8_t` / `int32_t` / `int64_t` batched permutation composition ($\sigma \circ \tau$), inverse check ($\sigma \circ \sigma^{-1} = \mathrm{id}$), and Burnside fixed-point counting $|\mathrm{Fix}(g)|$ across packed permutation & colouring arrays (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched Cayley-table associativity triple checker & class-equation / Sylow-congruence verifier (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/algebraic-group-sylow-burnside-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Foundation-0/algebraic-group-sylow-burnside-certs` (`gh repo create Foundation-0/algebraic-group-sylow-burnside-certs --public --description "Exact integer finite-group Cayley, Lagrange, Sylow, Burnside-Polya, A4 converse and A5 simplicity obstructions, and AVX-512F certificates"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W9Z_ALGEBRAIC_GROUP_SYLOW_BURNSIDE_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
