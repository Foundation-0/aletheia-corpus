# Build & Self-Publish `Foundation-0/boolean-sat-cdcl-resolution-certs` (Exact Resolution/RUP Proof Certification, 2-SAT Implication-SCC Duality, Horn-SAT Completeness, Pigeonhole $\mathrm{PHP}_n^{n+1}$ Refutations & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Foundation-0/boolean-sat-cdcl-resolution-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/boolean-sat-cdcl-resolution-certs`.

## Mathematical & Formal-Verification Core (Zero-Shared-Code Exact Combinatorial SAT/UNSAT Certificates + Obstructions)
Establish exact, independently checkable certificates and formal obstructions for **propositional satisfiability (SAT), resolution/RUP/DRAT refutations, 2-SAT, and Horn-SAT**:
1. **Exact Propositional Resolution & RUP (Reverse Unit Propagation) UNSAT Proof Certification:**
   - Certify explicit **resolution refutation DAGs** (every derived clause $C = (C_1 \setminus \{\ell\}) \cup (C_2 \setminus \{\bar{\ell}\})$ checked with exact unique pivot $\ell$, terminating at the empty clause $\bot$!) AND explicit **RUP / DRAT clausal proofs** (each added clause $C$ certified by unit-propagating $\neg C$ to a conflict clause $\bot$!) on:
     - **Pigeonhole Principle $\mathrm{PHP}_n^{n+1}$** for $n = 1, 2, 3, 4$ (explicit complete resolution & RUP refutations certifying UNSAT with exact clause/step counts AND exact verification that every partial assignment of $n$ pigeons succeeds while $(n+1)$-pigeon instances are UNSAT!),
     - **Tseitin parity formulas** on odd-charge cycles & complete graphs $K_4, K_5$ (exact algebraic $\mathbb{F}_2$ sum-of-charges $= 1 \neq 0$ parity obstruction + explicit RUP refutation!),
     - **3-XOR / random-like small unsatisfiable 3-CNFs** and **forged-proof rejection tests** (missing pivot, dual-pivot tautology bug, invalid RUP clause that does NOT unit-propagate to conflict!).
2. **Exact 2-SAT Implication-Graph SCC Dichotomy Theorem:**
   - For arbitrary 2-CNF formulas, construct the directed implication graph $G_I$ ($\ell_1 \lor \ell_2 \iff \bar{\ell}_1 \to \ell_2 \land \bar{\ell}_2 \to \ell_1$) and certify the exact **Aspvall–Plass–Tarjan dichotomy**:
     - Either a **certified satisfying truth assignment** (verified on 100% of clauses!),
     - OR an **explicit UNSAT odd-cycle certificate**: a variable $x$ together with two explicit directed implication paths $x \leadsto \bar{x}$ and $\bar{x} \leadsto x$ in $G_I$ (certifying UNSAT in linear time with `0` backtracking!).
   - Certify exact **2-SAT-vs-3-SAT dichotomy obstruction**: exhibit minimal 3-CNF formulas that are pairwise 2-consistent yet globally UNSAT (proving pairwise implication graphs cannot decide 3-SAT!).
3. **Exact Horn-SAT Unit-Propagation Completeness & Unique Minimal-Model Theorem:**
   - Certify that every satisfiable Horn-CNF formula has a **unique componentwise-minimal satisfying model** $M^*$ (verified exhaustively against ALL satisfying assignments on small/medium instances: $M^* \le M$ for every model $M$!), AND every unsatisfiable Horn-CNF is refuted purely by monotone unit propagation (`0` branching!).
   - Construct an explicit **non-Horn counterexample** (a single 2-positive clause $x_1 \lor x_2$) having **two incomparable minimal models** $(1, 0)$ and $(0, 1)$, proving uniqueness of minimal models fails outside Horn-SAT!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact bit-packed 64-variable (`uint64_t` pos/neg literal bitmasks!) batched clause evaluation, clause-subsumption checking, and resolution-pivot conflict detection (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact bit-packed batched unit-propagation / RUP step checking across clause databases (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/boolean-sat-cdcl-resolution-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Foundation-0/boolean-sat-cdcl-resolution-certs` (`gh repo create Foundation-0/boolean-sat-cdcl-resolution-certs --public --description "Exact resolution/RUP refutation, PHP/Tseitin, 2-SAT SCC dichotomy, Horn minimal-model, and AVX-512F SAT certificates"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W9C_BOOLEAN_SAT_CDCL_RESOLUTION_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
