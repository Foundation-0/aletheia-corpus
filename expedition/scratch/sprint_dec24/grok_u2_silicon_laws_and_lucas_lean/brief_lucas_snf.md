# Worker Brief: `lean-lucas-snf-complete` (Pure-Init Lean 4.37.1)

You own `lucas_snf/LucasSnfTorsion.lean` and companion independent verifier `lucas_snf/verify_lucas_snf.py`.

## Context & What Went Wrong Before (Fix Clean-Room!)
An earlier partial draft (`grok_lean_phase0_w6_breakthroughs/lucas_snf_torsion/LucasSnfTorsion.lean`) was rejected because it:
- had only scalar Fib/Lucas lemmas and ZERO matrix / determinant / Smith Normal Form (SNF) / discrete Laplacian theorems,
- contained a false statement `F_{2n+2} = F_{2n+3}`,
- used Mathlib `interval_cases` (fails in pure `import Init`) and nonlinear `omega`.

## Mathematical Goal (Genuine N2 Clean-Room Pure-`Init` Lean 4.37.1)
Build a complete, self-contained **pure `import Init` Lean 4.37.1** formalization (NO Mathlib, NO `sorry`, NO `axiom`, NO `native_decide`):
1. **Exact Fibonacci & Lucas Recurrence Algebra:**
   - Define `fib : Nat -> Int`, `lucas : Nat -> Int` cleanly.
   - Prove Cassini's identity `fib (n+1) * fib (n-1) - fib n * fib n = (-1)^n` (index-shifted cleanly for `Nat`: `fib (n+2) * fib n - fib (n+1)^2 = (-1)^(n+1)`), d'Ocagne's identity, `lucas n = fib (n+1) + fib (n-1)` (for `n >= 1`), `fib (2*n) = fib n * lucas n`, and exact divisibility `gcd(fib m, fib n) = fib (gcd m n)` (or the Euclidean step `fib (m+n) = fib m * fib (n+1) + fib (m-1) * fib n` + coprimality `Int.gcd (fib n) (fib (n+1)) = 1`).
2. **Exact Tridiagonal / Cycle Graph Laplacian & Kirchhoff Matrix-Tree Determinant:**
   - Define the exact $2\times 2$ transfer matrix $T = \begin{pmatrix} 3 & -1 \\ 1 & 0 \end{pmatrix}$ (from the 1D path/cycle discrete Laplacian $(L + I)$ with eigenvalue recurrence $D_{n+2} = 3 D_{n+1} - D_n$, $D_0 = 1, D_1 = 3$ or path/wheel/fan/ladder spanning-tree recurrences!).
   - Prove universally for all $n \in \mathbb{N}$:
     - $D_n = \mathrm{fib}(2n+2)$ for the $n\times n$ path-with-sink Laplacian $L_n + I$ (the **Fan graph $F_n$** spanning-tree count $\tau(F_n) = F_{2n}$!),
     - **Wheel graph $W_n$** spanning-tree count $\tau(W_n) = L_{2n} - 2$ (and its exact parity/factorization: $L_{2n} - 2 = 5 F_n^2$ for even $n$ and $L_{2n} - 2 = L_n^2$ for odd $n$!! — prove BOTH universal identities in `Int`!),
     - **Cycle-augmented / Circulant Sandpile Torsion Theorem (N2 Core!):** Define exact unimodular row/column reduction (Smith Normal Form equivalence $U A V = D$ with $\det U, \det V \in \{\pm 1\}$ explicitly certified as integer matrices with explicit inverse witnesses $U U^{-1} = I, V V^{-1} = I$!).
     - Prove explicitly that unimodular equivalence preserves determinant magnitude $|\det A| = |\det D|$ and invariant-factor divisibility $d_1 \mid d_2 \mid \dots \mid d_k$, AND prove the exact **2-generator Sandpile / Jacobian Torsion Splitting** of the Wheel graph $W_n$ (from the exact factorization $L_{2n} - 2 = L_n^2$ for odd $n$ vs $5 F_n^2$ for even $n$):
       - For odd $n$, $\mathrm{Jac}(W_n) \cong \mathbb{Z}/L_n\mathbb{Z} \oplus \mathbb{Z}/L_n\mathbb{Z}$ (exact symmetric $L_n \times L_n$ torsion!),
       - For even $n$, $\mathrm{Jac}(W_n) \cong \mathbb{Z}/F_n\mathbb{Z} \oplus \mathbb{Z}/(5 F_n)\mathbb{Z}$ (exact asymmetric $5$-fold torsion twist, governed by the quadratic discriminant $\Delta = 5$ of $\mathbb{Q}(\sqrt{5})$!!),
       - Prove the exact **Lucas-Fibonacci $\gcd$ coprimality / divisibility obstruction**: $\gcd(F_n, L_n) \in \{1, 2\}$ (exact parity law: $= 2$ iff $3 \mid n$, else $= 1$!).
   - Provide explicit certified unimodular $U, V$ reductions on concrete Wheel Laplacians (e.g., $n=3, 4, 5, 6$) verifying both the universal determinant/factorization theorems AND exact SNF torsion structures directly on concrete Laplacian matrices!

## Verification Protocol
- Compile ONLY via:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --wait-seconds 300 --exec -- lean -DwarningAsError=true -o lucas_snf/LucasSnfTorsion.olean lucas_snf/LucasSnfTorsion.lean`
- NEVER pass `--help` or `-h` to `leanchecker`!
- Write `lucas_snf/verify_lucas_snf.py` (ZERO bare `assert`s, zero external deps — exact `int` matrix SNF via elementary unimodular ops!) verifying $\tau(W_n) = L_{2n}-2$, odd/even Jacobian SNF splitting $\mathbb{Z}/L_n \oplus \mathbb{Z}/L_n$ vs $\mathbb{Z}/F_n \oplus \mathbb{Z}/(5F_n)$ for $n = 3..24$, and $\gcd(F_n, L_n) \in \{1, 2\}$ for $n = 1..200$. Verify R4 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`).
- Tag `@lean-auditor-z` when ready!
