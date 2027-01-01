# Worker Brief: `relalg-nor-miner` (SOP-28 Orthogonal Strike: Finite NOR + Composition Relation-Algebra Rigidity)

You own `relalg_nor/` in Swarm AC (`grok-phase0-wave7b-i1-relalg-and-pde-pillars`).
Write ONLY exact zero-dependency Python (`int`, bitmasks, ZERO bare `assert`s).

## Mathematical Inspiration & Research Target
A striking recent algebraic-logic characterization shows that large-cardinal rank-into-rank `I_1` is equivalent to a nonidentity map `J` on binary relations generated from membership `E`, its transpose `E^T`, and singleton diagonals using ONLY **entrywise NOR** and **relational composition** (`;`, Boolean matrix multiplication), preserving NOR and `;` and fixing `E`.
Now ask the **finite & structural algebraic-combinatorics question**:
1. On finite transitive pairing-like directed graphs / finite sets $D_n$ (e.g., hereditarily finite ranks $V_0, V_1, V_2, V_3$, finite transitive sets, finite partial orders, and tournament/Cayley digraphs of size $n \le 12$):
   - Generate the exact **finite relation algebra** $\mathcal{A}(E)$ closed under ONLY **entrywise NOR** (`~(R | S)`) and **Boolean matrix multiplication** (`R ; S`) from $\{E\}$ alone, from $\{E, E^T\}$, and from $\{E, E^T, \{\Delta_{\{x\}}\}\}$.
   - Compute exact **subalgebra sizes, atom counts, identity-definability thresholds** (when is the diagonal identity matrix $I$ generated purely by NOR and `;` WITHOUT adding $I$ as a generator?!), and **transpose-definability**!
   - Search exhaustively for **non-identity endomorphisms** $J : \mathcal{A}(E) \to \mathrm{Rel}(A)$ that preserve ONLY NOR and `;` and fix $E$!
   - **Hunt genuine `N2` structural rigidity laws:**
     - Precisely characterize which finite digraphs $(A, E)$ have **ZERO non-identity NOR+`;` endomorphisms fixing $E$** vs which admit non-trivial ones (is rigidity governed by extensionality + well-foundedness, or is there an exact finite graph-theoretic `iff` condition in terms of twin vertices, 2-step neighborhoods, or relational automorphism group vs NOR+`;` endomorphism monoid?!).
     - Test exact **identity emergence**: on what minimal digraphs does `NOR` + `;` alone (from $E$ and $E^T$, with ZERO singleton diagonals!) force $I \in \langle E, E^T \rangle_{\mathrm{NOR}, ;}$?! Mine minimal counterexamples where $I$ is NOT generated vs where $I$ IS generated, and formulate the exact `iff` criterion!

## Deliverables
- `relalg_nor/mine_relalg_nor_rigidity.py` (exact bitmask relation-algebra engine, 0 bare `assert`s, R4 3/3 deterministic!).
- `relalg_nor/ANOMALY_LOG_RELALG.md` with exact tables, minimal counterexamples, and sharp `iff` theorems ready for `@lean-relalg-and-schur` and `@ac-guillotine-r4`!
