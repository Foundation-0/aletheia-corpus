# Local ULTRA Frontier Brief: Door 51 — World-First Pure-`Init` Lean `v4.37.1` Certified Coding-Theory Proof Kernel & Machine-Checked Proofs of Our New Optimal Linear-Code Dimensions (`Door 39` + `Door 44`)

**Mode:** Machine-Checked Formal Mathematics (`SOP-28` Formal Verification Frontier). CPU-only (`CUDA_VISIBLE_DEVICES=""`). DO NOT invoke `lake` or `lean` inside this worker (write pure-`Init` Lean `v4.37.1` source that compiles on the first try with zero repairs when handed to the separate `--pool lean` verification runner).

## Context & Existing Verified Artifacts (READ FIRST!)
We just proved **3,588 strict Grassl reductions (`257 N1`) and 10 brand-new `N1` exact optimal linear-code dimensions** across `GF(2)`, `GF(3)`, `GF(4)`, and `GF(5)` (already open in `Foundation-0/quotient-lp-bounds#33` and `#35`):
1. `../door39_ternary_linear_lp_duals/` (`DOOR39_TERNARY_LINEAR_LP_DUALS_REPORT.md`, `verify_door39_ternary_duals.py`, `certificates/`, `witnesses/`)
2. `../door44_gfq_residue_lp_duals/` (`DOOR44_GFQ_RESIDUE_LP_DUALS_REPORT.md`, `verify_door44_gfq_duals.py`, `certificates/`, `witnesses/`)
3. Reference our proven zero-repair pure-`Init` Lean `v4.37.1` style in:
   - `../door43_laver_inverse_limit/LaverInverseLimitCert.lean` (159 theorems, compiled first attempt with 0 repairs!)
   - `../door29_lean_pure_init_wave/` (651 theorems, 8/8 `leanchecker --fresh RC=0`)

## Mission: Turn Our Brand-New Exact Linear-Code Records into Machine-Checked Pure-`Init` Lean 4 Theorems!
Nobody in the world has a self-contained, zero-Mathlib, zero-custom-axiom Lean 4 formalization proving the mathematical soundness of **shifted Krawtchouk moments + MacWilliams duality + constant-weight / residue-code / projective-line bounds** AND discharging **brand-new `N1` exact optimal linear-code dimensions** (both upper bound AND explicit constructive lower bound!) in a single verified kernel!

### Target 1 — General Exact Soundness Kernel in Pure-`Init` Lean `v4.37.1` (`CodingDualKernel.lean`)
Using ONLY `import Init` (ZERO `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `partial`):
1. **Finite-field linear-code foundations over $\mathbb{F}_q$** (concrete exact definitions for $q \in \{2, 3, 4, 5\}$ via `Fin`, Hamming weight, minimum distance, linear subspace / generator matrix, MacWilliams weight enumerator $A_i$ and dual enumerator $B_j$ over `Int` / exact rationals `(num : Int, den : Nat)`).
2. **Exact Krawtchouk polynomial recurrence & MacWilliams identity soundness**:
   - Prove the exact integer Krawtchouk matrix $K_j(i; n, q)$ satisfies MacWilliams non-negativity ($B_j = q^{-k} \sum_i A_i K_j(i) \ge 0$ for every linear code over $\mathbb{F}_q$) and the fundamental **Delsarte LP Dual Soundness Theorem**: if an integer/rational dual certificate vector $y_0, \dots, y_n$ satisfies $y_j \ge 0$ ($j \ge 1$), $\sum_{j=0}^n y_j K_j(i) \le 0$ for all $i \ge d$, and $\sum_{j=0}^n y_j K_j(0) = f_0 > 0$, then every linear $[n, k, d]_q$ code satisfies $q^k \cdot y_0 \le f_0$ (equivalently $A_0 = 1$ contradiction if $q^k > f_0 / y_0$!).
3. **Exact Soundness of the New `Door 39` + `Door 44` Operators** (the ones that found all `257 N1` while ordinary LP found `0 N1`!):
   - **Residual-code reduction theorem (Griesmer / residual bound):** If an $[n, k, d]_q$ code has a codeword of weight $w < q d / (q-1)$, its residual code has parameters $[n-w, k-1, \ge d - w + \lceil w/q \rceil]_q$ (and exact contradiction when $A_w > 0$ implies impossible residual parameters!).
   - **Shifted-moment / constant-weight / projective-line split-MacWilliams inequality soundness:** Prove the exact algebraic soundness of the dual-constraint tightening used in `Door 39` and `Door 44` for the 10 new `N1` exact dimensions!
   - **Binary Sidon-Set Equivalence Theorem (for $k_2(124,5)=110$ and $k_2(125,6)=110$):** Formalize the exact correspondence between binary linear codes of minimum distance $\ge 5$ (resp. $\ge 6$) and Sidon sets / caps in $\mathbb{F}_2^r$ (zero 4-term / 5-term linear dependencies among columns of parity-check matrix $H$), so the Lean theorem directly yields the exact finite-geometry cap / Sidon-set bound in $\mathbb{F}_2^{13}$ and $\mathbb{F}_2^{14}$!

### Target 2 — Machine-Checked Lean 4 Certificates for Our Brand-New `N1` Exact Optimal Linear-Code Dimensions (`NewOptimalCodesCert.lean`)
Formally check in pure-`Init` Lean `v4.37.1` (using fast, bounded kernel-safe reflection/decision procedures — **NO `native_decide`**, keep elaboration time fast `< 60s` total on 1 CPU core, verify every inequality by exact integer arithmetic `Int`/`Nat` without gigantic `decide` explosions!):
1. **Upper bounds (Non-existence of $[n, k+1, d]_q$)** proved via the formally verified dual soundness theorem + exact rational/integer certificate replay for AS MANY of our 10 brand-new `N1` exact dimensions as fit cleanly under fast Lean kernel checking (target ALL 10, prioritizing at minimum the crown-jewel 6 from `Door 44` + 4 from `Door 39`:
   - $k_2(124, 5) \le 110$ and $k_2(125, 6) \le 110$ (binary!)
   - $k_3(57, 35) \le 6$, $k_3(99, 62) \le 7$, $k_3(108, 68) \le 7$, $k_3(111, 70) \le 7$ (ternary!)
   - $k_4(59, 5) \le 51$, $k_4(81, 58) \le 5$, $k_4(119, 5) \le 110$ (quaternary!)
   - $k_5(59, 44) \le 5$ (quinary!)
2. **Constructive Lower Bounds (Existence of $[n, k, d]_q$)** for the small-dimension exact equalities ($k_3(57,35) \ge 6$ [$3^6 = 729$ words], $k_3(99,62) \ge 7$ [$2,187$ words], $k_3(108,68) \ge 7$, $k_3(111,70) \ge 7$, $k_4(81,58) \ge 5$ [$1,024$ words], $k_5(59,44) \ge 5$ [$3,125$ words] — AND parity-check-matrix minimum-distance certification for the high-dimension codimension-14/8/9 binary & quaternary codes $k_2(124,5) \ge 110$ [codimension 14: verify 124 columns of $H \in \mathbb{F}_2^{14 \times 124}$ have no 1..4 linearly dependent columns!], $k_2(125,6) \ge 110$ [parity-check extension!], $k_4(59,5) \ge 51$ [codimension 8!], $k_4(119,5) \ge 110$ [codimension 9!]!).
   - **GENIUS INSIGHT FOR KERNEL SPEED:** For high-dimension codes like $[124, 110, 5]_2$ ($2^{110}$ codewords!), you NEVER enumerate $2^{110}$ codewords — you certify minimum distance $\ge 5$ via the **parity-check matrix $H \in \mathbb{F}_2^{14 \times 124}$** by proving $H$ has full rank $14$ (trivial via $14 \times 14$ identity block) and that **no 1, 2, 3, or 4 columns sum to zero** (via sorted-pair collision-free hash/sorted table of all $\binom{124}{2} = 7,626$ pairwise XOR sums — a $7,626$-entry sorted list check in Lean is $O(M)$ linear verification instead of $O(n^4) = 9.5\text{M}$!). Prove the general **Sorted-Pair Parity-Check Distance-5 Theorem** in Lean (`no duplicate pairwise column sums and no pairwise sum equals a column => d >= 5`)! That makes certifying $[124, 110, 5]_2$, $[125, 110, 6]_2$, $[59, 51, 5]_4$, and $[119, 110, 5]_4$ **100% machine-checked in seconds inside the Lean 4 kernel**!

### Target 3 — Zero-Shared-Code Exact Python Verifier & Pre-Compile Syntax/Type Discipline
1. Write `verify_door51_lean_certs.py` (exact `int`/`Fraction`, zero bare `assert`s, R4 3-mode parity `-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout saved to `R4.txt`).
   - Independently verifies EVERY certificate table, sorted-pair proof witness, Krawtchouk identity, residual bound, and MacWilliams dual embedded in the Lean files.
   - Audits the Lean files strictly: zero `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `partial`, only `import Init`, balanced delimiters, and clean `lakefile.toml` + `lean-toolchain` (`leanprover/lean4:v4.37.1`).
2. Mark Lean header honestly as `uncompiled_source` (do NOT invoke `lake` here — the separate `--pool lean` runner will compile & run `leanchecker --fresh`!).

## Deliverables (in current working directory)
- `DOOR51_LEAN4_CODING_KERNEL_REPORT.md` (required `--expect` output; Law-4 `N0`/`N1`/`N2`, honest scope, clean prose — zero em dashes, zero host paths)
- `CodingDualKernel.lean`, `NewOptimalCodesCert.lean`, `lakefile.toml`, `lean-toolchain`
- `verify_door51_lean_certs.py`, `R4.txt`, `SHA256SUMS`.
