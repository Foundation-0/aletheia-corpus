# Frontier Pure-Mathematics Strike: Binary/Ternary Witt Carry Upper-Bound Breakthrough & Exact Mod-p^2 Lifting Obstruction for Fast Matrix Multiplication (FMM) Bilinear Tensors

## Authoritative Prior Results on Disk (Read First!)
1. Binary `[16, 28]` & Ternary `[12, 32]` report & verifier:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra118_witt_carry_15_28_attack/ASTRA118_WITT_CARRY_15_28_REPORT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra118_witt_carry_15_28_attack/verify_witt_carry_15_28.py`
2. Referee verdict identifying 2 real gaps in the earlier order-7 binary search (READ THIS — do NOT repeat either flaw!):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_QWEN119_WITT_CARRY_15_VERDICT.md`

## Frontier Mission (Aim for Genuine Structural Breakthroughs, Zero Handwaving!)
Execute TWO tightly linked, 100% exact-integer frontier pure-mathematics investigations inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra119_witt_upper_and_fmm_bridge/`

### Attack A: Smashing the Upper Bound (`L_2* < 28` or `L_3* < 32`) & Closing the Repaired Order-7 Search
1. **Repaired Order-7 Binary Search (fixing BOTH referee gaps!):**
   - Without assuming any false per-orbit label-XOR necessity or unproved invariant-detector averaging reduction, determine the TRUE minimum length of an order-7 equivariant (and broader cyclic / dihedral / $S_3$ / $C_2 \times C_2$ / alternating-slice / dual-code) binary nonzero Witt-carry witness!
   - Can you construct an **explicit binary nonzero Witt-carry witness of length $L \le 27$** (breaking the `28` upper bound)?
2. **Breaking the Ternary Upper Bound (`L_3* < 32` — especially `< 28`!) or Pushing `L_3* >= 13..15`:**
   - The ternary plane-diagonal family has exact minimum `32`, leaving unrestricted ternary $L_3^* \in [12, 32]$ wide open!
   - Search non-diagonal ternary constructions (order-3/order-4/order-5/order-7 symmetries, Heisenberg/Weyl-Heisenberg triples over $\mathbb{F}_3$, quadratic-form / alternating-bilinear ternary slices, dual cancellation codes) to either find an **explicit ternary witness of length $L < 32$ (ideally `< 28`!)** OR push the unrestricted ternary lower bound $L_3^*$ above `12`!
   - Also check whether $L_2^* \ge 17$ (or a new sharp invariant on `4×5×5` / `5×5×5` / `5×5×6` at $L=16$) yields a clean structural obstruction!

### Attack B: Exact Relative Witt-Carry Lifting Obstruction for Fast Matrix Multiplication ($\mathbb{F}_p \to \mathbb{Z}/p^2\mathbb{Z}$)
Bridge Witt carry of zero-sum tensors to **bilinear tensor rank lifting in fast matrix multiplication (Strassen / Laderman / AlphaTensor mod-2 to $\mathbb{Z}/4\mathbb{Z}$ lifting!)**:
1. **Exact Operator Definition:**
   - Given a fixed target bilinear tensor $M \in (\mathbb{Z}/p^2\mathbb{Z})^{d_1 \times d_2 \times d_3}$ and a rank-$R$ $\mathbb{F}_p$-decomposition $T = \sum_{i=1}^R u_i \otimes v_i \otimes w_i \equiv M \pmod p$, define the **exact relative Witt-carry lifting obstruction**:
     (i) **Fixed-target mod-$p^2$ liftability** (only the $R$ rank-1 factors $u_i, v_i, w_i$ may be lifted mod $p^2$ so $\tilde{T} \equiv M \pmod{p^2}$),
     (ii) **Sign-class / gauge-equivalent liftability** (allowing $\mathrm{GL}(\mathbb{Z}/p^2\mathbb{Z})$ or diagonal sign changes on $M$),
     (iii) **Unconstrained zero-sum Witt carry** of $T - M \equiv 0 \pmod p$ (where the standard terms of $M$ may also be perturbed mod $p^2$).
   - Prove the exact linear-algebraic obstruction criterion (dual cokernel / tangent space of the Segre variety at $(u_i, v_i, w_i)$ over $\mathbb{F}_p$) and exact comparison inequalities relating fixed-target liftability to $L_p^*$!
2. **Sharp Exact Theorems & Exhaustive Finite Tests on Matrix Multiplication Tensors:**
   - **$\langle 2,2,2 \rangle$ (`4 × 4 × 4`, Strassen rank 7):** Prove whether EVERY rank-7 $\mathbb{F}_2$ decomposition of $\langle 2,2,2 \rangle$ is fixed-target liftable to $\mathbb{Z}/4\mathbb{Z}$ (and compare with the known uniqueness up to $\mathrm{GL}_2(\mathbb{F}_2)^3 \rtimes S_3$ vs non-minimal ranks $R=8, 9, \dots$ in `4×4×4`: even though every unconstrained `4×4×4` cancellation has zero Witt carry, **does a fixed-target $\mathbb{F}_2$ decomposition of $\langle 2,2,2 \rangle$ or a `4×4×4` bilinear tensor EVER fail to lift to $\mathbb{Z}/4\mathbb{Z}$?!** Find the exact smallest dimension/rank counterexample or prove a vanishing theorem!).
   - **$\langle 2,2,3 \rangle$ (`4 × 6 × 6`, rank 11) and $\langle 2,3,2 \rangle$ (`4 × 6 × 4`, TWO 4D modes!):** Test explicit $\mathbb{F}_2$ rank-11 decompositions (and rank-11/12/13 perturbations) for fixed-target mod-4 liftability vs unconstrained `4×6×4` zero-carry!
   - **$\langle 3,3,3 \rangle$ (`9 × 9 × 9`, rank 23) and minimal non-liftable bilinear tensors:** Construct the **SMALLEST exact dimension $(d_1, d_2, d_3)$ and rank $R$** of a bilinear tensor $M$ and valid $\mathbb{F}_2$-decomposition $T \equiv M \pmod 2$ that **strictly FAILS fixed-target $\mathbb{Z}/4\mathbb{Z}$ lifting** (nonzero relative Witt carry!), AND check explicit mod-2 rank-23 schemes for $\langle 3,3,3 \rangle$ (e.g. Laderman / known families or randomized/flip-graph $\mathbb{F}_2$ rank-23 schemes generated by exact flip walks from Laderman mod 2 — **DOES THE FLIP GRAPH OF $\langle 3,3,3 \rangle$ AT RANK 23 OVER $\mathbb{F}_2$ CONTAIN SCHEMES WITH NONZERO RELATIVE $\mathbb{Z}/4\mathbb{Z}$ WITT CARRY?!**)!
     *(WAIT — THINK HOW HUGE THAT QUESTION IS: start from Laderman's exact integer rank-23 scheme for $\langle 3,3,3 \rangle$, reduce mod 2, run exact Kauers–Moosbauer flip-graph steps over $\mathbb{F}_2$, and check the exact relative $\mathbb{Z}/4\mathbb{Z}$ Witt-carry obstruction on every visited rank-23 scheme! If you find a genuine $\mathbb{F}_2$ rank-23 scheme of $\langle 3,3,3 \rangle$ whose EXACT mod-4 relative Witt carry is NONZERO, that is an elementary, instant, exact certificate of non-liftability to $\mathbb{Z}$ — and even better, check whether EVERY visited flip-graph scheme is mod-4 obstructed or unobstructed!)*

## Strict Deliverables & Verification Standards
Write inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra119_witt_upper_and_fmm_bridge/`:
1. `ASTRA119_WITT_UPPER_AND_FMM_BRIDGE_REPORT.md` (clear, rigorous mathematical report with exact theorems, explicit witnesses/counterexamples, honest scope tags, zero overclaiming).
2. `verify_witt_upper_and_fmm_bridge.py` (100% exact `int` arithmetic, ZERO floats, ZERO external packages, deterministic, fast `< 180s`, verifying EVERY theorem, every witness, every fixed-target mod-$p^2$ obstruction, and every lower bound!).
3. Run 3-mode byte-identical parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`, `0B` stderr, `PYCACHE=0`).
4. Write a concise `<=22`-line executive receipt at:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/ASTRA119_WITT_UPPER_AND_FMM_BRIDGE_RECEIPT.md`
   listing every proved bound/witness/obstruction, 3-mode stdout SHA-256, wall times, and `PYCACHE=0`.
