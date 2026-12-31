# Frontier Mathematical Research Challenge (Exact Arithmetic Only): Settling Ternary $L=13$ ($4\times 4\times 4$ All-Pair-Ranks-9) and Flip-Cohomology Lifting Beyond Radius 4

You are executing in a read-only cloud container. Deliver a self-contained, publication-grade research report + ONE complete, standalone, zero-float (`int` and `from fractions import Fraction` only, zero `ast.Pow`/`pow`) Python 3 verification script embedded in a single fenced `python` block named `verify_cloud8_ternary_l13_and_r96_chains.py`. Run the script inside your container before answering so every single claimed theorem, obstruction, or witness is 100% machine-verified!

## Problem 1 — Settle the LAST Remaining Ternary $L=13$ Configuration ($L_3^* \in [13, 32]$)
Consider the ternary Witt-carry lifting problem over $\mathbb{Z}/9\mathbb{Z}$ for 3-tensors $T = \sum_{r=1}^L u_r \otimes v_r \otimes w_r \in (\mathbb{Z}/3\mathbb{Z})^{a \times b \times c}$ with ternary carry $\kappa_3(x) = (x - (x \bmod 3))/3 \pmod 3$ (where lifts are in $\{-1,0,1\}$ or $\{0,1,2\}$; state the exact sign/representative convention explicitly and prove gauge equivalence!).
Prior exact classification proved:
- No minimal unliftable mod-3 decomposition exists for $L \le 12$ ($L_3^* \ge 13$).
- Among all $L=13$ configurations with minimal support dimensions $(a,b,c)$, ALL cases EXCEPT the symmetric four-cube $a = b = c = 4$ with all three flattening/pair ranks equal to $9$ have been eliminated!
- Meanwhile, an explicit unliftable ternary configuration exists at $L = 32$ ($L_3^* \le 32$).

**Mission 1A (Exact Attack on $L=13$, $4\times 4\times 4$, all pair ranks $9$):**
Either:
- **Prove** via exact linear/cohomological/rank/combinatorial obstruction (fully verified by exact integer search or exact invariant algebra over $\mathbb{F}_3$) that NO unliftable $L=13$ ternary decomposition exists even for $(a,b,c)=(4,4,4)$ with all pair ranks $9$ — thereby rigorously pushing the global lower bound to **$L_3^* \ge 14$**!
- **OR construct** an explicit $L=13$ $(4,4,4)$ unliftable mod-3 witness with an exact dual obstruction certificate $D \in \mathbb{F}_3^{4\times 4\times 4}$ proving $L_3^* = 13$!
- **AND (Mission 1B — Upper Bound Sharpening):** Independently attempt to beat the upper bound $L_3^* \le 32$ (and binary $L_2^* \le 28$) by constructing smaller unliftable mod-3 (resp. mod-2) minimal-rank tensors with exact dual certificates!

## Problem 2 — Flip-Cohomology, Plus-Flip-Reduce & Exact Integer Lifting on Mod-2 Bilinear Tensors
We recently discovered a breakthrough theorem for mod-2 matrix multiplication tensors:
- Mod-4 Witt-carry obstructions are NOT flip-graph invariants! Specifically, four third-leg Kauers-Moosbauer flips transform AlphaTensor's mod-2 `<4,4,5>` rank-63 scheme into `127` mod-4 liftable schemes, EVERY ONE of which lifts to an exact integer (`{-2,-1,0,1,2}`) rank-63 `<4,4,5>` scheme over $\mathbb{Z}$!
- Conversely, AlphaTensor's `<4,4,4>` rank-47 scheme has `0` direct flips (isolated), and all `6,486` pluses + `12,729` irreducible R48 vertices + `4,620,147` splits fail mod-4 lifting under rank ceiling `48`.
- AlphaTensor's `<5,5,5>` rank-96 scheme has `66` direct flips and fails mod-4 lifting through flip radius 4 and across a certified `3.037`-trillion-vertex family.

**Mission 2:**
1. Prove the **exact algebraic theory of general multi-step flip-carry cohomology** (not just single-leg flips, also alternating-leg flip chains, plus-flip-reduce chains at rank ceiling $R+1$ and $R+2$, and dual-detector annihilation conditions): what is the exact cohomological/Steenrod/quadratic-form condition under which a mod-4 carry class $[c] \in \operatorname{coker}(J_T)$ can be killed by a sequence of $k$ flips (or a rank-$(R+1)$ split + flip + merge)?
2. Construct a **concrete minimal-rank testbed family** (including small matrix-multiplication or bilinear tensors where exact exhaustive flip-graph + split-merge-graph analysis is 100% decidable in `< 15s` in pure Python) demonstrating:
   - (a) a mod-2 tensor with an isolated obstructed component at rank $R$ whose obstruction IS killed by a rank-$(R+1)$ split-flip-merge cycle (proving exact obstruction escape via temporary rank elevation!), AND
   - (b) a certified **topologically trapped** mod-2 bilinear tensor whose mod-4 obstruction is invariant under ALL flips (and characterize the exact algebraic invariant that survives arbitrary flip chains!).
3. Clearly distinguish established results (`N0`), proved new theorems/constructions (`N1`), and falsified hypotheses (`N2`).

## Output Format
1. Executive Verdict Table (Result | Verdict | N0/N1/N2 | Exact Witness/Bound)
2. Complete rigorous proofs (no hand-waving, exact equations, explicit conventions)
3. Exact computational summary
4. Single complete standalone `python` script `verify_cloud8_ternary_l13_and_r96_chains.py` (100% exact `int`/`Fraction`, zero floats, deterministic stdout, self-verifying!).
