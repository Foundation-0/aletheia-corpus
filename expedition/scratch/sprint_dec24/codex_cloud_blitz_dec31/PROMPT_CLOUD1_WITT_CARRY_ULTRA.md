# Frontier Pure-Mathematics Challenge (Exact Arithmetic ONLY): Sharpening Unrestricted Binary & Ternary Witt Carry Thresholds ($L_2^*, L_3^*$)

You are running on Codex Cloud with Python available. Use 100% exact stdlib integer arithmetic (`int`, `fractions.Fraction`) — ZERO floating-point arithmetic anywhere.

## Exact Problem Definition
For a prime $p \in \{2, 3\}$ and a 3-tensor $T = \sum_{r=1}^L a^{(r)} \otimes b^{(r)} \otimes c^{(r)}$ over $\mathbb{F}_p$ with factor vectors $a^{(r)} \in \mathbb{F}_p^{d_1}$, $b^{(r)} \in \mathbb{F}_p^{d_2}$, $c^{(r)} \in \mathbb{F}_p^{d_3}$:
- Lift each vector canonically to $\{0,1\} \subset \mathbb{Z}$ (for $p=2$) or $\{-1,0,1\}$ / $\{0,1,2\} \subset \mathbb{Z}$ (for $p=3$).
- An **unrestricted mod-$p^2$ lift** of the rank-$L$ decomposition exists iff there exist mod-$p$ correction vectors $x^{(r)} \in \mathbb{F}_p^{d_1}$, $y^{(r)} \in \mathbb{F}_p^{d_2}$, $z^{(r)} \in \mathbb{F}_p^{d_3}$ such that
  $$\sum_{r=1}^L (a^{(r)} + p x^{(r)}) \otimes (b^{(r)} + p y^{(r)}) \otimes (c^{(r)} + p z^{(r)}) \equiv \tilde T \pmod{p^2}$$
  for the target tensor $\tilde T$ over $\mathbb{Z}/p^2\mathbb{Z}$ (specifically, in the zero-target / kernel setting $\tilde T \equiv 0 \pmod{p^2}$ when $\sum_{r=1}^L a^{(r)} \otimes b^{(r)} \otimes c^{(r)} \equiv 0 \pmod p$, OR for an arbitrary $\mathbb{F}_p$-tensor lifted to $0/1$ entries).
- For $p=2$: expanding mod 4, a decomposition with $\sum_r a^{(r)} \otimes b^{(r)} \otimes c^{(r)} \equiv 0 \pmod 2$ lifts mod 4 iff its **Witt carry tensor** $\kappa_2 = \frac{1}{2}\sum_{r=1}^L \tilde a^{(r)} \otimes \tilde b^{(r)} \otimes \tilde c^{(r)} \bmod 2$ lies in the image of the derivative operator
  $$D_2(x, y, z) = \sum_{r=1}^L \bigl(x^{(r)} \otimes b^{(r)} \otimes c^{(r)} + a^{(r)} \otimes y^{(r)} \otimes c^{(r)} + a^{(r)} \otimes b^{(r)} \otimes z^{(r)}\bigr) \bmod 2.$$
- Define $L_p^*$ to be the **minimum length $L$** of a mod-$p$ zero tensor decomposition $\sum_{r=1}^L a^{(r)} \otimes b^{(r)} \otimes c^{(r)} \equiv 0 \pmod p$ (over ALL finite dimensions $d_1, d_2, d_3$) whose Witt carry $\kappa_p$ does NOT lie in $\operatorname{im}(D_p)$ (so NO unrestricted mod-$p^2$ lift exists!).

## Known Certified Baseline (DO NOT merely repeat this — BREAK PAST IT!)
1. **Binary ($p=2$):** We have already proved $16 \le L_2^* \le 28$:
   - Every decomposition in $4 \times 4 \times k$ (two modes of dim $\le 4$, arbitrary third dim $k$ and arbitrary length $L$) has ZERO Witt carry obstruction.
   - Exhaustive shape-elimination proved NO obstruction exists for any $L \le 15$ (every surviving shape requires all three dims $\ge 5$ or appropriate rank profile).
   - An explicit 28-term witness (from a Fano-line construction in $5 \times 5 \times 5$ / $7 \times 7 \times 7$ thin form) has non-vanishing Witt carry modulo $\operatorname{im}(D_2)$.
   - Also, among all 20 real AlphaTensor $\mathbb{F}_2$ FMM schemes, 17 lift over $\mathbb{Z}$ and exactly 3 (`<4,4,4>` rank 47, `<4,4,5>` rank 63, `<5,5,5>` rank 96) already fail unrestricted mod 4!
2. **Ternary ($p=3$):** We have already proved $12 \le L_3^* \le 32$, with exact plane-diagonal minimum `32`.

## Your Frontier Mission (Go For A Sharp Breakthrough!)
1. **PUSH $L_2^*$ FROM BELOW AND/OR ABOVE:**
   - **Upper bound attack ($L_2^* < 28$?):** Search systematically (using exact algebraic constructions: affine/projective subspaces, hyperplanes, group-ring designs, Reed-Muller degree-3 forms, bilinear rank-defect pairs, flip-graph reductions of the 28-term witness!) for an EXPLICIT binary zero-sum decomposition of length **$L < 28$** (can you hit $L = 24, 22, 20, 18$, or $16$?!) that fails unrestricted mod-4 lifting!
   - **Lower bound attack ($L_2^* > 16$?):** Analyze the exact surviving dimension/rank shapes at $L = 16, 17, 18, \dots$ and either prove $L_2^* \ge 17$ (or higher!) via exact linear-algebraic elimination / dual-tensor / hyperplane-section theorems, OR exhibit an explicit witness at that length!
2. **PUSH $L_3^*$ FROM BELOW AND/OR ABOVE:**
   - Construct an explicit ternary witness with **$L < 32$** (breaking the plane-diagonal 32 barrier via non-diagonal / projective / Reed-Muller / group-ring constructions!) AND/OR prove $L_3^* \ge 13, 14, \dots$!
3. **GENERAL PRIME $p$ STRUCTURAL LAW:**
   - Derive the exact dual-tensor characterization of $\operatorname{im}(D_p)^\perp$ (multilinear forms $\Phi \in (\mathbb{F}_p^{d_1} \otimes \mathbb{F}_p^{d_2} \otimes \mathbb{F}_p^{d_3})^\vee$ vanishing on every rank-1 slice through any $(a^{(r)}, b^{(r)}, c^{(r)})$!) and explain structurally WHY non-vanishing Witt carry requires a simultaneous 3-mode geometric obstruction (like a cubic hypersurface / Steiner / Reed-Muller / Fano obstruction)!

## Strict Output Requirements
- Execute all computations and proofs cleanly in Python inside your cloud container (100% exact `int` arithmetic, ZERO floats).
- Return in your final response:
  1. **Executive Verdict Table** of every new bound, explicit witness, or impossibility theorem proved (clearly distinguishing PROVEN vs CONJECTURED vs FALSIFIED).
  2. **Complete, rigorous self-contained proofs** of every new theorem and every exact witness (with explicit integer coordinates of any $L < 28$ binary or $L < 32$ ternary witness AND its exact dual-tensor detector $\Phi$ proving $\Phi(\kappa_p) \not\equiv 0 \pmod p$ while $\Phi(\operatorname{im} D_p) = 0$!).
  3. **A complete, self-contained, zero-dependency Python 3 verification script** (`verify_cloud1_witt_thresholds.py`) in a single fenced python code block that we can save and run locally in `< 60s` to independently verify every single claim, witness, dual detector, and shape-elimination table with 100% exact arithmetic!
