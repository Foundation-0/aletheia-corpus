# Frontier Pure-Math Discovery Strike: Breaking the Binary Witt Carry Interval [13, 28]

## Authoritative Starting State (Read In Full First!)
1. Prior sharp proofs & finite-exhaustion record (`13 <= L_2^* <= 28`, sharp $\dim X \le 3 \implies L \ge 28$ attained at shape `3 x 7 x 7`):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra96_witt_carry_frontier/ASTRA96_FULL_PROOFS.md`
2. Prior exact integer verifier:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra96_witt_carry_frontier/verify_astra96_frontier.py`

## The Exact Open Frontier Problem
Over $\mathbb{F}_2$, let $U = ((x_i, y_i, z_i))_{i=1}^L$ be a list of $L$ nonzero pure 3-tensors in $\mathbb{F}_2^a \otimes \mathbb{F}_2^b \otimes \mathbb{F}_2^c$ whose sum in $\mathbb{F}_2^a \otimes \mathbb{F}_2^b \otimes \mathbb{F}_2^c$ is zero:
$$\sum_{i=1}^L x_i \otimes y_i \otimes z_i = 0 \pmod 2.$$
Let $W_X = \langle y_i \otimes z_i \rangle$, $W_Y = \langle x_i \otimes z_i \rangle$, $W_Z = \langle x_i \otimes y_i \rangle$, and define the tangent subspace
$$J_U = \mathbb{F}_2^a \otimes W_X + \mathbb{F}_2^b \otimes W_Y + \mathbb{F}_2^c \otimes W_Z,$$
and the binary Witt carry class
$$K_U = \frac{1}{2} \sum_{i=1}^L \widetilde{x}_i \otimes \widetilde{y}_i \otimes \widetilde{z}_i \pmod 2 \quad \text{modulo } J_U,$$
where tildes denote arbitrary integer (0/1) lifts.

**Previously established state of the art (`ASTRA96_FULL_PROOFS.md`):**
- If any factor has $\dim \le 3$ and $[K_U] \ne 0 \bmod J_U$, then $\dim X = 3$, $\dim Y, \dim Z \ge 7$, and $L \ge 28$ (attained sharply by the `3 x 7 x 7` Fano-plane construction of length `28`).
- In unrestricted dimensions ($\dim X, \dim Y, \dim Z \ge 4$), every nonzero carry satisfies $L \ge 13$.
- Thus the true minimum binary Witt-carry length $L_2^*$ lies in **$[13, 28]$**, with lengths $13 \le L \le 27$ completely open!

## Mission: Push Both Ends of $[13, 28]$ — Aim for a Structural Paradigm Breakthrough!
Work from first principles in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus113_witt_carry_binary_frontier/` to **strictly shrink $[13, 28]$ from ABOVE, from BELOW, or BOTH** (ideally determining $L_2^*$ or proving a sharp theorem for $\dim X = 4$!):

1. **Attack From ABOVE (Can $L_2^* < 28$ in Shape $\ge 4 \times 4 \times 4$?!):**
   - Remember why `3 x 7 x 7` needed `28 = 7 * 4` terms: a 3-dimensional first mode has only `7` nonzero slices $x \in \mathbb{F}_2^3 \setminus \{0\}$, and the matrix-commutation equations $D_i M_j = D_j M_i$, $D_i M_i = D_i M_0$ forced rank-1 / Fano structure of minimum weight `28`.
   - With $\dim X = 4$ (15 nonzero vectors in $\mathbb{F}_2^4 \setminus \{0\}$!), or symmetric/alternating/quadric/Klein-quadric/Hamming/Reed-Muller/Cayley/symplectic/bilinear-system designs over $\mathbb{F}_2^4 \otimes \mathbb{F}_2^4 \otimes \mathbb{F}_2^4$ or $\mathbb{F}_2^4 \otimes \mathbb{F}_2^5 \otimes \mathbb{F}_2^5$ or $\mathbb{F}_2^5 \otimes \mathbb{F}_2^5 \otimes \mathbb{F}_2^5$:
     - Analyze the **exact dual formulation**: $[K_U] \ne 0 \bmod J_U$ iff there exists a **detecting trilinear form** $\Phi \in (\mathbb{F}_2^a \otimes \mathbb{F}_2^b \otimes \mathbb{F}_2^c)^*$ such that:
       1. $\Phi(A \otimes y_i \otimes z_i) = 0$, $\Phi(x_i \otimes B \otimes z_i) = 0$, $\Phi(x_i \otimes y_i \otimes C) = 0$ for ALL $i \in \{1,\dots,L\}$ (i.e., EVERY pure tensor $(x_i, y_i, z_i)$ is a **singular point** of the trilinear form $\Phi$ — $\nabla \Phi(x_i, y_i, z_i) = (0, 0, 0)$!!), AND
       2. $\sum_{i=1}^L x_i \otimes y_i \otimes z_i = 0 \pmod 2$, AND
       3. $\Phi(K_U) = 1 \pmod 2$!
     - **PAUSE AND STARE AT THAT DUAL FORMULATION!**
       A nonzero binary Witt carry is EXACTLY a minimal zero-sum syzygy of $L$ singular triples of a trilinear form $\Phi$ over $\mathbb{F}_2$ whose quadratic/carry pairing $\Phi(K_U) = 1$!
       Notice that $\Phi(K_U)$ is the **exact mod-2 count of unordered pairs $\{i, j\}$ with $\Phi(\widetilde x_i \wedge \dots)$ / $\sum_{i < j} \Phi(x_i \land x_j, y_i \land y_j, z_i \land z_j)$** (wait — derive the exact symmetric bilinear / divided-square expression for $\Phi(K_U)$ directly from $\frac{1}{2}(\sum \tilde u_i) \pmod 2$!).
     - Exploit this exact singular-triple geometry of trilinear forms $\Phi$ over $\mathbb{F}_2$ (including symmetric/skew/cubic/Segre/matrix-multiplication/Lie/Jordan/alternating forms and small-dimension orbits in $\mathbb{F}_2^4 \otimes \mathbb{F}_2^4 \otimes \mathbb{F}_2^4$, $\mathbb{F}_2^4 \otimes \mathbb{F}_2^4 \otimes \mathbb{F}_2^5$, $\mathbb{F}_2^4 \otimes \mathbb{F}_2^5 \otimes \mathbb{F}_2^5$, $\mathbb{F}_2^5 \otimes \mathbb{F}_2^5 \otimes \mathbb{F}_2^5$, etc.)!
     - Try BOTH structured algebraic constructions AND exact integer/bitmask search over canonical orbits of trilinear forms $\Phi$ to hunt for ANY witness with $L \le 27$!
2. **Attack From BELOW (Push $L_2^* \ge 13$ Strictly Higher + Classify $\dim X = 4$ / Small Shapes!):**
   - Look closely at why `ASTRA-96` stopped at $L \ge 13$: it only checked rank-7 and rank-8 `4 x 4` graphs and thin-mode $\dim X \le 3$!
   - Can you prove a **strictly stronger structural lower bound** (e.g. $L_2^* \ge 14, 15, 16, 18, 20, \dots$!) — either by:
     - Tightening the **exact parity / weight / degree / coding-theoretic obstruction** on singular-triple sets of $\Phi$ (every pair of slices / projection reduction / hypergraph / linear-code minimum distance / rank-excess inequality!),
     - Proving exact impossibility for ALL `4 x 4 x 4` (or `4 x 4 x c`, `4 x 5 x 5`, etc.) trilinear forms over $\mathbb{F}_2$ via exact orbit classification of $GL_4(\mathbb{F}_2) \times GL_4(\mathbb{F}_2)$ matrix pencils / trilinear forms, OR
     - Raising the exact finite exhaustion threshold $L \ge 14, 15, 16, \dots$ cleanly in pure integer Python!
3. **Also Check Odd Primes $p = 3$ & $p$-adic / Carry-Tower Generalization (if time permits):**
   - Does the exact singular-triple dual geometry yield a clean universal formula or strictly improved bound for $L_p^*$ over $\mathbb{F}_p$ ($p = 2, 3, \dots$)?
4. **100% Exact Verification (`verify_witt_carry_frontier_opus113.py`):**
   - Write a completely standalone, 100% exact `int` (zero float!) Python verifier confirming EVERY theorem, orbit classification, lower-bound check, and/or explicit witness ($L < 28$ if found!) independently from first principles!
   - Verify 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`): exit 0, empty stderr, byte-identical stdout, `PYCACHE=0`.

## Deliverables (Write to `opus113_witt_carry_binary_frontier/`)
1. `OPUS113_WITT_CARRY_FRONTIER_REPORT.md` — full rigorous mathematical proofs of every new upper bound, lower bound, shape classification, and exact structural theorem, with honest scope accounting (zero overclaiming!).
2. `verify_witt_carry_frontier_opus113.py` — standalone exact `int` verifier (3-mode parity passed, `PYCACHE=0`).
3. Concise `<= 24`-line executive receipt at:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/OPUS113_WITT_CARRY_FRONTIER_RECEIPT.md`
