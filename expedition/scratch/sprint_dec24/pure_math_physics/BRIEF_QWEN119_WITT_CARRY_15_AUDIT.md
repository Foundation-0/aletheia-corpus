# Blinded Independent Mathematical Audit: Binary Witt Carry L_2* >= 15 and All-Length 4x4x4 Vanishing Theorem

You are an independent pure mathematician auditing a brand-new mathematical proof and its exact finite-exhaustion verification script in the current read-only directory:
1. `report_witt_carry_15.md` (275 lines — read in full).
2. `verify_witt_carry_15.py` (845 lines — IMPORTANT: read in two <=450-line slices, lines 1-450 and lines 451-845, so nothing is truncated!).

## Audit Scope (Read-Only — Output Full Structured Referee Report Directly!)
This proof claims TWO major new exact results narrowing the binary Witt carry minimum-length frontier from $[13, 28]$ to $[15, 28]$:
- **Claim A (All-Length $4 \times 4 \times 4$ Vanishing):** Every binary rank-1 cancellation of shape $4 \times 4 \times 4$ has zero Witt carry at EVERY length (checked via 6,649 surviving detector flags on their full singular loci).
- **Claim B ($L_2^* \ge 15$ in Unrestricted Dimensions):** Lengths 13 and 14 are impossible in ALL dimensions (checked via a pair-space cover testing 130,899 simultaneous lift systems), and at length 15 only $4 \times 5 \times 5$ and $5 \times 5 \times 5$ remain possible (any witness with two 4D modes reduces to $4 \times 4 \times 5$ and requires $\ge 16$ terms).
- **Claim C (Auxiliary Results):** Order-7 diagonal invariant family excluded below 28; prime-field carry formula & relative lifting criterion.

Examine EVERY SINGLE STEP with extreme mathematical rigor:
1. **Symmetry-Reduction & Exhaustion Completeness (HIGHEST PRIORITY!):**
   - Check the dimension/rank reduction from unrestricted dimensions at lengths 13 and 14 down to the shapes covered by the pair-space cover (`130,899` systems). Could ANY degenerate, reducible, duplicate-triple, or higher-rank configuration escape the pair-space cover?
   - Check the `GL(4, F_2)^3` / flag orbit reduction for Claim A (`6,649` surviving detector flags): does the orbit enumeration genuinely cover ALL isomorphism classes of trilinear forms / detector flags on $4 \times 4 \times 4$, or could any non-canonical trilinear form $\Phi$ be missed?
   - Check the singular-locus construction and simultaneous lift linear system in `verify_witt_carry_15.py` line by line: does consistency of the tested linear system genuinely imply zero Witt carry (no missing bilinear/quadratic term, no off-by-one index, no missing $\Phi(K_U)$ sign/parity condition)?
   - Check the argument that any witness with two 4-dimensional modes reduces to $4 \times 4 \times 5$ and requires $\ge 16$ terms: is every case airtight?
2. **Prime-Field Carry Formula & Order-7 Search:**
   - Verify the prime-field carry formula algebraically from first principles (modulo $p^2$ Witt-carry obstruction vs tangent space over $\mathbb{F}_p$).
   - Check whether the order-7 diagonal search genuinely exhausts its stated invariant family.
3. **Required Output Format:**
   Start your response with a crisp single-line header:
   `VERDICT: PASS | PASS_WITH_FIXES | FATAL_GAP | P0: <n> | P1: <n> | P2: <n>`
   Then give a concise mathematical verdict paragraph, followed by itemized `P0` (soundness errors / missing orbits / broken proofs), `P1` (material proof gaps / under-justified reductions), and `P2` (minor clarifications / code hygiene) with exact `file:line` citations!
