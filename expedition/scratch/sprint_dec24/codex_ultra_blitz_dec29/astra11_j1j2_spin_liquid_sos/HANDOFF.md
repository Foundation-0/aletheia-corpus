# Eight-spin handoff for Lean 4.37.1

The self-contained pair `lean_handoff.json` and `verify_handoff.py` gives a smaller, independent theorem. At \(g=1/2\) it proves \(e\ge -63/100\) for side at least four and in the limit. No large binary files, spin representation theory, reflection comparison or numerical enclosures are needed. This example is meant for an implementation using `import Init`. No Lean commands were run here.

Run `python3 -I -B verify_handoff.py` in the directory containing the two files. The optional first argument replaces the JSON path.

## From the integer data to the theorem

1. Sites are ordered by \(i=2x+y\), with \(0\le x<4\) and \(0\le y<2\). Bit one denotes up. All unordered pairs occur in the `edges` triples, including zero coefficients. A triple \([i,j,w]\) means coupling \(w/(4D)\), with \(D=2000\). The operator \(C\) is the sum of these exchanges. The integer matrix of \(16D C\) is a sum of \(w\) times the matrices of \(4\mathbf S_i\cdot\mathbf S_j\). Each basis bit string maps to itself with coefficient +1 for equal bits, or to minus itself plus twice the string obtained by toggling the two unequal bits.
2. The metadata `coeff` entries are half the total orbit couplings in units of \(1/D\). Multiply by eight and divide by orbit size to recover the triples. Check that summing the directed displacements for both the displayed placement and its quarter turn, canonicalized under reversal, gives \(8D\) for each axis and \(4D\) for each diagonal, zero otherwise. This counts the average over placements with denominator \(8D\). All eight sites in either placement remain distinct for \(L\ge4\). Longer displacements with zero total vanish even if reduction identifies them with shorter bonds. Thus the sum over all translates of the average equals the target torus Hamiltonian.
3. The basis vectors in each block are sparse lists of bit string and signed coefficient. The sector tuple gives population, signs under reversing \(x\) and \(y\), sign under complement, and an unused final +1. Only population four uses complement. Verify mutual orthogonality, nonzero norms and completeness within each population. Verify the symmetry generators preserve edges and signs, or just multiply each vector by the full shifted operator and check all cross-block bilinear forms vanish. There are 34 blocks and 256 vectors altogether.
4. The dense symmetric integer matrix `M` must equal the congruence of \(16D C -16\,\mathtt{shift}\,I\) in the block, with \(\mathtt{shift}=-1260\). Use the actual Gram diagonal of the signed sums when subtracting the shift. Every stored row \(i\) of `L` has length \(i+1\). Put \(p_i=L_{ii}\), \(p_{-1}=1\). Verify \(p_i>0\) and \(D_i=p_i p_{i-1}\) equals the entry of the block's `D` array.
5. A pure integer check can set \(P=\prod_k D_k\) in each block, and test
   \[
   P M_{ij}=\sum_{k\le\min(i,j)} L_{ik}L_{jk}\prod_{t\ne k} D_t.
   \]
   This avoids division and rational normalization. For any integer vector \(v\), the quadratic form scaled by \(P\) is a sum of squares \((\sum_i v_i L_{ik})^2\) with strictly positive integer coefficients. A generic ordered-field interpretation proves positivity also for real vectors. Complex Hermitian positivity follows by separating real and imaginary parts.
6. Hence \(C\succeq(-1260/2000)I\). Rotation, tensoring with identity and translation preserve this inequality. Summation followed by division by \(L^2\) gives the stated per-site result.

The formalization can start with a finite list of integer matrices exported as Lean literals, a Boolean checker for the polynomial identities, and a separate theorem connecting them to the operator inequality. This handoff contains the data and arithmetic checks only.
