# Limitations

1. The lift theorem (Theorem 3.2 of the paper) is argued on paper by adapting the 3-AP lexicographic compactness argument.
   It is not formalized in Lean 4 and not checked by the Python verifiers.
2. The volume identity `vol_{d+1}(K^(4)) = (5/9) vol_d(K^(3))` rests on linearity of the slice recursion in the base measure and
   on measure preservation of the reflection-doubling map. It has not been independently recomputed.
3. The Python witness (`witness_k4_n49152.json`) certifies the **k=3** tower growth rate; it is not a k=4-specific witness.
4. Because the growth rate equals the k=3 rate, this gives **no** improvement of `C_4` beyond the inherited `C_4 <= C_3`.
5. Odd moduli only (modulus `2^(d+1)` requires `gcd(m,2)=1`).
6. `lean4lean` is not run: the upstream binary does not accept Lean 4.35 module headers. The six kernels used are
   `lean`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche`, `con-ron`, `nanoda_bin`.
7. `nanoda_bin` reports one pretty-printer error ("Unable to print axioms") with zero type-checker errors; axioms were
   audited separately via `VerifyAxioms.lean` (`lean/AXIOMS_OUTPUT.txt`).
8. Preprint, not peer reviewed, AI-assisted. Erdős Problem #142 remains open.
