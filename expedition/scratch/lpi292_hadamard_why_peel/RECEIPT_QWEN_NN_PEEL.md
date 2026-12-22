# Receipt: NN Hadamard Why-Peel Finisher
- R4 status: PASS, rc=0, empty stderr, bit-identical stdout in all 3 modes (-I -B, -I -O -B, -I -B -W error), CHECKS=213 FAILURES=0, zero bare asserts, zero __pycache__
- R4 stdout SHA-256: 14697c1dec55a2809b6c27cb6d86687f282306409c000a7fcba389456bf687ed

## Genuine exact-operator identities
1. Gated bilinear u o v = Delta^*(u x v) with G o G = (V odot V)(V odot V)^T rank lift r -> r(r+1)/2 (3->6, 2->3) and ReLU^2 = D(x)(x o x): SwiGLU/ReLU^2 blocks are exact degree-2 Veronese maps.
2. Two-sided polarity k_dd sign flips (+429->-347, -4->+32, +669790->-261387886) coupled to tau=+/-1 envelope: Hadamard rotation flattens kappa_diag 4->1 at fixed spectral moments and tau, H_a=(H+a*hbar*I)/(1+a) shrinks r^2 1/4->1/9 at tau fixed +1.
3. rank(SWAP_M - P x Q^T) >= C(M,2) over Q (M=2..6, six families) and F_3 (M=9, rank 36), with exact distances M^2-1 (single Kronecker), M^2-R (R-term), M^2-r (LoRA rank-r): exact rank barrier for cross-head routing adapters.

## Honest disanalogies (Law 5)
1. softmax/exp is non-polynomial: only bilinear QK^T and gated u o v are exact matches, and QK^T with Q!=K is provably non-PSD (det=-1).
2. Signed weights violate the entrywise nonnegativity that DNN/CP/COP cone duality requires (Horn matrix copositive on all 32 Boolean vectors yet x^T H x = -4).
3. Results are fixed-matrix cone statements, not SGD dynamics, and Hadamard products are not vertex-basis invariant (only e_p(S), det(3S-I), tr S^2, tau are rotation invariant).

## Unlocks + kill gates
A. Per-layer tau(S) + k_dd predicting when Hadamard rotation helps vs hurts quantization; kill if tau/k_dd fail to separate helped vs hurt layers with a significant monotone relation.
B. Hard-sector-gated Hadamard bilinear lift for bare-metal C++ diffusion/MLP blocks ((Du)o(Dv)=D(u o v) exact, soft gates square to g^2); kill if no measurable gain at matched params/FLOPs and g^2 penalty unobservable.
C. SWAP_M transpose-rigidity rank-barrier test on Kronecker/LoRA adapters for cross-head routing; kill if sub-C(M,2)-rank adapters match full routing quality on held-out heads.

## File hashes
- verify_qwen_nn_peel.py SHA-256: 179b871d623cdc9a24e13dab368d7ea3ad6be272e16ce3bb35a73410a8c53182
- QWEN_NN_HADAMARD_PEEL.md SHA-256: d1cabb0bc6b00b345ae51e928962684d2b77b4774c9152762ab32cbe3cf27515
