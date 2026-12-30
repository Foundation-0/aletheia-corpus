# CLOUD_C14: Axiomatic Absolute Shtukas (`constantterm/gln`) × `jihaoliu 2612.0205` (MMP/Birational) × `lsernau/abc-lean` × `Foundation-0/math0` — Deep Frontier Unlock & Arithmetic Tensor Lower Bounds

You are running as a Codex Cloud Ultra frontier arithmetic-geometry & algebraic-complexity researcher (`gpt-6.3-astra`, ultra effort).

## Mission
Directly answer the PI's deepest mathematical questions from the December 29 `constantterm/gln` ("Absolute Shtuka / The Integers") breakthrough:
1. **Excavate Ground Truth Directly:** Clone/fetch:
   - `https://github.com/constantterm/gln` & `https://math.mit.edu/~drew/gln/` (inspect `ShtukaCondition`, `ShtukaOf`, the 7 axioms: Low Height $\mathrm{ht}(Y_i) \le s_i \sqrt{U_i} / m_i$, Scale Invariance, Local Lattices, Frobenius Transport, Frobenius Shortness $\rho(F) \in_{\theta a}^{\mathcal{F}_{\omega, s}} Y$, Uniqueness from Axioms 1+5 alone, Algebra & Trace Duality, AND the **arithmetic tensor complexity lower bound** used to construct the absolute shtuka!!).
   - `https://jihaoliu.org/abs/2612.0205/` & `https://jihaoliu.org/pdf/2612.0205.pdf` (birational geometry / MMP / minimal log discrepancies / singularities).
   - `https://github.com/lsernau/abc-lean` AND `https://github.com/Foundation-0/math0` (check our own cleaned `abc` & shtuka PRs `#453..#473` and `studies/`!).
2. **PI Question 1 — Extract & Sharpen the Exact Arithmetic Tensor Complexity Lower Bound:**
   - Extract VERBATIM the exact **arithmetic tensor complexity lower bound** (Gaussian tensor geometry of the heightened place system $W$, rank/height/tensor-slice lower bound) inside `constantterm/gln` that drives the construction of `ShtukaOf`!
   - Strip it to Stage B bare operators! Test whether it transfers directly to:
     - (a) classical algebraic complexity / matrix multiplication / permanent / border-rank lower bounds (cf. Strassen, Landsberg, our `Door 72` FMM work!), AND
     - (b) explicit height / `abc` / Diophantine approximation inequalities!
   - Prove a concrete, self-contained **sharpened or transferred finite-dimensional arithmetic tensor lower bound** verified in exact $\mathbb{Q}$ Python + pure-`Init` Lean 4!
3. **PI Question 2 — Axiomatic Bedrock Reverse-Engineering (`S1 -> S2/S3` Bridge!):**
   - Take the two definitions (`ShtukaCondition` via jet-filtration relative position $\mathrm{pos}(P, Q) = \biguplus \{j-i\}^{[m_{ij}]}$ AND `ShtukaOf` Axiom 1 + Axiom 5 $\implies$ Axiom 6 Uniqueness!) **AS THE FUNDAMENTAL AXIOMATIC STARTING POINT**!
   - Carefully preserve the exact boundary between:
     - `S1`: generic lattice comparison (proved in `constantterm/gln`),
     - `S2`: signed intersection numbers / Cartier-type pairing / degree-slope stability,
     - `S3`: exact embedding / Scholze's proposed shtukas over $\mathrm{Spec}\,\mathbb{Z}$ (which Scholze's Dec 29 MathOverflow note explicitly flagged as still open!).
   - Work forward from the two definitions as axioms: **What new theorems, invariants, obstructions, or exact finite-field / $p$-adic / birational (`jihaoliu 2612.0205`) / `abc` (`lsernau/abc-lean`) consequences fall out directly once you treat `(Low Height + Transport Shortness => Uniqueness)` and `(Dilation-Failure Concentrated at Legs)` as bedrock?!**
4. **Pure-`Init` Lean 4.37.1 Formalization & Exact $\mathbb{Q}$ Verification:**
   - Formalize the exact jet-filtration relative-position multiset calculus (`m_{ij} = d_{ij} - d_{i+1,j} - d_{i,j+1} + d_{i+1,j+1}`, conservation of total rank $\sum m_{ij} = n$, duality $\mathrm{pos}(Q, P) = -\mathrm{pos}(P, Q)$, leg-balancing sum $\sum \lambda_i = 0$ for compactly supported $T$!) AND the finite-rank axiomatic `Low Height + Shortness => Uniqueness` + arithmetic tensor-rank lower-bound kernel in pure-`Init` Lean 4 (`0 sorry/admit/axiom/native_decide/unsafe`)!
   - Verify all finite-model instantiations and obstructions in exact Python `int`/`Fraction` arithmetic (0 bare `assert`s, >=100 adversarial mutations rejected at 100%).

## Mandatory Self-Contained Output Contract (`CLOUD_C14_REPORT.md`)
Include verbatim in your final message:
1. Verbatim Extraction of the Exact Arithmetic Tensor Complexity Lower Bound from `constantterm/gln` (exact file, lines, theorem, equations, bare-operator distillation).
2. Complete Axiomatic Reverse-Engineering Map (`S1` vs `S2` vs `S3`, what follows from `ShtukaCondition` + `ShtukaOf` as axioms, exact links to `jihaoliu 2612.0205`, `lsernau/abc-lean`, & `Foundation-0/math0`).
3. New Proved Theorems & Sharp Obstructions (`N0`/`N1`/`N2` honestly tagged — zero smuggling or overclaiming Scholze's open S3!).
4. Complete Verbatim Python Exact-$\mathbb{Q}$ Verifier + Mutation Suite Output.
5. Complete Verbatim Pure-`Init` Lean 4.37.1 File.
6. 5-Layer Recursive Why-Peel + T1–T4 False-Bedrock Sieve.
