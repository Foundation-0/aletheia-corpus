# Cross-Family Adversarial Guillotine (Codex ULTRA): Universal Jacobi–SNF Duality & $p=3$ Unique Prime Weighing Tower

Independently audit and attempt to FALSIFY every claim in:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave3_faraday_comb_geom/jacobi_torsion_lift/NEON_JACOBI_TORSION_LIFT.md`

**STRICT ZERO-SHARED-CODE RULE:** Do NOT import or copy code from Neon's scripts! Write a fresh standalone exact verifier `verify_jacobi_snf_guillotine.py` (pure Python stdlib `int`/exact integer Smith Normal Form, `0` floats, `0` bare `assert`s, R4 3-mode parity `-I -B`, `-I -O -B`, `-I -B -W error`).

## Claims to Independently Verify or Falsify
1. **Theorem 1 (4-Line Universal Jacobi–SNF Duality):**
   - For ANY integer matrix $G \in M_n(\mathbb{Z})$ satisfying $G^T G = m I_n$ ($m \neq 0$), and ANY subset $S \subseteq \{1,\dots,n\}$, does $\operatorname{coker}_{\mathbb{Z}_{(q)}}(G[S, S]) \cong \operatorname{coker}_{\mathbb{Z}_{(q)}}(G[\overline{S}, \overline{S}])$ hold for EVERY prime $q \nmid m$ — INCLUDING singular principal minors ($\det G[S,S] = 0$, non-zero corank!)?
   - Audit every line of the proof (especially matching free rank / nullity $\mathbb{Z}_{(q)}^r$ AND torsion elementary divisors simultaneously! Try to break it with asymmetric $G$, skew $G$, Hadamard/weighing/conference matrices, singular minors, and rectangular $G[S, T]$!).
2. **Theorem 2 ($p=3$ UNIQUE Prime Weighing Tower & Size-Independent 3-Free Torsion Cap $3^4 = 81$):**
   - Audit the proof that over $\mathbb{F}_p$, symplectic/orthogonal polar graphs $W(2k-1, p)$ and $Q^\pm(2k, p)$ produce signed adjacency / weighing identities $G^T G = p^e I$ ONLY at $p=3$ (try $p=2, 5, 7$ to break uniqueness!).
   - Verify the exact identities $W(2k-1, 3) \to -3^{2k-1} I$ and $Q^\pm(2k, 3) \to +3^{2k-2} I$, and test whether the 3-free torsion cap (`<= 3^4 = 81` or exact $\mathbb{F}_3$-rank $\le 4$ signed-graph bound) holds universally or admits counterexamples at larger $k$!
3. **Theorem 3 (Order-13 $\mathbb{F}_3$-Skew Witness):**
   - Independently construct $G$ of order 13 and check exact $G^2 = J_{13} - 13 I_{13} + 2 P_{13}$ and its exact SNF + torsion structure!
4. **Prior-Art Check (`N0`/`N1`/`N2`):** Check rigorously against Jacobi's complementary minor theorem, Newman (Integral Matrices), Stanley / Lorentz / Lorenzini (Smith Normal Form of complementary minors / orthogonal matrices over PIDs), and Brouwer–van Eijl / Seidel / Craigen (weighing matrices & polar graphs).

## Deliverable (`<=70L`)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave3_faraday_comb_geom/jacobi_torsion_lift/astra_guillotine/ASTRA_GUILLOTINE_JACOBI_SNF.md` with per-claim verdicts (`SURVIVED_SHIP_MATH0` / `SURVIVED_REFINED` / `FALSIFIED_COUNTEREXAMPLE`), novelty (`N0`/`N1`/`N2`), R4 3-mode parity receipt, and `sha256sum` of `verify_jacobi_snf_guillotine.py`.
