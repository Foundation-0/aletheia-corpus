import Ising.PaperII.MagneticField.NormalForms.Rank

/-!
# Stage ExAM: the dense inverse

Proofs for `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`,
subsection `field:app-dense` (tex l.4062-4072 and l.4083).

* `exAM_AL_decomp`: `A_L = C_L - 2q 𝖫` over every commutative ring, entrywise from the explicit
  form `exAL_AL_apply` of `A_L`.
* `exAM_dense_remainder`: the exact resolvent expansion
  `A_L⁻¹ = ∑_{a<p} (2q)^a (C_L⁻¹ 𝖫)^a C_L⁻¹ + (2q)^p (C_L⁻¹ 𝖫)^p A_L⁻¹` over `R⟦v, q⟧`
  (from the general matrix identity `exAM_dn_resolvent`).
* `exAM_dense_inverse`: equation `field:dense-inverse`; modulo `2^p` the remainder vanishes
  because `(2q)^p = 0` in `R_p⟦v, q⟧` (`exAM_dn_two_pow`).
* `exAM_chain_expand`: the entries of `(C_L⁻¹ 𝖫)^a C_L⁻¹` as sums over the insertion
  configurations `exAM_insSet L a` of products of `a + 1` entries of `C_L⁻¹` (induction on `a`,
  peeling one factor `C_L⁻¹ 𝖫` from the left: `exAM_dn_mul_Lt_mul`, `exAM_dn_chain_cons`).
* `exAM_entry_expand`: the expansion of an entry of `A_L⁻¹` modulo `2^p` into links, from the
  rank-one identity `exAM_CLp_inv_apply` and the expansion `exAM_dn_prod_sub` of a product of
  differences.
-/

set_option autoImplicit false

open Finset Matrix

namespace Ising3D

/-! ### The decomposition and the resolvent expansion -/

/-- `A_L = C_L - 2q 𝖫` (tex l.4066), over every commutative ring. -/
theorem exAM_AL_decomp (R : Type*) [CommRing R] {L : ℕ} [NeZero L] (v q : R) :
    exAL_AL R L v q = exAM_CL R L v q - (2 * q) • exAM_Lt R L := by
  ext x y
  simp only [exAM_CL, exAM_BL, exAM_Aloc, exAM_Ds, exAM_Lt, exAM_u, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
    Matrix.of_apply, smul_eq_mul]
  rw [exAL_AL_apply R v q x y, exAL_AL_apply R v 0 x y]
  by_cases hx : exAL_label x = 13
  · by_cases hy : exAL_label y = 13
    · rcases lt_trichotomy (exAL_ckey L (exAL_site x)) (exAL_ckey L (exAL_site y)) with h | h | h
      · have hne : x ≠ y := fun h' ↦ by
          rw [h'] at h
          exact lt_irrefl _ h
        simp only [hx, hy, h, not_lt_of_gt h, hne, ↓reduceIte, and_self, and_false]
        ring
      · have hxy : x = y := exAL_vtx_ext (exAL_ckey_injective L h) (hx.trans hy.symm)
        subst hxy
        simp only [hx, lt_irrefl, ↓reduceIte, and_false]
        ring
      · have hne : x ≠ y := fun h' ↦ by
          rw [h'] at h
          exact lt_irrefl _ h
        simp only [hx, hy, h, not_lt_of_gt h, hne, ↓reduceIte, and_self, and_false]
        ring
    · have hne : x ≠ y := fun h' ↦ hy (h' ▸ hx)
      simp only [hx, hy, hne, ↓reduceIte, false_and, and_false]
      ring
  · simp only [hx, ↓reduceIte, false_and]
    split_ifs <;> ring

/-- The resolvent expansion: if `A = C - t 𝖫`, `A Ai = 1` and `Ci C = 1`, then
`Ai = ∑_{a<p} t^a (Ci 𝖫)^a Ci + t^p (Ci 𝖫)^p Ai` for every `p`. -/
theorem exAM_dn_resolvent {n S : Type*} [Fintype n] [DecidableEq n] [CommRing S]
    (A C Lm Ai Ci : Matrix n n S) (t : S) (hA : A * Ai = 1) (hC : Ci * C = 1)
    (h : A = C - t • Lm) (p : ℕ) :
    Ai = (∑ a ∈ range p, t ^ a • ((Ci * Lm) ^ a * Ci)) + t ^ p • ((Ci * Lm) ^ p * Ai) := by
  have h1 : Ai = Ci + t • (Ci * Lm * Ai) := by
    have h2 : t • Lm = C - A := by rw [h]; abel
    have h3 : t • (Ci * Lm * Ai) = Ci * (t • Lm) * Ai := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [h3, h2, Matrix.mul_sub, Matrix.sub_mul, hC, Matrix.one_mul, Matrix.mul_assoc, hA,
      Matrix.mul_one]
    abel
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have h4 : t ^ p • ((Ci * Lm) ^ p * Ci) + t ^ (p + 1) • ((Ci * Lm) ^ (p + 1) * Ai) =
        t ^ p • ((Ci * Lm) ^ p * Ai) := by
      conv_rhs => rw [h1]
      rw [Matrix.mul_add, smul_add, Matrix.mul_smul, smul_smul, ← pow_succ, pow_succ (Ci * Lm),
        Matrix.mul_assoc, Matrix.mul_assoc]
    rw [h4]
    exact ih

/-- The exact form of equation `field:dense-inverse` over `R⟦v, q⟧`, for every commutative ring
`R` and every `p`:
`A_L⁻¹ = ∑_{a<p} (2q)^a (C_L⁻¹ 𝖫)^a C_L⁻¹ + (2q)^p (C_L⁻¹ 𝖫)^p A_L⁻¹`. -/
theorem exAM_dense_remainder (R : Type*) [CommRing R] (L : ℕ) [NeZero L] (p : ℕ) :
    (exAL_AL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0) (MvPowerSeries.X 1))⁻¹ =
      (∑ a ∈ range p, (2 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) ^ a •
        (((exAM_CL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0) (MvPowerSeries.X 1))⁻¹ *
            exAM_Lt (MvPowerSeries (Fin 2) R) L) ^ a *
          (exAM_CL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0) (MvPowerSeries.X 1))⁻¹)) +
      (2 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) ^ p •
        (((exAM_CL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0) (MvPowerSeries.X 1))⁻¹ *
            exAM_Lt (MvPowerSeries (Fin 2) R) L) ^ p *
          (exAL_AL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0) (MvPowerSeries.X 1))⁻¹) :=
  exAM_dn_resolvent _ _ _ _ _ _ (exAL_AL_isUnit R L).2.2.1
    (Matrix.nonsing_inv_mul _ (exAM_CL_isUnit R L)) (exAM_AL_decomp _ _ _) p

/-- In `R_p⟦v, q⟧` the series `(2q)^p` vanishes. -/
theorem exAM_dn_two_pow (p : ℕ) : (2 * MvPowerSeries.X 1 : exAM_Sp p) ^ p = 0 := by
  have h : (2 : exAM_Sp p) ^ p = 0 := by
    have h1 : (2 : exAM_Sp p) ^ p = MvPowerSeries.C (((2 ^ p : ℕ) : ZMod (2 ^ p))) := by
      rw [map_natCast]
      push_cast
      rfl
    rw [h1, ZMod.natCast_self, map_zero]
  rw [mul_pow, h, zero_mul]

/-- Equation `field:dense-inverse` (tex l.4068-4071): modulo `2^p` the inverse is exactly
`A_L⁻¹ = ∑_{a=0}^{p-1} (2q)^a (C_L⁻¹ 𝖫)^a C_L⁻¹`, an identity in `R_p⟦v, q⟧`. -/
theorem exAM_dense_inverse (p L : ℕ) [NeZero L] :
    (exAL_Ap p L)⁻¹ =
      ∑ a ∈ range p, (2 * MvPowerSeries.X 1 : exAM_Sp p) ^ a •
        (((exAM_CLp p L)⁻¹ * exAM_Ltp p L) ^ a * (exAM_CLp p L)⁻¹) := by
  have h := exAM_dense_remainder (ZMod (2 ^ p)) L p
  rw [exAM_dn_two_pow p, zero_smul, add_zero] at h
  exact h

/-! ### The entries of the chains -/

/-- A sum over the vertices of the decorated torus is a double sum over cells and labels. -/
theorem exAM_dn_sum_vtx {M : Type*} [AddCommMonoid M] (L : ℕ) [NeZero L] (F : exAL_Vtx L → M) :
    ∑ x : exAL_Vtx L, F x = ∑ r : InfraSite L, ∑ α : Fin 22, F (exAL_cell L r α) :=
  Fintype.sum_prod_type F

/-- The entries of `𝖫` on the vertices `(r, α)`, `(c, β)`. -/
theorem exAM_dn_Lt_cell (R : Type*) [CommRing R] (L : ℕ) [NeZero L] (r c : InfraSite L)
    (α β : Fin 22) :
    exAM_Lt R L (exAL_cell L r α) (exAL_cell L c β) =
      if α = 13 ∧ β = 13 ∧ exAL_ckey L c < exAL_ckey L r then 1 else 0 := rfl

/-- The entries of `P 𝖫 N`: a sum over the pairs of a row cell and an earlier column cell of the
product of the entries of `P` and `N` at the field stubs of the two cells. -/
theorem exAM_dn_mul_Lt_mul {R : Type*} [CommRing R] {L : ℕ} [NeZero L]
    (P N : Matrix (exAL_Vtx L) (exAL_Vtx L) R) (x y : exAL_Vtx L) :
    (P * exAM_Lt R L * N) x y =
      ∑ rc ∈ (univ : Finset (InfraSite L × InfraSite L)).filter
          (fun rc ↦ exAL_ckey L rc.2 < exAL_ckey L rc.1),
        P x (exAL_cell L rc.1 13) * N (exAL_cell L rc.2 13) y := by
  rw [Matrix.mul_apply, exAM_dn_sum_vtx L, Finset.sum_filter, Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h : ∀ β : Fin 22, (P * exAM_Lt R L) x (exAL_cell L c β) =
      if β = 13 then
        ∑ r : InfraSite L, if exAL_ckey L c < exAL_ckey L r then P x (exAL_cell L r 13) else 0
      else 0 := by
    intro β
    rw [Matrix.mul_apply, exAM_dn_sum_vtx L]
    by_cases hβ : β = 13
    · simp only [exAM_dn_Lt_cell, hβ, true_and, ↓reduceIte, ite_and, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [exAM_dn_Lt_cell, hβ, false_and, and_false, ↓reduceIte, mul_zero,
        Finset.sum_const_zero]
  simp only [h, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_mul]

/-- The entries of `P 𝖫 N` over `R_p⟦v, q⟧`. -/
theorem exAM_dn_mul_Ltp_mul (p : ℕ) {L : ℕ} [NeZero L]
    (P N : Matrix (exAL_Vtx L) (exAL_Vtx L) (exAM_Sp p)) (x y : exAL_Vtx L) :
    (P * exAM_Ltp p L * N) x y =
      ∑ rc ∈ (univ : Finset (InfraSite L × InfraSite L)).filter
          (fun rc ↦ exAL_ckey L rc.2 < exAL_ckey L rc.1),
        P x (exAL_cell L rc.1 13) * N (exAL_cell L rc.2 13) y :=
  exAM_dn_mul_Lt_mul P N x y

/-- The chain of `a + 1` insertions through the first insertion `rc` and the further insertions
`z` starts with the link from `x` to the field stub of the row cell of `rc`, followed by the
chain from the field stub of the column cell of `rc` through `z`. -/
theorem exAM_dn_chain_cons {S : Type*} [CommMonoid S] {L a : ℕ}
    (F : exAL_Vtx L → exAL_Vtx L → S) (x y : exAL_Vtx L) (rc : InfraSite L × InfraSite L)
    (z : Fin a → InfraSite L × InfraSite L) :
    ∏ j : Fin (a + 1 + 1), F (exAM_chainSrc x (Fin.cons rc z : Fin (a + 1) → _) j)
        (exAM_chainDst y (Fin.cons rc z : Fin (a + 1) → _) j) =
      F x (exAL_cell L rc.1 13) *
        ∏ j : Fin (a + 1), F (exAM_chainSrc (exAL_cell L rc.2 13) z j) (exAM_chainDst y z j) := by
  rw [Fin.prod_univ_succ]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h1 : exAM_chainSrc x (Fin.cons rc z : Fin (a + 1) → _) j.succ =
      exAM_chainSrc (exAL_cell L rc.2 13) z j := by
    unfold exAM_chainSrc
    rw [Fin.cons_succ]
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp only [Fin.cons_zero]
    · simp only [Fin.cons_succ]
  have h2 : exAM_chainDst y (Fin.cons rc z : Fin (a + 1) → _) j.succ = exAM_chainDst y z j := by
    unfold exAM_chainDst
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
    · rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.cons_succ]
  rw [h1, h2]

/-- The entries of `(C_L⁻¹ 𝖫)^a C_L⁻¹`: each lower-triangular insertion introduces two field
cells and a lexicographic comparison (tex l.4083). -/
theorem exAM_chain_expand (p L : ℕ) [NeZero L] (a : ℕ) (x y : exAL_Vtx L) :
    (((exAM_CLp p L)⁻¹ * exAM_Ltp p L) ^ a * (exAM_CLp p L)⁻¹) x y =
      ∑ z ∈ exAM_insSet L a, ∏ j : Fin (a + 1),
        (exAM_CLp p L)⁻¹ (exAM_chainSrc x z j) (exAM_chainDst y z j) := by
  induction a generalizing x with
  | zero =>
    have h : exAM_insSet L 0 = {Fin.elim0} := by
      ext z
      simp only [exAM_insSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ j ↦ j.elim0⟩
    rw [h, Finset.sum_singleton, pow_zero, Matrix.one_mul, Fin.prod_univ_one]
    unfold exAM_chainSrc exAM_chainDst
    rw [Fin.cons_zero, show (0 : Fin (0 + 1)) = Fin.last 0 from rfl, Fin.snoc_last]
  | succ a ih =>
    rw [pow_succ', Matrix.mul_assoc, exAM_dn_mul_Ltp_mul]
    simp only [ih, Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun pz ↦ (Fin.cons pz.1 pz.2 : Fin (a + 1) → _))
      (fun z ↦ (z 0, Fin.tail z)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨rc, z⟩ h
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
        exAM_insSet] at h ⊢
      exact fun j ↦ Fin.cases h.1 h.2 j
    · intro z h
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
        exAM_insSet] at h ⊢
      exact ⟨h 0, fun j ↦ h j.succ⟩
    · rintro ⟨rc, z⟩ _
      simp only [Fin.cons_zero, Fin.tail_cons]
    · intro z _
      exact Fin.cons_self_tail z
    · rintro ⟨rc, z⟩ _
      exact (exAM_dn_chain_cons _ x y rc z).symm

/-! ### The expansion into links -/

/-- A product of differences `∏_j (F_0(j) - t F_1(j))` over a finite index type is the sum over
the subsets `c` of the indices of `(-1)^{|c|} t^{|c|} ∏_j F_{[j ∈ c]}(j)`. -/
theorem exAM_dn_prod_sub {ι S : Type*} [Fintype ι] [DecidableEq ι] [CommRing S] (t : S)
    (F : Bool → ι → S) :
    ∏ j, (F false j - t * F true j) =
      ∑ c : Finset ι, (-1) ^ c.card * t ^ c.card * ∏ j, F (decide (j ∈ c)) j := by
  have h : ∀ j, F false j - t * F true j = -(t * F true j) + F false j := fun j ↦ by ring
  simp only [h]
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.prod_neg, Finset.prod_mul_distrib, Finset.prod_const,
    ← Finset.prod_mul_prod_compl c (fun j ↦ F (decide (j ∈ c)) j)]
  have h1 : ∏ j ∈ c, F (decide (j ∈ c)) j = ∏ j ∈ c, F true j :=
    Finset.prod_congr rfl fun j hj ↦ by rw [decide_eq_true hj]
  have h2 : ∏ j ∈ cᶜ, F (decide (j ∈ c)) j = ∏ j ∈ univ \ c, F false j := by
    rw [← Finset.compl_eq_univ_sdiff]
    exact Finset.prod_congr rfl fun j hj ↦ by rw [decide_eq_false (Finset.mem_compl.mp hj)]
  rw [h1, h2]
  ring

/-- The expansion of an entry of `A_L⁻¹` modulo `2^p` from equations `field:dense-inverse` and
`field:rank-one`: a sum over the number `a < p` of insertions, the set `c` of rank-one links
and the insertion cells `z`, of `2^a (-1)^{|c|} q^{a + |c|}` times the product of the links
(entries of `B_L⁻¹` or cell-independent terms `a_{αs} a_{sβ}`). -/
theorem exAM_entry_expand (p L : ℕ) [NeZero L] (x y : exAL_Vtx L) :
    (exAL_Ap p L)⁻¹ x y =
      ∑ ac ∈ (range p).sigma (fun a ↦ (univ : Finset (Finset (Fin (a + 1))))),
        ∑ z ∈ exAM_insSet L ac.1,
          MvPowerSeries.C ((2 : ZMod (2 ^ p)) ^ ac.1 * (-1) ^ ac.2.card) *
            MvPowerSeries.X 1 ^ (ac.1 + ac.2.card) *
            ∏ j : Fin (ac.1 + 1), exAM_link p L (decide (j ∈ ac.2))
              (exAM_chainSrc x z j) (exAM_chainDst y z j) := by
  rw [exAM_dense_inverse, Matrix.sum_apply, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.smul_apply, exAM_chain_expand, smul_eq_mul, Finset.mul_sum]
  dsimp only
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [exAM_CLp_inv_apply]
  rw [exAM_dn_prod_sub (MvPowerSeries.X 1)
    (fun r j ↦ exAM_link p L r (exAM_chainSrc x z j) (exAM_chainDst y z j)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_mul, map_pow, map_pow, map_neg, map_one, map_ofNat, mul_pow, pow_add]
  ring

end Ising3D
