/- Reading edition
Studies rational conjugators via eigenvalues on a weight basis. Computes valuations of
eigenvalues, proves powers avoid one, and gives integrality criteria for conjugators via
conjugated adjoint generators.
-/

import P.PureShimura.C.CongruenceSubgroupsAndValuations

set_option autoImplicit false
noncomputable section
namespace PureShimura2.keyEstimate.X
open Matrix PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius PureShimura2.Lattice3 PureShimura2.L PureShimura2.hwLe.natSmulCancels
open normProduct (Place2 IsBoundedIsogeny Eqv DiagonalTorsion queryKey ratMatrixToComplex)

variable {D : Datum2} {𝔱 : RationalSubspace D.n} (ρ : firstRadius D 𝔱) {p d M : ℕ} {v : Place2 p} {β δ η : SquareMatrix D.n ℚ}
theorem omega_commute_ad (x : Vec2 D.n ℂ) : ρ.ω.map Int.cast * ad D.L ℂ x = ad D.L ℂ x * ρ.ω.map Int.cast := by
  simp only [ad, Matrix.mul_sum, Matrix.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  have := congrArg (Int.castRingHom ℂ).mapMatrix (ρ.lieCenter.2.1 (Pi.single j 1))
  rw [map_mul, map_mul, show ad D.L ℤ (Pi.single j 1) = D.L.c j by ext; simp [ad, Pi.single_apply]] at this
  exact this
theorem pow_mulVec_eigenvector {A : SquareMatrix D.n ℂ} {x : Vec2 D.n ℂ} {l : ℂ} (h : A *ᵥ x = l • x) (m : ℕ) : (A ^ m) *ᵥ x = l ^ m • x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']
theorem all {ι : Type} (e : Module.Basis ι ℂ (Vec2 D.n ℂ)) (A : SquareMatrix D.n ℂ) (W : Submodule ℂ (Vec2 D.n ℂ)) (h : ∀ j, A *ᵥ e j ∈ W) (z) :
    A *ᵥ z ∈ W := (Submodule.span_le (p := W.comap A.mulVecLin)).2 (Set.range_subset_iff.2 h) (e.mem_span z)
theorem tags_mulVec_comm (α : SquareMatrix D.n ℚ) (x) : permutationTags (countable_algebraicClosure_rat (α *ᵥ x)) = ratMatrixToComplex α *ᵥ permutationTags (countable_algebraicClosure_rat x) := (congrArg permutationTags (realMatrix_mulVec_cast α x)).symm.trans (complexify_action_mulVec α _)
theorem castMatrix_smul2 (t : ℚ) (x : SquareMatrix D.n ℚ) : ratMatrixToComplex (t • x) = (t : ℂ) • ratMatrixToComplex x := Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem degree_blockSum_ge {f : Fin 3 → ℂ} (h : f 1 = 1) (h' : f 0 * f 2 = 1) {a b} (n : a ≠ b) (e : f a = f b) (c) : f c ^ 2 = 1 := by
  have : f 0 = f 2 := by fin_cases a <;> fin_cases b <;> simp_all [eq_comm (a := (1 : ℂ))]
  fin_cases c <;> simp_all [pow_two]
theorem prime_smul_integral_of_height (hp : p.Prime) (c : d.Coprime p) (h : IsBoundedIsogeny D D (d * p) β) : MultiIndex2 v.V.toSubring ((p : ℂ) • ratMatrixToComplex β) := by
  have := (denominator_smul_integral h).smul (coprime_nat_inv_mem (v := v) hp c).2
  rwa [Nat.cast_mul, mul_smul, inv_smul_smul₀ (coprime_nat_inv_mem (v := v) hp c).1] at this
theorem exists_diagonal_eigenvalues (hk : IsBoundedIsogeny D D d δ) (f : ∀ a ∈ 𝔱, δ *ᵥ a = a) : ∃ x : _ → ℂ, (∀ j, ratMatrixToComplex δ *ᵥ ρ.e j = x j • ρ.e j) ∧
    ∀ τ, x (τ, 1) = 1 ∧ x (τ, 0) * x (τ, 2) = 1 := by
  have o : ∀ τ, ratMatrixToComplex δ *ᵥ ρ.e (τ, 1) = ρ.e (τ, 1) := fun τ => (Submodule.span_le (p := LinearMap.eqLocus (ratMatrixToComplex δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (tags_mulVec_comm δ a).symm.trans (by rw [f a m]; rfl)) (ρ.tor τ)
  choose x hx using IsIntegralAutomorph.automorph_fixing_middle_diagonal ρ.wt (homogeneous_rep_of_height hk) o
  refine ⟨x, hx, fun τ => ⟨smul_left_injective ℂ (ρ.e.ne_zero _) (((hx _).symm.trans (o τ)).trans (one_smul _ _).symm), ?_⟩⟩
  obtain ⟨⟨s, c⟩, n⟩ : ∃ b, ρ.e (τ, 0) ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ ρ.e b ≠ 0 := by_contra fun z => ρ.e.ne_zero (τ, 0)
    (eq_zero_of_vecMul_eq_zero (killing_det_ne_zero D.mem) (dotProduct_eq_zero _ fun y => by
      rw [← dotProduct_mulVec, ← ρ.e.sum_repr y]; simp only [mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul,
        fun b => not_not.1 (not_exists.1 z b), smul_zero, Finset.sum_const_zero]))
  have k := killing_ad_mulVec_left (L := D.L) (ρ.e (τ, 1)) (ρ.e (τ, 0)) (ρ.e (s, c))
  rw [ρ.wt, ρ.wt, smul_dotProduct, mulVec_smul, dotProduct_smul, ← neg_smul] at k
  have k := mul_right_cancel₀ n k
  obtain ⟨rfl, rfl⟩ : τ = s ∧ c = 2 := by
    by_cases e : τ = s
    · refine ⟨e, Fin.ext (Nat.cast_injective (R := ℂ) ?_)⟩
      rw [ite_eq_left rfl, ite_eq_left e] at k
      simp only [Fin.val_zero, Nat.cast_zero, Fin.val_two, Nat.cast_ofNat] at k ⊢
      linear_combination -k
    · simp [e] at k
  have := congrArg (fun X => ρ.e (τ, 0) ⬝ᵥ X *ᵥ ρ.e (τ, 2)) ((homogeneous_rep_of_height hk).killingMatrix2 (ratMatrix_mul_inv_of_isogeny hk))
  simp only [← mulVec_mulVec] at this
  rw [dotProduct_mulVec, vecMul_transpose, hx, hx, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_smul] at this
  exact mul_right_cancel₀ n (this.trans (one_mul _).symm)
theorem eigenvalue_valuation_eq {σ} {x : _ → ℂ} (h : DiagonalTorsion v 𝔱 M (ρ.e (σ, 1)) δ) (e : ∀ j, ratMatrixToComplex δ *ᵥ ρ.e j = x j • ρ.e j) (j) :
    v.V.valuation (x j) = v.V.valuation p ^ (if σ = j.1 then 1 - (j.2.1 : ℤ) else 0) :=
  h.2.2.2 _ _ _ (ρ.e.ne_zero j) ((ρ.wt σ j).trans (by split_ifs <;> simp)) (e j)
theorem eigenvalue_pow_ne_one {σ} {x : _ → ℂ} (h : DiagonalTorsion v 𝔱 M (ρ.e (σ, 1)) δ) (e : ∀ j, ratMatrixToComplex δ *ᵥ ρ.e j = x j • ρ.e j) {N : ℕ} (o : 0 < N)
    {c : Fin 3} (n : c ≠ 1) : x (σ, c) ^ N ≠ 1 := fun z => by
  have := congrArg v.V.valuation z
  rw [map_pow, map_one, pow_eq_one_iff_of_nonneg zero_le o.ne', eigenvalue_valuation_eq ρ h e, ite_eq_left rfl, zpow_eq_one_iff_right₀ zero_le v.lt.ne] at this
  exact n (Fin.ext (by simp only [Fin.val_one] at this ⊢; omega))
theorem gateVarIndex_middle (σ) : GateVarIndex 𝔱 (ρ.e (σ, 1)) := ⟨Submodule.span_mono (by rintro _ ⟨a, m, rfl⟩; exact ⟨_, cast_mem_realSpan m, rfl⟩) (ρ.tor σ), fun x l n e =>
  by_contra fun z => n (ρ.e.repr.injective (Finsupp.ext fun j => (IsIntegralAutomorph.repr_eq_zero_of_eigenvalue_ne ρ.e (ρ.wt σ) e fun q => z
    ⟨if σ = j.1 then 1 - (j.2.1 : ℤ) else 0, q.symm.trans (by split_ifs <;> simp)⟩).trans (by simp)))⟩
theorem false_of_trivial_eigenvalues (hFlat12 : D.IsMinimalLie ⊤ D.y₀) {ι : Type} (g : ι → SquareMatrix D.n ℚ) (x : ι → _ → ℂ) (e : ∀ i j, ratMatrixToComplex (g i) *ᵥ ρ.e j = x i j • ρ.e j)
    (n : ∀ j, ∃ i, ∀ c, c ≠ 1 → x i (ρ.J j, c) ≠ 1) (τ) (h : ∀ i c, x i (τ, c) = 1) : False := by
  let Ω : SquareMatrix D.n ℂ := ρ.ω.map Int.cast - ρ.a τ • 1
  have eΩ : ∀ j, Ω *ᵥ ρ.e j = (ρ.a j.1 - ρ.a τ) • ρ.e j := fun j => by
    rw [sub_mulVec, ρ.lieCenter.2.2, smul_mulVec, one_mulVec, sub_smul]
  have e' : ∀ i j, (ratMatrixToComplex (g i) - 1) *ᵥ ρ.e j = (x i j - 1) • ρ.e j := fun i j => by rw [sub_mulVec, e, one_mulVec, sub_smul, one_smul]
  let R := LinearMap.range Ω.mulVecLin
  let U : RationalSubspace D.n := (R.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _)
  have c : ∀ y : Vec2 D.n ℚ, permutationTags (countable_algebraicClosure_rat y) = Rat.castHom ℂ ∘ y := fun y => funext fun _ => Complex.ofReal_ratCast _
  have u : ∀ y, y ∈ U ↔ permutationTags (countable_algebraicClosure_rat y) ∈ R := fun y => c y ▸ Iff.rfl
  have b : ∀ j, Pi.basisFun ℂ _ j = permutationTags (countable_algebraicClosure_rat (Pi.single j 1 : Vec2 D.n ℚ)) := fun j => funext fun a => by
    simp [c, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
  have s : ∀ i z, (ratMatrixToComplex (g i) - 1) *ᵥ z ∈ degreeBlock U := fun i => all (Pi.basisFun ℂ _) _ _ fun j => by
    have q : ratMatrixToComplex (g i - 1) = ratMatrixToComplex (g i) - 1 := (map_sub (Rat.castHom ℂ).mapMatrix _ _).trans (congrArg _ rat_cast_single_one)
    rw [b, ← q, ← tags_mulVec_comm]
    refine Submodule.subset_span ⟨_, (u _).2 ?_, rfl⟩
    rw [tags_mulVec_comm, q]
    refine all ρ.e _ _ (fun ⟨σ, a⟩ => ?_) _
    rw [e']
    by_cases o : σ = τ
    · rw [o, h, sub_self, zero_smul]; exact zero_mem _
    · exact R.smul_mem _ ((R.smul_mem_iff (sub_ne_zero.2 (ρ.lieCenter.1.ne o))).1 ⟨_, eΩ (σ, a)⟩)
  have t := hFlat12.2 U (fun y _ y' m => (u _).2 (by
    obtain ⟨z, f⟩ := (u _).1 m
    refine ⟨ad D.L ℂ (permutationTags (countable_algebraicClosure_rat y)) *ᵥ z, ?_⟩
    rw [tags_mulVec_comm, ← f, show ratMatrixToComplex (ad D.L ℚ y) = _ from ad_map_ringHom (Rat.castHom ℂ) y, ← c, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
      mulVec_mulVec, sub_mul, mul_sub, omega_commute_ad, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])) (by
    rintro _ ⟨-, z, rfl⟩
    have := all ρ.e (ad D.L ℂ (Complex.I • permutationTags D.y₀)) (degreeBlock U) (fun ⟨σ, a⟩ => by
      rw [ρ.reduction_main2, ad_sum, sum_mulVec]
      refine sum_mem fun j _ => ?_
      rw [ρ.wt]
      split_ifs with o
      · obtain ⟨i, n⟩ := n j
        obtain rfl : ρ.J j = σ := o
        by_cases q : a = 1
        · simp [q]
        · exact Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ (sub_ne_zero.2 (n a q))).1 (e' i _ ▸ s i _))
      · simp) (permutationTags z)
    rw [ad_smul, smul_mulVec, Submodule.smul_mem_iff _ Complex.I_ne_zero, ad_complexify, ← complexify_mulVec2] at this
    exact mem_real_span_iff_rho_add_central.2 fun φ => mem_rationalSpan_iff_forall_functional.1 this (φ ∘ₗ Complex.reLm.restrictScalars ℚ))
  obtain ⟨z, f⟩ := all (Pi.basisFun ℂ _) 1 R (fun j => by rw [one_mulVec, b]; exact (u _).1 (t trivial)) (ρ.e (τ, 0))
  simpa [show Ω *ᵥ z = _ from f] using IsIntegralAutomorph.norm_charpoly_root_le ρ.e eΩ z (τ, 0)
theorem exists_galois_conjugate {S : Set (SquareMatrix D.n ℚ)} (sp : ∀ x, ad D.L ℚ x ∈ Submodule.span ℚ S) {A : SquareMatrix D.n ℂ} {h : Vec2 D.n ℂ}
    (f : ∀ s ∈ S, A *ᵥ ratMatrixToComplex s *ᵥ h = ratMatrixToComplex s *ᵥ h) (x : Vec2 D.n ℂ) : A *ᵥ ad D.L ℂ x *ᵥ h = ad D.L ℂ x *ᵥ h := by
  have k : ∀ s ∈ Submodule.span ℚ S, A *ᵥ ratMatrixToComplex s *ᵥ h = ratMatrixToComplex s *ᵥ h := fun s m => by
    induction m using Submodule.span_induction with
    | mem x m => exact f x m
    | zero => simp
    | add x y _ _ a b => rw [show ratMatrixToComplex (x + y) = ratMatrixToComplex x + ratMatrixToComplex y from map_add (Rat.castHom ℂ).mapMatrix x y, add_mulVec, mulVec_add, a, b]
    | smul t x _ a => rw [castMatrix_smul2, smul_mulVec, mulVec_smul, a]
  simp only [ad, sum_mulVec, mulVec_sum, smul_mulVec, mulVec_smul]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  rw [← map_ratCast_intCast, show queryKey (D.L.c j) = ad D.L ℚ (Pi.single j 1) by simp [ad, Pi.single_apply]]
  exact k _ (sp _)
theorem cut2 (hp : p.Prime) (c : M.Coprime p) {r : ℕ} (hr : r.Prime) (b : IsBoundedIsogeny D D p β) (h : PrimePowerDegreeLevelOne D r M η)
    (m : MultiIndex2 v.V.toSubring (ratMatrixToComplex (β * η * β⁻¹))) : PrimePowerDegreeLevelOne D r M (β * η * β⁻¹) := by
  obtain ⟨⟨j, h⟩, k, A, e⟩ := h
  obtain ⟨-, b1, -, -, ⟨B, b2⟩, B', hBPrime⟩ := absoluteHeight_iff.1 b
  obtain ⟨M0, Mi⟩ := coprime_nat_inv_mem (v := v) hp c
  have hMNeZero : (M : ℚ) ≠ 0 := by exact_mod_cast M0
  obtain ⟨Z, z⟩ := integral_of_monic_relation (v := v) hp (α := (M : ℚ)⁻¹ • (r : ℚ) ^ k • (β * η * β⁻¹ - 1)) (fun x y => by
    simpa [one_apply, apply_ite (Rat.cast : ℚ → ℂ)] using ((m.sub2 .one2).smul (pow_mem (natCast_mem _ r) k)).smul Mi x y) 2 ⟨B * A * B', by
      rw [intMatrixToRat_mul, intMatrixToRat_mul, b2, hBPrime, (eq_inv_smul_iff₀ hMNeZero).2 e.symm]
      simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_one, b1]
      module⟩
  have q : Eqv r M (β * η * β⁻¹) 1 := ⟨k, Z, by rw [z, smul_inv_smul₀ hMNeZero]⟩
  obtain ⟨_, _, a⟩ := exists_p_power_integral_of_eqv (castMatrix_one3 ▸ q : Eqv r M _ (queryKey 1))
  exact ⟨exists_prime_pow_height hr (isogeny_trans (isogeny_trans b h) (admissible_inv b)) a, q⟩
def IsAdjointIntertwiner (v : Place2 p) (σ : Fin ρ.r) (β : SquareMatrix D.n ℚ) : Prop := (∃ d : ℕ, d.Coprime p ∧ IsBoundedIsogeny D D (d * p) β) ∧
  MultiIndex2 v.V.toSubring ((ρ.ω.map Int.cast - ρ.a σ • 1) * ratMatrixToComplex β) ∧ ¬ MultiIndex2 v.V.toSubring (ratMatrixToComplex β)
variable (k : (killingMatrix2 D.L ℂ).det⁻¹ ∈ v.V)
include k
theorem inv4 (h : IsBoundedIsogeny D D d β) (m : MultiIndex2 v.V.toSubring (ratMatrixToComplex β)) : MultiIndex2 v.V.toSubring (ratMatrixToComplex β⁻¹) :=
  hcAux7 k (killing_mul_inv_eq_transpose h ▸ MultiIndex2.mul (fun i j => m j i) integralMatrix_killingMatrix)
theorem integral_of_conj_ad_integral (h : IsBoundedIsogeny D D d β) (m : ∀ i, MultiIndex2 v.V.toSubring (ratMatrixToComplex β⁻¹ * ratMatrixToComplex (ad D.L ℚ (Pi.single i 1)) * ratMatrixToComplex β)) : MultiIndex2 v.V.toSubring (ratMatrixToComplex β) := by
  refine inv_inv_of_height h ▸ inv4 k (admissible_inv h) (hcAux7 k fun i j => ?_)
  have e := m j
  rw [show ratMatrixToComplex (ad D.L ℚ _) = _ from ad_map_ringHom (Rat.castHom ℂ) _, ← (homogeneous_rep_of_height (admissible_inv h)).ad_mulVec_eq_conj (inv_mul_cancel_of_height h),
    show Rat.castHom ℂ ∘ Pi.single j 1 = Pi.single j 1 from funext fun a => by simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]] at e
  rw [show (killingMatrix2 D.L ℂ * ratMatrixToComplex β⁻¹) i j = Pi.single i 1 ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ ratMatrixToComplex β⁻¹ *ᵥ Pi.single j 1 by simp [mul_apply, mulVec, dotProduct, Pi.single_apply], killing_eq_trace_ad_mul]
  refine sum_mem fun y _ => (MultiIndex2.ad fun z => ?_).mul e y y
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
open IsLocalRing in
theorem exists_finset_card_le_succ_adjointIntertwiner (hkLe3 : isotropic_rank_one_pair_orthogonal_mod_sq) (finiteness_branch_of_auxiliary_results : isotropic_lines_card_le_succ) {E E' : SquareMatrix D.n ℂ} {t : Fin D.n ≃ Fin ρ.r × Fin 3} (i : E' * E = 1)
    (hCenterAux2 : ρ.ω.map Int.cast = E * diagonal ((fun j => ρ.a j.1) ∘ t) * E') (a : MultiIndex2 v.V.toSubring E) (a' : MultiIndex2 v.V.toSubring E')
    (u : ∀ σ τ, (ρ.a σ - ρ.a τ)⁻¹ ∈ v.V) (hp : p.Prime) (p2 : p ≠ 2) (σ) : ∃ (S : Finset (Vec2 D.n (ZMod p))) (related2 : SquareMatrix D.n ℚ → _ → Prop),
      S.card ≤ p + 1 ∧ (∀ β, IsAdjointIntertwiner ρ v σ β → ∃ s ∈ S, related2 β s) ∧ ∀ β β' s, related2 β s → related2 β' s → MultiIndex2 v.V.toSubring (ratMatrixToComplex (β⁻¹ * β')) := by
  classical
  have am : ∀ σ, ρ.a σ ∈ v.V := fun σ => by
    have : ρ.a (t (t.symm (σ, 0))).1 ∈ _ := (diagonal_conj_integral_iff i a a').1 (hCenterAux2 ▸ map_ratCast_intCast ρ.ω ▸ integral_castMatrix ρ.ω) _
    rwa [t.apply_symm_apply] at this
  have l := v.lt
  have nu : ∀ {x : ℂ}, x ≠ 0 → x⁻¹ ∈ v.V → ¬ v.V.valuation x < 1 := fun n m h => by simpa [n] using scaleChain m h
  have := Fact.mk hp
  have := tailWittPolynomial (v := v) hp
  let ι := ZMod.castHom (dvd_refl p) (ResidueField v.V)
  let a₀ := fun τ => (⟨_, am τ⟩ : v.V)
  let E₀ : SquareMatrix D.n v.V := of fun x y => ⟨_, a x y⟩
  let E₁ : SquareMatrix D.n v.V := of fun x y => ⟨_, a' x y⟩
  have inj := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := v.V.subtype) Subtype.val_injective
  have i₀ : E₁ * E₀ = 1 := inj (Matrix.map_mul.trans (i.trans (Matrix.map_one _ rfl rfl).symm))
  have e₀ : ρ.ω.map Int.cast = E₀ * diagonal (fun j => a₀ (t j).1) * E₁ := inj (hCenterAux2.trans (by
    simp only [Matrix.map_mul, diagonal_map (map_zero _)]; rfl))
  have hKillingDetCast : ∀ (R : Type) [CommRing R], (killingMatrix2 D.L R).det = (killingMatrix2 D.L ℤ).det := fun R _ => (Int.cast_det _).symm
  obtain ⟨W, hWBound, hWSpec, hMemWOfEq⟩ := exists_small_nondegenerate_subspace ι (ω := ρ.ω.map Int.cast) (E := E₀.map (residue _)) (E' := E₁.map (residue _))
    (a := fun j => residue _ (a₀ (t j).1)) (residue _ (a₀ σ)) (by rw [← Matrix.map_mul, i₀, Matrix.map_one _ (map_zero _) (map_one _)])
    (by rw [← diagonal_map (map_zero _), ← Matrix.map_mul, ← Matrix.map_mul, ← e₀]; ext; simp)
    ((Fintype.card_le_of_injective (fun j => (t j.1).2) fun x y e => by
      have s : ∀ x : {j // residue _ (a₀ (t j).1) = residue _ (a₀ σ)}, (t x.1).1 = σ := fun x => by_contra fun n =>
        nu (sub_ne_zero.2 (ρ.lieCenter.1.ne n)) (u _ _) ((residue_eq_zero_iff10 (a₀ _ - a₀ σ)).1 (by rw [map_sub, x.2, sub_self]))
      exact Subtype.ext (t.injective (Prod.ext ((s x).trans (s y).symm) e))).trans_eq (Fintype.card_fin 3))
    (killing_transpose_omega ρ _) (fun z => nu (killing_det_ne_zero D.mem) k (by
      obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((hKillingDetCast _).symm.trans z)
      rw [hKillingDetCast, e, Int.cast_mul, Int.cast_natCast]; exact scaleChain (intCast_mem _ m) l))
  obtain ⟨ln, S, s1, s2⟩ := finiteness_branch_of_auxiliary_results _ p _ W p2 killing_matrix_transpose hWBound hWSpec
  have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hScaleCompat : ∀ {B B' : SquareMatrix D.n ℤ} {β β'} {d d' : ℕ}, queryKey B = ((d * p : ℕ) : ℚ) • β → queryKey B' = ((d' * p : ℕ) : ℚ) • β' →
      queryKey (Bᵀ * killingMatrix2 D.L ℤ * B') = (p ^ 2 : ℚ) • ((d * d' : ℕ) : ℚ) • (βᵀ * killingMatrix2 D.L ℚ * β') := fun {B B' β β' d d'} e e' => by
    rw [intMatrixToRat_mul, intMatrixToRat_mul, show queryKey Bᵀ = (queryKey B)ᵀ from rfl, e, e', transpose_smul, smul_mul_assoc, smul_mul_smul_comm, smul_smul]
    exact congrArg₂ _ (by push_cast; ring) rfl
  refine ⟨S, fun β s => ∃ d : ℕ, d.Coprime p ∧ IsBoundedIsogeny D D (d * p) β ∧ ∃ B, queryKey B = ((d * p : ℕ) : ℚ) • β ∧ sameValueAt (p ^ 2) (Bᵀ * killingMatrix2 D.L ℤ * B) 0 ∧
    ∃ u : Vec2 D.n (ZMod p), u ≠ 0 ∧ B.map Int.cast = vecMulVec s u, s1, fun β ⟨⟨d, co, b⟩, e, n⟩ => ?_, ?_⟩
  · obtain ⟨-, b1, b2, -, ⟨B, eB⟩, -⟩ := absoluteHeight_iff.1 b
    have o : Bᵀ * killingMatrix2 D.L ℤ * B = (p : ℤ) ^ 2 • (d * d : ℤ) • killingMatrix2 D.L ℤ := intMatrixToRat_injective (by
      rw [hScaleCompat eB eB, L.harm.killingMatrix2 b2.1 b1, castMatrix_zsmul, castMatrix_zsmul]; push_cast; rfl)
    let x := fun j i => (B i j : ZMod p)
    have x0 : ∀ j j', x j ⬝ᵥ killingMatrix2 D.L (ZMod p) *ᵥ x j' = 0 := fun j j' => by
      simpa [mul_apply, mulVec, dotProduct, killingMatrix2, x, -zsmul_eq_mul] using
        congrArg (Int.cast : ℤ → ZMod p) (congrFun₂ ((mul_assoc Bᵀ _ B).symm.trans o :) j j')
    have hBMap : B.map Int.cast = (p : ℂ) • (d : ℂ) • ratMatrixToComplex β := (map_ratCast_intCast B).symm.trans (eB ▸ Matrix.ext fun _ _ => by simp [mul_assoc, mul_left_comm])
    have hXMemW : ∀ j, x j ∈ W := fun j => hMemWOfEq _ (funext fun y => by
      have := (residue_eq_zero_iff10 ((((ρ.ω * B) y j : ℤ) : v.V) - a₀ σ * ((B y j : ℤ) : v.V))).2 (Eq.trans_lt (congrArg _ (by
        have : (ρ.ω.map Int.cast * B.map Int.cast - ρ.a σ • B.map Int.cast : SquareMatrix D.n ℂ) =
            (p : ℂ) • (d : ℂ) • ((ρ.ω.map Int.cast - ρ.a σ • 1) * ratMatrixToComplex β : SquareMatrix D.n ℂ) := by
          rw [← mul_smul_comm, ← mul_smul_comm, ← hBMap, sub_mul, smul_mul_assoc, one_mul]
        simpa [mul_apply, a₀] using congrFun₂ this y j)) (scaleChain (e.smul (natCast_mem _ d) y j) l))
      simpa [mul_apply, mulVec, dotProduct, x, sub_eq_zero] using this)
    obtain ⟨j, x1⟩ : ∃ j, x j ≠ 0 := by_contra fun z => n fun y j => by
      obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrFun (not_not.1 (not_exists.1 z j)) y)
      have := mul_mem (coprime_nat_inv_mem (v := v) hp co).2 (intCast_mem _ m)
      rwa [mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (show (p : ℂ) * m = p * (d * ratMatrixToComplex β y j) by simpa [e] using congrFun₂ hBMap y j),
        inv_mul_cancel_left₀ (coprime_nat_inv_mem (v := v) hp co).1] at this
    obtain ⟨s, m, c, e⟩ := s2 _ (hXMemW j) (x0 j j) x1
    choose c' e' using fun j' => ln _ (hXMemW j) _ (hXMemW j') x1 (x0 j j) (x0 j j') (x0 j' j')
    have z : ∀ j' y, x j' y = s y * (c' j' * c) := fun j' y => by rw [e' j', e]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    exact ⟨s, m, d, co, b, B, eB, fun y y' => ⟨d * d * killingMatrix2 D.L ℤ y y', by simp [o, -zsmul_eq_mul]⟩, fun j => c' j * c,
      fun q => x1 (funext fun y => by rw [z, show c' j * c = 0 from congrFun q j, mul_zero]; rfl), Matrix.ext fun y j' => z j' y⟩
  rintro β β' s ⟨d, co, h, B, e, b⟩ ⟨d', hCoprime, -, B', e', b'⟩
  choose Z z using hkLe3 _ p _ B B' s hp p2 killing_matrix_transpose (by rintro _ (rfl | rfl); exacts [b, b'])
  have o : queryKey (of Z) = ((d * d' : ℕ) : ℚ) • (βᵀ * killingMatrix2 D.L ℚ * β') := Matrix.ext fun x y => mul_left_cancel₀ (pow_ne_zero 2 p0) (by
    simpa using (congrArg (Int.cast : ℤ → ℚ) ((z x y).symm.trans (sub_zero _))).trans (congrFun₂ (hScaleCompat e e') x y))
  refine hcAux7 k ?_
  obtain ⟨d0, d1⟩ := coprime_nat_inv_mem (v := v) hp (co.mul_left hCoprime)
  have := (integral_castMatrix (S := v.V.toSubring) (of Z)).smul d1
  rwa [o, castMatrix_smul2, Rat.cast_natCast, inv_smul_smul₀ d0, rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec, show ratMatrixToComplex (killingMatrix2 D.L ℚ) = killingMatrix2 D.L ℂ from Matrix.ext fun _ _ => Rat.cast_intCast _,
    show ratMatrixToComplex βᵀ = (ratMatrixToComplex β)ᵀ from rfl, ← killing_mul_inv_eq_transpose h, mul_assoc, ← rat_cast_int_matrix_mulVec] at this

end PureShimura2.keyEstimate.X
