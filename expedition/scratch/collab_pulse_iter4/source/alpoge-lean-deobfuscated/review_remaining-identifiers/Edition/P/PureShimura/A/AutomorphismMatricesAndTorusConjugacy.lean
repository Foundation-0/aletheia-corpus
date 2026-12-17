/- Reading edition
Shows Lie automorphism matrices form a group, torus elements commute, zero weights exist,
and diagonal matrices conjugate to automorphisms lie in the torus with unit determinant
differences.
-/

import P.PureShimura.F.FactorialUnitsAndGroupMembership
import P.PureShimura.C.CorootLatticeAndWeylRepresentatives
import P.PureShimura.W.WeightProjectorAndShiftMatrixAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.OrbitResults
open Matrix LatticeModel LatticeModel.TriBits GaloisTorusUnits
open Transfer4 (WeightedLieData)
open Lie (isAutomorphismMatrix)
open FiniteGrowthAlgebra (G T)
open FiniteGrowthAlgebra.ChevalleyLocal (G_map)

variable {n l m m' p c : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {g g' k P P' P'' : SquareMatrix n A} {φ : A →+* A}
theorem isUnit_det2 (h : IsUnit g) : IsUnit g.det := (isUnit_iff_isUnit_det g).1 h
theorem isAutomorphism_mul (a : isAutomorphismMatrix H.L g) (b : isAutomorphismMatrix H.L g') : isAutomorphismMatrix H.L (g * g') := (bounded_mul4 (supported_top_iff_automorph.2 a) (supported_top_iff_automorph.2 b)).1
theorem isAutomorphism_inv (a : isAutomorphismMatrix H.L g) : isAutomorphismMatrix H.L g⁻¹ := (nonsing_inv (supported_top_iff_automorph.2 a)).1
theorem tor (γ : FiniteGrowthAlgebra.SecondAuxIndex.AdmissibleRing H A) (a : isAutomorphismMatrix H.L g) (h : ∀ i j, g i j ≠ 0 → H.wt i = H.wt j) : g ∈ T H ⊤ :=
  γ.tor a.2 (mul_nonsing_inv _ (isUnit_det2 a.1)) (fun i j e => by_contra fun z => e (sub_eq_zero.2 (h i j z))) fun _ => trivial
theorem theta_lift_bound_of_scaled_pairs {d : Fin n → A} (i j) (h : diagonal d i j ≠ 0) : H.wt i = H.wt j := by_contra fun e => h (diagonal_apply_ne _ fun z => e (z ▸ rfl))
theorem of_map_injective5 {f : A →+* B} (i : Function.Injective f) (h : L.harm H.L (g.map f)) : L.harm H.L g := fun x => Matrix.map_injective i (by
  simpa only [Matrix.map_mul, ← ad_map_ringHom, map_mulVec_comp3] using h (f ∘ x))
theorem congr_iff_map_eq {I : Ideal A} : FiniteGrowthAlgebra.EntrywiseCongrMod I g g' ↔ g.map (Ideal.Quotient.mk I) = g'.map (Ideal.Quotient.mk I) :=
  (forall₂_congr fun _ _ => Ideal.Quotient.eq.symm).trans Matrix.ext_iff
theorem map_one8 (f : A →+* B) : (1 : SquareMatrix n A).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem le_map_of_surjective (f : A →+* B) [IsLocalHom f] (s : Function.Surjective f) (h2 : IsUnit (2 : A)) :
    G H Λ (⊤ : Subring B) ≤ (G H Λ (⊤ : Subring A)).map f.mapMatrix :=
  sup_le (FiniteGrowthAlgebra.add_bound_le_pow fun ν u _ _ => by
    obtain ⟨a, e⟩ := s u
    exact ⟨_, FiniteGrowthAlgebra.T_le_G (FiniteGrowthAlgebra.torusElt_mem_T ν (u := (isUnit_of_map_unit f a (e ▸ u.isUnit)).unit) trivial trivial),
      (FiniteGrowthAlgebra.mapMatrix_tensorPow f ν _).trans (congrArg _ (Units.ext e))⟩) (FiniteGrowthAlgebra.unipotentSubmonoid_le fun i a b r _ => by
    obtain ⟨r, rfl⟩ := s r
    exact ⟨_, FiniteGrowthAlgebra.rootElt_mem_G a b trivial, FiniteGrowthAlgebra.mapMatrix_root f h2 i r⟩)
theorem torus_elements_commute {S S' : Subring A} (a : g ∈ T H S) (b : g' ∈ T H S') : g * g' = g' * g := by
  obtain ⟨_, rfl⟩ := FiniteGrowthAlgebra.exists_diagonal_of_mem_T a
  obtain ⟨_, rfl⟩ := FiniteGrowthAlgebra.exists_diagonal_of_mem_T b
  exact commute_diagonal _ _
theorem diagonal_isWeightLowerTriangular (d : Fin n → A) : isWeightTriangular H μ (diagonal d) := fun _ _ h => diagonal_apply_ne _ fun e => h.ne (e ▸ rfl)
theorem trans9 (h : Intertwining2 φ P P' g) (k : Intertwining2 φ P' P'' g') : Intertwining2 φ P P'' (g' * g) := by
  rw [Intertwining2, ← mul_assoc, k, mul_assoc, h, Matrix.map_mul, mul_assoc]
theorem symm13 (u : g * g' = 1) (h : Intertwining2 φ P P' g) : Intertwining2 φ P' P g' := by
  rw [Intertwining2, ← mul_one (_ * P'), ← u, mul_assoc, ← mul_assoc P', h, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, mul_eq_one_comm.1 u,
    map_one8, one_mul]
theorem exists_zero_weight_of_nonzero (σ : FiniteGrowthAlgebra.Std H) {i} (h : H.wt i ≠ 0) : ∃ j, H.wt j = 0 := by
  obtain ⟨a, -⟩ := Function.ne_iff.1 h
  obtain ⟨j, e⟩ := Finset.card_pos.1 (σ.rank.symm ▸ a.pos)
  exact ⟨j, (Finset.mem_filter.1 e).2⟩

section
variable {F : Type} [Field F] {O : ValuationSubring F} {s : SquareMatrix n F}
theorem exists_integral_conjugate2 (κ : isDefinedAtLevel H c) (u : IsUnit (c.factorial : O)) (lb : ∀ η ∈ T H (⊤ : Subring F), (∀ i, H.wt i ≠ 0 → ∃ b ∈ O, b * (η i i - 1) = 1) →
      ∀ g ∈ G H ⊤ (⊤ : Subring F), ∀ k ∈ G H ⊤ O.toSubring, η * g = g * k → ∃ t ∈ T H (⊤ : Subring F), ∀ i j, (t * g) i j ∈ O ∧ (t * g)⁻¹ i j ∈ O)
    (hs : s ∈ G H ⊤ ⊤) {x : SquareMatrix n O} (a : isAutomorphismMatrix H.L x) {d : Fin n → O} (v : ∀ i, H.wt i ≠ 0 → IsUnit (d i - 1))
    (e : (diagonal d).map O.subtype * s = s * x.map O.subtype) :
    ∃ t ∈ T H (⊤ : Subring F), ∃ k ∈ G H ⊤ (⊤ : Subring O), k.map O.subtype = t * s ∧ diagonal d * k = k * x := by
  obtain ⟨γ, δ⟩ := κ.std_properties F (factorial_isUnit_map u O.subtype)
  have as := γ.mem_lieAut_of_mem_G hs
  have hDiagMem2 : (diagonal d).map O.subtype ∈ T H ⊤ := tor δ (by
    rw [← mul_nonsing_inv_cancel_right s (Matrix.map _ _) (isUnit_det2 as.1), e]; exact isAutomorphism_mul (isAutomorphism_mul as (isAutomorphism_map a _)) (isAutomorphism_inv as)) (by
    rw [diagonal_map (map_zero _)]; exact theta_lift_bound_of_scaled_pairs)
  have hLoc := κ.loc O u x a F O.subtype (by
    rw [← nonsing_inv_mul_cancel_left s (Matrix.map _ _) (isUnit_det2 as.1), ← e]; exact mul_mem (inv_mem7 γ.toTaggedIndex hs) (mul_mem (FiniteGrowthAlgebra.T_le_G hDiagMem2) hs))
  obtain ⟨t, ht, h⟩ := lb _ hDiagMem2 (fun i z => let ⟨b, w⟩ := (v i z).exists_left_inv
    ⟨b, b.2, by simpa using congrArg O.subtype w⟩) s hs _ (G_map O.subtype (κ.std_properties O u).1.two (fun a _ => a.2) hLoc) e
  have hMulMem := mul_mem (FiniteGrowthAlgebra.T_le_G ht) hs
  have hGammaApp := γ.mem_lieAut_of_mem_G hMulMem
  have i := O.subtype_injective
  refine ⟨t, ht, of fun i j => ⟨_, (h i j).1⟩, κ.loc O u _ ⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse
    (B := of fun i j => ⟨_, (h i j).2⟩) (Matrix.map_injective i ?_)), of_map_injective5 i hGammaApp.2⟩ F O.subtype hMulMem, rfl, Matrix.map_injective i ?_⟩
  · exact Matrix.map_mul.trans ((mul_nonsing_inv _ (isUnit_det2 hGammaApp.1)).trans (map_one8 _).symm)
  · refine Matrix.map_mul.trans (Eq.trans ?_ Matrix.map_mul.symm)
    change _ * (t * s) = t * s * _
    rw [← mul_assoc, torus_elements_commute hDiagMem2 ht, mul_assoc, e, mul_assoc]
end
theorem diagonal_mem_torus_of_conj [IsLocalRing A] [IsDomain B] (κ : isDefinedAtLevel H c) (u : IsUnit (c.factorial : A)) {I : Ideal A} (m : I.IsMaximal) {ι : A →+* B}
    (i : Function.Injective ι) {ρ : B →+* A ⧸ I} (r : ρ.comp ι = Ideal.Quotient.mk I)
    (reg : ∀ t₀ ∈ T H (⊤ : Subring A), (∀ i, H.wt i ≠ 0 → IsUnit (t₀ i i - 1)) → ∀ g ∈ G H ⊤ (⊤ : Subring A), FiniteGrowthAlgebra.EntrywiseCongrMod I g t₀ →
      ∃ k ∈ G H ⊤ (⊤ : Subring A), ∃ t ∈ T H (⊤ : Subring A), FiniteGrowthAlgebra.EntrywiseCongrMod I k 1 ∧ k * g = t * k)
    (a : isAutomorphismMatrix H.L g) {d : Fin n → A} (v : ∀ i, H.wt i ≠ 0 → IsUnit (d i - 1)) (v' : ∀ i j, H.wt i ≠ H.wt j → IsUnit (d i - d j))
    {k : SquareMatrix n B} (hk : k ∈ G H ⊤ ⊤) (e : (diagonal d).map ι * k = k * g.map ι) :
    diagonal d ∈ T H ⊤ ∧ ∃ ε ∈ G H ⊤ (⊤ : Subring A), ∃ t ∈ T H (⊤ : Subring B), ε.map ι = t * k := by
  obtain ⟨γ, δ⟩ := κ.std_properties A u
  obtain ⟨γ', δ'⟩ := κ.std_properties B (factorial_isUnit_map u ι)
  have : IsLocalHom (Ideal.Quotient.mk I) := IsLocalRing.eq_maximalIdeal m ▸ inferInstanceAs (IsLocalHom (IsLocalRing.residue A))
  have hkApp := γ'.mem_lieAut_of_mem_G hk
  have hDetUnit := isUnit_det2 hkApp.1
  have hDiagMem2 : diagonal d ∈ T H ⊤ := tor δ ⟨(isUnit_iff_isUnit_det _).2 (by
    have := congrArg det e
    rw [det_mul, det_mul, mul_comm, hDetUnit.mul_right_inj] at this
    exact i ((ι.map_det _).trans (this.trans (ι.map_det _).symm)) ▸ isUnit_det2 a.1), of_map_injective5 i (by
    rw [← mul_nonsing_inv_cancel_right k (Matrix.map _ _) hDetUnit, e]; exact (isAutomorphism_mul (isAutomorphism_mul hkApp (isAutomorphism_map a _)) (isAutomorphism_inv hkApp)).2)⟩ theta_lift_bound_of_scaled_pairs
  obtain ⟨y, hy, (w : y.map _ = _)⟩ := le_map_of_surjective _ Ideal.Quotient.mk_surjective γ.two (G_map ρ γ'.two (fun _ _ => trivial) hk)
  have ay := γ.mem_lieAut_of_mem_G hy
  have mm : ∀ z : SquareMatrix n A, (z.map ι).map ρ = z.map (Ideal.Quotient.mk I) := fun z => r ▸ rfl
  have e1 : (y * g * y⁻¹).map (Ideal.Quotient.mk I) = (diagonal d).map (Ideal.Quotient.mk I) := by
    rw [Matrix.map_mul, Matrix.map_mul, w, ← mm g, ← Matrix.map_mul, ← e, Matrix.map_mul, mm, ← w, mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv _ (isUnit_det2 ay.1), map_one8, mul_one]
  obtain ⟨z, hz, t, ht, hE1, e2⟩ := reg _ hDiagMem2 (fun i h => diagonal_apply_eq d i ▸ v i h) _ (by
    letI := Ideal.Quotient.field I
    refine κ.loc A u _ (isAutomorphism_mul (isAutomorphism_mul ay a) (isAutomorphism_inv ay)) _ (Ideal.Quotient.mk I) ?_
    rw [e1]; exact G_map _ γ.two (fun _ _ => trivial) (FiniteGrowthAlgebra.T_le_G hDiagMem2)) (congr_iff_map_eq.2 e1)
  obtain ⟨t, rfl⟩ := FiniteGrowthAlgebra.exists_diagonal_of_mem_T ht
  have hConjEq : (z * y).map ι * k⁻¹ * (diagonal d).map ι = (diagonal t).map ι * ((z * y).map ι * k⁻¹) := by
    rw [← mul_assoc, ← Matrix.map_mul, ← mul_assoc, ← e2, mul_assoc z, nonsing_inv_mul_cancel_right _ _ (isUnit_det2 ay.1), ← mul_assoc,
      Matrix.map_mul (M := g), mul_assoc, mul_assoc, ← nonsing_inv_mul_cancel_left k (g.map ι) hDetUnit, ← e, mul_assoc,
      mul_nonsing_inv_cancel_right _ _ hDetUnit]
  have hMapOne : ((z * y).map ι * k⁻¹).map ρ = 1 := by
    rw [Matrix.map_mul, mm, Matrix.map_mul, congr_iff_map_eq.1 hE1, map_one8, one_mul, w, ← Matrix.map_mul, mul_nonsing_inv _ hDetUnit, map_one8]
  refine ⟨hDiagMem2, _, mul_mem hz hy, _, tor δ' (isAutomorphism_mul (isAutomorphism_map (γ.mem_lieAut_of_mem_G (mul_mem hz hy)) ι) (isAutomorphism_inv hkApp)) fun a b h => ?_,
    (nonsing_inv_mul_cancel_right _ _ hDetUnit).symm⟩
  generalize (z * y).map ι * k⁻¹ = M at hConjEq hMapOne h
  have hDiagEq : ∀ a b, M a b ≠ 0 → d b = t a := fun a b h => i (mul_left_cancel₀ h (by
    simpa [diagonal_map (map_zero ι), mul_comm] using congrFun₂ hConjEq a b))
  by_contra f
  have := v' a b f
  rw [hDiagEq a b h, hDiagEq a a fun z => by simpa [z] using congrFun₂ hMapOne a a, sub_self] at this
  exact not_isUnit_zero this

section
variable {q : Fin m → Fin n} (i : Function.Injective q) (w : ∀ a, -1 ≤ H.wt a ⬝ᵥ μ) (r : ∀ a, a ∈ Set.range q ↔ H.wt a ⬝ᵥ μ = -1)
include i w r
theorem sum_reindex (f : isWeightTriangular H μ g) (v : Vec2 n A) (j) : ∑ a, g (q j) a * v a = ∑ a, g (q j) (q a) * v (q a) :=
  (Fintype.sum_of_injective q i _ _ (fun a h => by
    rw [f _ _ (((r _).1 ⟨j, rfl⟩).trans_lt ((w a).lt_of_ne' (mt (r a).2 h))), zero_mul]) fun _ => rfl).symm
theorem submatrix_mul2 (f : isWeightTriangular H μ g) : (g * g').submatrix q q = g.submatrix q q * g'.submatrix q q :=
  Matrix.ext fun a b => sum_reindex i w r f (fun c => g' c (q b)) a
theorem isUnit_det_submatrix_sub {d : Fin n → A} (f : isWeightTriangular H μ k) (f' : isWeightTriangular H μ g) (u : IsUnit (k * g)) (v : ∀ a, H.wt a ≠ 0 → IsUnit (d a - 1))
    (e : k * g' = diagonal d * (k * g)) : IsUnit (g'.submatrix q q - g.submatrix q q).det := by
  refine isUnit_of_mul_isUnit_right (x := (k.submatrix q q).det) ?_
  rw [← det_mul, mul_sub, ← submatrix_mul2 i w r f, ← submatrix_mul2 i w r f, e, submatrix_mul2 i w r (diagonal_isWeightLowerTriangular d), ← sub_one_mul, det_mul,
    submatrix_diagonal _ _ i, ← diagonal_one, diagonal_sub, det_diagonal]
  refine (IsUnit.prod_univ_iff.2 fun a => v _ fun z => ?_).mul (isUnit_det_of_right_inverse (B := (k * g)⁻¹.submatrix q q) ?_)
  · simpa [z] using (r _).1 ⟨a, rfl⟩
  · rw [← submatrix_mul2 i w r (isWeightTriangular_mul f f'), mul_nonsing_inv _ (isUnit_det2 u), submatrix_one _ i]
end
theorem hsCompat (γ : TriBits.TaggedIndex H μ A) {a : LocalAlgebraicChart n m R} {b : LocalAlgebraicChart n m' R'} {d x y} (h : isGaugeCompatible H a b d x y g) (u : isAutomorphismMatrix H.L g) (f : isWeightTriangular H μ g) {i}
    (z : H.wt i ⬝ᵥ μ = -1) : (∑ j, d (y (b.t j)) • fun c => y (b.A j c)) i = (g *ᵥ ∑ j, d (x (a.t j)) • fun c => x (a.A j c)) i := by
  rw [isGaugeCompatible, u.2, ← eq_sub_iff_add_eq, ← sub_mul, ← L.ad_sub] at h
  by_contra e
  have : 0 ≤ H.wt i ⬝ᵥ μ := γ.weightDifference (isWeightTriangular_iff_subFamily.1 (weightLowerTriangular_of_mul_right f (isUnit_det2 u.1).isRegular
    fun a b t => (congrFun₂ h a b).symm.trans ((congrArg d (f a b t)).trans (map_zero d)))) i (sub_ne_zero.2 e)
  omega

end PureShimura2.FrobeniusChartsAndTransfer.OrbitResults
