/- Reading edition
Uses nonvanishing Jacobian minors and linearly independent derivations to recover prime
ideals from generic points, and shows generator families cut out the ideal with matching
saturation.
-/

import P.Varieties.D.DerivationsAndTranscendenceDegree
import P.Varieties.J.JacobianCriteriaUnderCoordinateChanges
import P.Varieties.V.ValuationModelsOfProjectiveForms
import P.Varieties.I.IntegralOrbitIngredientList

set_option autoImplicit false
noncomputable section
open MvPolynomial Set ProjectiveVarieties2.SmoothCase2 ProjectiveVarieties2.AlgebraicIndependenceAndDerivations
open scoped Matrix

namespace ProjectiveVarieties2.D.LinearSubst
variable {N n c : ℕ} {k K : Type} [Field k] [Field K]

theorem exists_kernel_spanning_family (M : Matrix (Fin c) (Fin N) K) (κ : Fin c → Fin N) (h : (M.submatrix id κ).det ≠ 0) :
    ∃ (m : ℕ) (w : Fin m → Fin N → K), c + m ≤ N ∧ ∀ v, M *ᵥ v = 0 → v ∈ Submodule.span K (range w) := by
  have e : M.submatrix id κ = M * Matrix.of fun i j => if i = κ j then (1 : K) else 0 := Matrix.ext fun i j => by simp [Matrix.mul_apply]
  have r := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 h.isUnit)
  have q := M.mulVecLin.finrank_range_add_finrank_ker
  rw [e, Fintype.card_fin] at r
  rw [Module.finrank_fin_fun] at q
  refine ⟨_, (LinearMap.ker M.mulVecLin).subtype ∘ Module.finBasis K _, (Nat.add_le_add_right (r.ge.trans (Matrix.rank_mul_le_left _ _)) _).trans q.le, fun v m => ?_⟩
  rw [range_comp]
  exact Submodule.apply_mem_span_image_of_mem_span (LinearMap.ker M.mulVecLin).subtype ((Module.finBasis K _).mem_span ⟨v, m⟩)

variable [Algebra k K]
theorem sum_eq_zero_of_functionals {α : Type} (s : Finset α) (a y : α → K) (h : ∀ π : K →ₗ[k] k, ∑ i ∈ s, algebraMap k K (π (a i)) * y i = 0) : ∑ i ∈ s, a i * y i = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k K
  have e : ∀ i ∈ s, a i * y i = ∑ β ∈ s.biUnion fun i => (b.repr (a i)).support, b β * (algebraMap k K (b.coord β (a i)) * y i) := fun i m => by
    conv_lhs => rw [← b.linearCombination_repr (a i), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun i => (b.repr (a i)).support) m) (fun β c => c • b β) fun _ _ => zero_smul _ _, Finset.sum_mul]
    exact Finset.sum_congr rfl fun β _ => by rw [Algebra.smul_def, mul_assoc, mul_left_comm]; rfl
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  exact Finset.sum_eq_zero fun β _ => by rw [← Finset.mul_sum, h, mul_zero]

theorem exists_mul_mem_of_base_change (fb : FieldExtensionLaws) (I : Ideal (Poly2 N k)) (x : Fin N → K) (f : Poly2 N k) {h : Poly2 N K} (h0 : eval x h ≠ 0) (m : h * map (algebraMap k K) f ∈ I.map (map (algebraMap k K))) :
    ∃ g, eval₂ (algebraMap k K) x g ≠ 0 ∧ g * f ∈ I := by
  refine by_contra fun z => h0 ((eval_eq' x h).trans (sum_eq_zero_of_functionals (k := k) _ _ _ fun π => ?_))
  obtain ⟨g, a, b⟩ := (fb N k K I).2.2 Unit Unit (fun _ _ => f) (fun _ => h) π fun _ => by rwa [Fintype.sum_unique, mul_comm]
  have b := b ()
  rw [Fintype.sum_unique, mul_comm] at b
  refine Eq.trans ?_ (not_not.1 fun q => z ⟨_, q, b⟩)
  rw [eval₂_eq']
  simp only [← a default]
  exact (Finset.sum_subset (fun α q => mem_support_iff.2 fun t => mem_support_iff.1 q (by rw [a, t, map_zero])) fun α _ q => by
    rw [notMem_support_iff.1 q, map_zero, zero_mul]).symm

theorem mem_of_aeval_eq_zero_of_jacobian [PerfectField k] (P : Ideal (Poly2 N k)) [P.IsPrime] (x : Fin N → K) (D : Fin n → Derivation k K K) (G : Fin c → Poly2 N k) (κ : Fin c → Fin N) (hG : ∀ t, G t ∈ P)
    (h0 : jacobianMinor G id κ ∉ P) (cn : N ≤ c + n) (hx : ∀ f ∈ P, aeval x f = 0) (li : LinearIndependent K fun i j => D i (x j)) (f : Poly2 N k) (hf : aeval x f = 0) : f ∈ P := by
  obtain ⟨L, _, _, y, top, hKerAeval2, le⟩ := exists_generic_point_field _ (Ideal.Quotient.mkₐ_surjective k P)
  have hKerAeval2 : ∀ f, aeval y f = 0 ↔ f ∈ P := fun f => (hKerAeval2 f).trans Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨m, w, l, hw⟩ := exists_kernel_spanning_family (JacobianTransfer.jacobianMatrix8 (algebraMap k L) y G) κ fun z => h0 ((hKerAeval2 _).1 ((JacobianTransfer.eval_jacobian_minor _ y G id κ).trans z))
  have t := up top w fun δ => hw _ (funext fun t => (derivation_aeval_eq_sum_pderiv δ y (G t)).symm.trans (by rw [(hKerAeval2 _).2 (hG t), map_zero]; rfl))
  obtain ⟨κ, _, a, l', c⟩ := exists_linearIndependent_restriction fun i j => D i (x j)
  have q : Fintype.card (Fin n) ≤ Fintype.card κ := by
    rw [← Module.finrank_fintype_fun_eq_card K (η := κ)]
    refine LinearIndependent.fintype_card_le_finrank (b := fun i l => D i (x (a l))) (Fintype.linearIndependent_iff.2 fun t q => ?_)
    exact Fintype.linearIndependent_iff.1 li t (funext fun j => by simpa using c t (fun l => by simpa using congrFun q l) j)
  rw [Fintype.card_fin] at t q
  obtain ⟨ψ, e⟩ : ∃ ψ : (Poly2 N k ⧸ P) →ₐ[k] K, ∀ f, ψ (Ideal.Quotient.mk P f) = aeval x f := ⟨Ideal.Quotient.liftₐ P (aeval x) hx, fun _ => rfl⟩
  refine Ideal.Quotient.eq_zero_iff_mem.1 (inj ψ (fun l => Ideal.Quotient.mk P (X (a l))) ?_ ((le.trans t).trans (Nat.cast_le.2 (by omega))) _ ((e f).trans hf))
  rw [show ψ ∘ (fun l => Ideal.Quotient.mk P (X (a l))) = x ∘ a from funext fun l => (e _).trans (aeval_X x (a l))]
  exact algebraicIndependent_of_derivations D l'

theorem exists_local_mul_mem_gen [PerfectField k] (specializeParams4 : SaturationLaws) (lp : LocalPrimeComponent) (de : DerivationExtensionCriterion) {I : Ideal (Poly2 N k)} (s : ImportedIsSmooth n I) (G : Fin (N - (n + 1)) → Poly2 N k) (κ) (hG : ∀ t, G t ∈ I)
    {x : Fin N → k} (o : On2 I (RingHom.id k) x) (h0 : eval x (jacobianMinor G id κ) ≠ 0) (f : Poly2 N k) (m : f ∈ I) : ∃ h, eval x h ≠ 0 ∧ h * f ∈ gen G := by
  obtain ⟨s1, -, -, s2, -⟩ := specializeParams4 N k I
  obtain ⟨P, p, e, -⟩ := s.integral k (RingHom.id k)
  rw [show (map (RingHom.id k) : Poly2 N k →+* Poly2 N k) = RingHom.id _ from RingHom.ext map_id, Ideal.map_id] at e
  rw [show hom_isSaturated I = P from (Ideal.ext e).symm] at s1 s2
  have o' := ((s2 k _ x).1.2 o).2
  obtain ⟨Q, hQMem, hQSpec⟩ := lp N _ k G κ x (fun t => o.2 _ (hG t)) h0
  obtain ⟨L, _, _, y, top, hKerAeval2, -⟩ := exists_generic_point_field _ (Ideal.Quotient.mkₐ_surjective k P)
  have hKerAeval2 : ∀ f, aeval y f = 0 ↔ f ∈ P := fun f => (hKerAeval2 f).trans Ideal.Quotient.eq_zero_iff_mem
  have hRelation : On2 I (algebraMap k L) y := by
    refine ⟨fun z => o.1 (_root_.funext fun l => ?_), fun f m => (aeval_def y f).symm.trans ((hKerAeval2 f).2 (s1 m))⟩
    have := o' (X l) ((hKerAeval2 _).1 (by rw [aeval_X, z]; rfl))
    rwa [eval₂_X] at this
  have hGenLe : gen G ≤ I := Ideal.span_le.2 (range_subset_iff.2 hG)
  obtain ⟨w, li, sp⟩ := s.smooth L _ y hRelation.1 hRelation.2
  have tg : ∀ i, w i ∈ tangent2 P (algebraMap k L) y := fun i => by
    rw [(s2 L _ y).2 hRelation, ← sp]
    exact Submodule.subset_span ⟨i, rfl⟩
  choose D hD using fun i => de N k L y (w i) top fun f z => tg i f ((hKerAeval2 f).1 z)
  have le : ∀ f ∈ Q, f ∈ P := fun f m => by
    obtain ⟨h, a, b⟩ := (hQSpec f).1 m
    exact (p.mem_or_mem (s1 (hGenLe b))).resolve_left fun z => a (o' h z)
  exact (hQSpec f).1 (mem_of_aeval_eq_zero_of_jacobian Q y D G κ (fun t => (hQSpec _).2 ⟨1, by simp, by rw [one_mul]; exact Ideal.subset_span ⟨t, rfl⟩⟩) (fun z => h0 (o' _ (le _ z))) (by omega)
    (fun f m => (hKerAeval2 f).2 (le f m)) (by simpa only [hD] using li) f ((hKerAeval2 f).2 (s1 m)))

theorem isLocalCompleteIntersection_and_saturation_eq (specializeParams4 : SaturationLaws) (gb : GeneratorLaws) (fb : FieldExtensionLaws) (lp : LocalPrimeComponent) (de : DerivationExtensionCriterion) (la : W.SmoothnessLaws) {J : Type} [Fintype J] (I : Ideal (Poly2 N k)) (G : J → Poly2 N k)
    (s : ImportedIsSmooth n I) (hG : ∀ j, G j ∈ I) (hr : MinorsNonvanishing (N - (n + 1)) G) (hz : ∀ (k' : Type) [Field k'] (φ : k →+* k') x, On2 (gen G) φ x → On2 I φ x) :
    IsLocalCompleteIntersection (N - (n + 1)) G ∧ hom_isSaturated (gen G) = hom_isSaturated I := by
  classical
  have le' : ∀ ι : Fin (N - (n + 1)) → J, gen (G ∘ ι) ≤ gen G := fun ι => Ideal.span_mono (range_comp_subset_range ι G)
  have lo : ∀ (k' : Type) [Field k'] (φ : k →+* k') x, On2 (gen G) φ x → ∃ (ι : Fin (N - (n + 1)) → J) (κ : _),
      eval₂ φ x (jacobianMinor G ι κ) ≠ 0 ∧ ∀ f ∈ I, ∃ h, eval₂ φ x h ≠ 0 ∧ h * f ∈ gen (G ∘ ι) := fun k' _ φ x hx => by
    obtain ⟨ι, κ, h0⟩ := hr k' φ x hx
    obtain ⟨Ω, _, _, ⟨j⟩⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : PerfectField Ω), Nonempty (k' →+* Ω) := ⟨AlgebraicClosure k', inferInstance, inferInstance, ⟨algebraMap _ _⟩⟩
    let _ := (j.comp φ).toAlgebra
    have e : ∀ g, eval₂ (algebraMap k Ω) (j ∘ x) g = j (eval₂ φ x g) := fun g => (eval₂_comp_left j φ x g).symm
    obtain ⟨hSep, hGenThm, -⟩ := (gb N k _ (G ∘ ι)).2.2.2 Ω (algebraMap k Ω)
    refine ⟨ι, κ, h0, fun f m => ?_⟩
    obtain ⟨h, a, b⟩ := exists_local_mul_mem_gen specializeParams4 lp de (((la N n k I).2 s).2.1 Ω (algebraMap k Ω)) (quarterMin (algebraMap k Ω) (G ∘ ι)) κ (fun t => Ideal.mem_map_of_mem _ (hG _)) (x := j ∘ x)
      ((((specializeParams4 N k I).2.2.2.2.2.2 Ω _).2.1 Ω _ _).1.2 ⟨fun z => hx.1 (_root_.funext fun l => (map_eq_zero j).1 (congrFun z l)),
        fun g q => (e g).trans (by rw [(hz k' φ x hx).2 g q, map_zero])⟩)
      (by rw [hGenThm, eval_map, e]; exact (map_ne_zero j).2 h0) _ (Ideal.mem_map_of_mem _ m)
    exact (exists_mul_mem_of_base_change fb _ _ f a (hSep.le b)).imp fun g q => ⟨(map_ne_zero j).1 ((e g).symm.trans_ne q.1), q.2⟩
  refine ⟨fun k _ φ x hx => ?_, le_antisymm ((specializeParams4 N k _).2.2.1 _ (Ideal.span_le.2 (range_subset_iff.2 hG))) (((specializeParams4 N k I).2.2.1 (hom_isSaturated (gen G)) fun f hf l => ?_).trans (specializeParams4 N k _).2.1.le)⟩
  · obtain ⟨ι, κ, h0, h1⟩ := lo k φ x hx
    choose h h2 h3 using fun j => h1 _ (hG j)
    refine ⟨ι, κ, ∏ j, h j, fun j => ?_, ?_⟩
    · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_assoc]
      exact Ideal.mul_mem_left _ _ (h3 j)
    · rw [eval₂_mul, eval₂_prod]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => h2 j) h0
  · obtain ⟨e, he⟩ := (specializeParams4 N k (Submodule.comap (LinearMap.toSpanSingleton (Poly2 N k) (Poly2 N k) f) (gen G))).2.2.2.2.1 1
      (fun k _ φ x hx => by
        obtain ⟨ι, κ, -, h1⟩ := lo k φ x ⟨hx.1, fun g hg => hx.2 g (Ideal.mul_mem_right f _ hg)⟩
        obtain ⟨h, h2, h3⟩ := h1 f hf
        exact absurd (hx.2 h (le' ι h3)) h2) l
    rw [mul_one] at he
    exact ⟨e, he⟩
end ProjectiveVarieties2.D.LinearSubst
