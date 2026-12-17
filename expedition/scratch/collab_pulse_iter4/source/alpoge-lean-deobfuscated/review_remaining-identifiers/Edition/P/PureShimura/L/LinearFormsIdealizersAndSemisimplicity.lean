/- Reading edition
Collects tools on descent through linear forms, idealizers as Lie subalgebras, idempotent
endomorphism ranges, scalar extension of rational generators, and separability or
semisimplicity of torus elements.
-/

import P.PureShimura.S.StructuralHypothesesForZilberPink
import P.PureShimura.T.TotallyRealScalarRestriction
import P.PureShimura.R.RegularElementsAndCongruenceSpans
import P.PureShimura.F.FrobeniusValuationsOnComplexNumbers
import P.PureShimura.P.ProfiniteLimitsOfIntegerSequences
import P.PureShimura.E.EigenvectorsAndFixingAutomorphisms
import P.PureShimura.C.ComplexStructureProjectors

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E7
open Matrix PureShimura2.L PureShimura2.GeometricPointStabilizers PureShimura2.E.Estimates31 PureShimura2.Top.U Module
section
variable {A B : Type} [Field A] [Field B] [Algebra A B] {ι κ μ : Type} [Fintype ι]
variable (A) in
theorem exists_trace_decomposition2 (y : ι → B) : ∃ (κ : Type) (s : Finset κ) (c : κ → B) (φ : κ → B →ₗ[A] A),
    ∀ i, y i = ∑ k ∈ s, c k * algebraMap A B (φ k (y i)) := by
  classical
  have b := Basis.ofVectorSpace A B
  exact ⟨_, Finset.univ.biUnion fun i => (b.repr (y i)).support, b, b.coord, fun i =>
    (b.linearCombination_repr (y i)).symm.trans ((Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun i => (b.repr (y i)).support) (Finset.mem_univ i)) _ fun _ _ => by simp).trans
        (by simp [Algebra.smul_def, mul_comm]))⟩
theorem linearForm_algebraMap_mul (φ : B →ₗ[A] A) (a : A) (x : B) : φ (algebraMap A B a * x) = a * φ x := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]
theorem mem_span_extend_iff_forms {V : Submodule A (ι → A)} {y : ι → B} :
    y ∈ Submodule.span B ((algebraMap A B ∘ ·) '' (V : Set (ι → A))) ↔ ∀ φ : B →ₗ[A] A, φ ∘ y ∈ V := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y h =>
      obtain ⟨x, h, rfl⟩ := h
      exact fun φ => (congrArg (· ∈ V) (funext fun i => ((mul_comm _ _).trans (linearForm_algebraMap_mul φ (x i) 1).symm).trans
        (congrArg φ (mul_one _)))).mp (V.smul_mem (φ 1) h)
    | zero => exact fun φ => (congrArg (· ∈ V) (funext fun i => φ.map_zero)).mpr V.zero_mem
    | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ V) (funext fun i => φ.map_add _ _)).mpr (V.add_mem (hy φ) (hz φ))
    | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft A c)
  · obtain ⟨κ, s, c, φ, e⟩ := exists_trace_decomposition2 A y
    rw [show y = ∑ k ∈ s, c k • (algebraMap A B ∘ (φ k ∘ y)) from funext fun i => (e i).trans (by simp)]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h (φ k), rfl⟩)
theorem mem_of_algebraMap_mem_span {V : Submodule A (ι → A)} {x : ι → A}
    (h : algebraMap A B ∘ x ∈ Submodule.span B ((algebraMap A B ∘ ·) '' (V : Set (ι → A)))) : x ∈ V := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap A B).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap A B).injective)
  exact (congrArg (· ∈ V) (funext fun i => LinearMap.congr_fun e (x i))).mp (mem_span_extend_iff_forms.1 h φ)
theorem map_linear_combination (φ : B →ₗ[A] A) (M : Matrix κ ι A) (y : ι → B) : φ ∘ (M.map (algebraMap A B) *ᵥ y) = M *ᵥ (φ ∘ y) :=
  funext fun i => by simp [mulVec, dotProduct, linearForm_algebraMap_mul]
theorem map_algebraMap_mul (φ : B →ₗ[A] A) (M : Matrix κ ι A) (X : Matrix ι μ B) : (M.map (algebraMap A B) * X).map φ = M * X.map φ :=
  Matrix.ext fun i j => by simp [mul_apply, linearForm_algebraMap_mul]
theorem map_mul_algebraMap2 (φ : B →ₗ[A] A) (X : Matrix μ ι B) (M : Matrix ι κ A) : (X * M.map (algebraMap A B)).map φ = X.map φ * M :=
  Matrix.ext fun i j => by simp [mul_apply, mul_comm (X _ _), linearForm_algebraMap_mul, mul_comm (φ _)]
end

variable {n m : ℕ} {L : LieLattice2 n} {K : Type} [Field K] {V N I : centralizerSet n K} {x y a b : Vec2 n K} {g ε ε' X : SquareMatrix n K}
theorem compat_iff : x ∈ lieNormalizer L V ↔ ∀ b ∈ V, ad L K x *ᵥ b ∈ V := by
  simp only [lieNormalizer, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
  exact forall₂_congr fun b _ => by rw [ad_mul_vec_antisymm b, neg_mem_iff]
theorem eq_top_iff2 : lieNormalizer L V = ⊤ ↔ ∀ x, ∀ b ∈ V, ad L K x *ᵥ b ∈ V := by simp only [Submodule.eq_top_iff', compat_iff]
theorem idealizer_isLieSubalgebra : Lie.Sub L (lieNormalizer L V) := fun x u y v => compat_iff.2 fun b w => by
  rw [Lie.monoElt, ad_bracket_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact sub_mem (compat_iff.1 u _ (compat_iff.1 v b w)) (compat_iff.1 v _ (compat_iff.1 u b w))
theorem mem_range_idempotent_iff (i : ε * ε = ε) : x ∈ LinearMap.range ε.mulVecLin ↔ ε *ᵥ x = x :=
  ⟨fun ⟨y, e⟩ => by rw [← e, mulVecLin_apply, mulVec_mulVec, i], fun e => ⟨x, e⟩⟩
theorem mulVec_ad_comm (c : ε ∈ adCentralizer L K) (x y : Vec2 n K) : ε *ᵥ ad L K x *ᵥ y = ad L K x *ᵥ ε *ᵥ y := by
  rw [mulVec_mulVec, mem_centralizer_iff3.1 c, mulVec_mulVec]
theorem ad_endo_mulVec_comm (c : ε ∈ adCentralizer L K) (x y : Vec2 n K) : ad L K (ε *ᵥ x) *ᵥ y = ad L K x *ᵥ ε *ᵥ y := by
  rw [ad_mulVec_of_mem c, ← mulVec_mulVec, mulVec_ad_comm c]
theorem eq_range_of_le (c : ε ∈ adCentralizer L K) (i : ε * ε = ε) (h : SupportingConsequences L (LinearMap.range ε.mulVecLin)) (z : V ≠ ⊥)
    (l : V ≤ LinearMap.range ε.mulVecLin) (k : ∀ x, ε *ᵥ x ∈ lieNormalizer L V) : V = LinearMap.range ε.mulVecLin :=
  l.antisymm (h.2 ⟨z, eq_top_iff2.2 fun x b u => by
    have := compat_iff.1 (k x) b u
    rwa [ad_endo_mulVec_comm c, (mem_range_idempotent_iff i).1 (l u)] at this⟩ l)
theorem mulVec_mem_of_mem_adjoin {S : Set (SquareMatrix n K)} (h : ∀ g ∈ S, ∀ v ∈ V, g *ᵥ v ∈ V) (m : g ∈ Algebra.adjoin K S) : ∀ v ∈ V, g *ᵥ v ∈ V := by
  induction m using Algebra.adjoin_induction with
  | mem g m => exact h g m
  | algebraMap c => exact fun v u => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact V.smul_mem c u
  | add a b _ _ p q => exact fun v u => by rw [add_mulVec]; exact add_mem (p v u) (q v u)
  | mul a b _ _ p q => exact fun v u => by rw [← mulVec_mulVec]; exact p _ (q v u)
theorem lieHom_map {R S : Type} [CommRing R] [CommRing S] {L' : LieLattice2 m} (f : R →+* S) {P : Matrix (Fin n) (Fin m) R} (l : IsAdjointIntertwiner L' L P) :
    IsAdjointIntertwiner L' L (P.map f) := fun y => by
  have e : ∀ i, P.map f * adLinear L' S (Pi.single i 1) = adLinear L S (P.map f *ᵥ Pi.single i 1) * P.map f := fun i => by
    have := congrArg (·.map f) (l (Pi.single i 1))
    simp only [Matrix.map_mul, ad_map_ringHom, mapMatrix_mulVec] at this
    rwa [show f ∘ Pi.single i 1 = Pi.single i 1 from funext fun a => by by_cases q : a = i <;> simp [Pi.single_apply, q]] at this
  rw [ad_eq_ad_linear, ad_eq_ad_linear, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
variable [CharZero K]
theorem map_ratCastMatrix {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') {a b : Type} (A : Matrix a b ℚ) : (hqMem3 K A).map f = hqMem3 K' A :=
  Matrix.ext fun _ _ => map_ratCast f _
theorem map_ratVec {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') (x : Vec2 n ℚ) : f ∘ padicVal K x = padicVal K' x :=
  funext fun _ => map_ratCast f _
theorem map_mem_centralizer {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') (c : X ∈ adCentralizer L K) : X.map f ∈ adCentralizer L K' := mem_adCentralizer_of_comm_ratCast fun x => by
  rw [← map_ratCastMatrix f, ← Matrix.map_mul, ← Matrix.map_mul, ← ad_ratCast_eq_ratCastMatrix_ad, mem_centralizer_iff3.1 c]
theorem mem_span_rational (h : X ∈ adCentralizer L K) : X ∈ Submodule.span K (hqMem3 K '' (adCentralizer L ℚ : Set (SquareMatrix n ℚ))) := by
  obtain ⟨κ, s, c, φ, e⟩ := exists_trace_decomposition2 ℚ fun p : Fin n × Fin n => X p.1 p.2
  rw [show X = ∑ k ∈ s, c k • hqMem3 K (X.map (φ k)) from Matrix.ext fun i j => (e (i, j)).trans (by simp [hqMem3, Matrix.sum_apply])]
  refine sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, mem_centralizer_iff3.2 fun x => ?_, rfl⟩)
  rw [← map_mul_algebraMap2, ← map_algebraMap_mul]
  have := mem_centralizer_iff3.1 h (padicVal K x)
  rw [ad_ratCast_eq_ratCastMatrix_ad] at this
  exact congrArg (·.map (φ k)) this
theorem endo_mem_of_rat_generators {S : Submodule K (SquareMatrix n K)} (k : ∀ ω ∈ adCentralizer L ℚ, hqMem3 K ω ∈ S) (h : X ∈ adCentralizer L K) : X ∈ S :=
  (Submodule.span_le.2 (Set.image_subset_iff.2 k)) (mem_span_rational h)
theorem commute_of_commute_rational (k : ∀ ω ∈ adCentralizer L ℚ, g * hqMem3 K ω = hqMem3 K ω * g) (h : X ∈ adCentralizer L K) : g * X = X * g :=
  endo_mem_of_rat_generators (S := LinearMap.eqLocus (LinearMap.mulLeft K g) (LinearMap.mulRight K g)) k h
theorem endo_preserves_of_rat_generators (k : ∀ ω ∈ adCentralizer L ℚ, ∀ v ∈ V, hqMem3 K ω *ᵥ v ∈ V) (h : X ∈ adCentralizer L K) : ∀ v ∈ V, X *ᵥ v ∈ V :=
  show X ∈ E.LevelThreeApproximation.SymplecticGrowth (V : Set _) V from endo_mem_of_rat_generators k h
theorem mem_span_centralizer_of_ad_zero {D : Datum2} {U : RationalSubspace D.n} {y : Vec2 D.n K} (h : ∀ t ∈ U, ad D.L K (padicVal K t) *ᵥ y = 0) :
    y ∈ Submodule.span K (padicVal K '' (D.lieCenter U : Set _)) := mem_span_iff_functionals.2 fun φ => mem_centralizer_iff2.2 fun t u => by
  rw [← map_linear_combination]
  have := h t u
  rw [ad_ratCast_eq_ratCastMatrix_ad] at this
  exact (congrArg (φ ∘ ·) this).trans (funext fun _ => φ.map_zero)
variable {J : Vec2 n ℝ} (hIndexJ : J ∈ periodPoints2 L)
include hIndexJ
theorem consequence_of_common_and_shared (h : lieNormalizer L N = ⊤) : ∃ ε ∈ adCentralizer L K, ε * ε = ε ∧ LinearMap.range ε.mulVecLin = N := by
  letI := LT.hModLoc L K; letI := LT.la L K
  haveI := LT.isKilling_of_period L K hIndexJ
  let N' : LieIdeal K (Vec2 n K) := ⟨N, fun {x b} u => eq_top_iff2.1 h x b u⟩
  obtain ⟨M, c⟩ := exists_isCompl N'
  have c' : IsCompl N M.toSubmodule := LieSubmodule.isCompl_toSubmodule.2 c
  let f := N.subtype ∘ₗ N.linearProjOfIsCompl _ c'
  have f1 : ∀ x ∈ N, f x = x := fun x u => congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left c' ⟨x, u⟩)
  have f2 : ∀ x ∈ M, f x = 0 := fun x u => congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_right c' ⟨x, u⟩)
  have hFMem : ∀ x, f x ∈ N := fun x => Subtype.prop _
  have e : ∀ z, LinearMap.toMatrix' f *ᵥ z = f z := LinearMap.toMatrix'_mulVec _
  refine ⟨LinearMap.toMatrix' f, mem_centralizer_iff3.2 fun x => ext_iff_mulVec.2 fun z => ?_, ext_iff_mulVec.2 fun z => by
    rw [← mulVec_mulVec, e, e, f1 _ (hFMem z)], le_antisymm (fun _ ⟨z, w⟩ => ((e z).symm.trans w) ▸ hFMem z) fun z w => ⟨z, (e z).trans (f1 z w)⟩⟩
  obtain ⟨u, hu, v, hVMem, rfl⟩ := Submodule.mem_sup.1 (c'.sup_eq_top.ge (Submodule.mem_top (x := z)))
  rw [← mulVec_mulVec, ← mulVec_mulVec, e, e, mulVec_add, map_add, map_add, f1 u hu, f2 v hVMem, f1 _ (eq_top_iff2.1 h x u hu),
    f2 (ad L K x *ᵥ v) (M.lie_mem (x := x) hVMem), add_zero, add_zero]
theorem idempotent_endo_scalar [IsAlgClosed K] (c : ε ∈ adCentralizer L K) (i : ε * ε = ε) (h : SupportingConsequences L (LinearMap.range ε.mulVecLin)) (u : X ∈ adCentralizer L K) :
    ∃ z : K, ε * X = z • ε := by
  have k : ∀ v ∈ LinearMap.range ε.mulVecLin, X.mulVecLin v ∈ LinearMap.range ε.mulVecLin := fun v w => (mem_range_idempotent_iff i).2 (by
    rw [mulVecLin_apply, mulVec_mulVec, adCentralizer_mul_comm hIndexJ c u, ← mulVec_mulVec, (mem_range_idempotent_iff i).1 w])
  haveI := Submodule.nontrivial_iff_ne_bot.2 h.1.1
  obtain ⟨z, e⟩ := End.exists_eigenvalue (X.mulVecLin.restrict k)
  obtain ⟨v, e1, e2⟩ := e.exists_hasEigenvector
  have hEigen : X *ᵥ v.1 = z • v.1 := congrArg Subtype.val (End.mem_eigenspace_iff.1 e1)
  have := eq_range_of_le (V := LinearMap.range ε.mulVecLin ⊓ End.eigenspace X.mulVecLin z) c i h
    ((Submodule.ne_bot_iff _).2 ⟨v.1, ⟨v.2, End.mem_eigenspace_iff.2 hEigen⟩, fun z => e2 (Subtype.ext z)⟩) inf_le_left fun x =>
      compat_iff.2 fun b w => ⟨eq_top_iff2.1 h.1.2 _ b w.1, End.mem_eigenspace_iff.2 (by
        rw [mulVecLin_apply, mulVec_ad_comm u, show X *ᵥ b = z • b from End.mem_eigenspace_iff.1 w.2, mulVec_smul])⟩
  refine ⟨z, ext_iff_mulVec.2 fun y => ?_⟩
  rw [adCentralizer_mul_comm hIndexJ c u, ← mulVec_mulVec, smul_mulVec]
  exact End.mem_eigenspace_iff.1 (this.ge ⟨y, rfl⟩).2
theorem eq_top_of_idempotent_ranges (h : ∀ ε ∈ adCentralizer L K, ε * ε = ε → SupportingConsequences L (LinearMap.range ε.mulVecLin) → ∀ x, ε *ᵥ x ∈ V) : V = ⊤ := by
  let N : centralizerSet n K := sSup {W | lieNormalizer L W = ⊤ ∧ W ≤ V}
  have n1 : lieNormalizer L N = ⊤ := eq_top_iff2.2 fun x => (sSup_le (a := N.comap (ad L K x).mulVecLin) fun W w b u =>
    (le_sSup w : W ≤ N) (eq_top_iff2.1 w.1 x b u))
  obtain ⟨ε, c, i, r⟩ := consequence_of_common_and_shared hIndexJ n1
  by_cases z : LinearMap.ker ε.mulVecLin = ⊥
  · exact top_le_iff.1 ((r.symm.trans (LinearMap.ker_eq_bot_iff_range_eq_top.1 z)).ge.trans (sSup_le fun _ w => w.2))
  obtain ⟨M, l, m⟩ := exists_minimal_le_of_wellFoundedLT (fun V : centralizerSet n K => V ≠ ⊥ ∧ lieNormalizer L V = ⊤) _ ⟨z, eq_top_iff2.2 fun x b
    (u : ε *ᵥ b = 0) => show ε *ᵥ _ = 0 by rw [mulVec_ad_comm c, u, mulVec_zero]⟩
  obtain ⟨ε', c', i', r'⟩ := consequence_of_common_and_shared hIndexJ m.1.2
  have : M ≤ N := le_sSup ⟨m.1.2, r' ▸ fun _ ⟨x, e⟩ => e ▸ h ε' c' i' (r' ▸ m) x⟩
  exact absurd (eq_bot_iff.2 fun x u => ((mem_range_idempotent_iff i).1 (r.ge (this u))).symm.trans (l u)) m.1.1
omit hIndexJ
open Polynomial in
theorem ad_semisimple_of_regular_commute {D : Datum2} {x : Vec2 D.n ℝ} (p : x ∈ periodPoints2 D.L) {t : Vec2 D.n ℚ} (h : ad D.L ℝ x *ᵥ countable_algebraicClosure_rat t = 0) :
    End.IsSemisimple (toLinAlgEquiv' (ad D.L K (padicVal K t))) := by
  have z : minpoly ℚ (ad D.L ℚ t) ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)
  obtain ⟨P, s, k, d⟩ : ∃ P : ℚ[X], Squarefree P ∧ ∃ k, minpoly ℚ (ad D.L ℚ t) ∣ P ^ k := by
    obtain ⟨P, k, s, -, d⟩ := exists_squarefree_dvd_pow_of_ne_zero z
    exact ⟨P, s, k, d⟩
  have c : ad D.L ℝ x * ad D.L ℝ (countable_algebraicClosure_rat t) = ad D.L ℝ (countable_algebraicClosure_rat t) * ad D.L ℝ x := sub_eq_zero.1 (by rw [← ad_bracket_eq_commutator, h, ad_zero])
  have e : aeval (ad D.L ℚ t) P = 0 := Matrix.map_injective (Rat.cast_injective (α := ℂ)) (LinearGroup.SpecialPointFixing.fiberPerm p.2 (A := ad D.L ℝ (countable_algebraicClosure_rat t)) (by
      rw [mul_neg, neg_mul, ← mul_assoc, ad_transpose_killing, neg_mul, mul_assoc, mul_assoc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
        mul_one, one_mul, (Commute.pow_left c 2).eq]) fun μ v u => by
    have u' : (ad D.L ℚ t).map (Rat.cast : ℚ → ℂ) *ᵥ v = μ • v := by rw [← u, ad_rat_cast_real]; rfl
    have e1 := LinearGroup.SpecialPointFixing.ev u' (P ^ k)
    rw [(minpoly.dvd_iff.1 d :), Matrix.map_zero _ Rat.cast_zero, zero_mulVec, map_pow] at e1
    simp only [Matrix.map_zero _ Rat.cast_zero, zero_mulVec]
    rw [LinearGroup.SpecialPointFixing.ev u' P]
    exact smul_eq_zero.2 ((smul_eq_zero.1 e1.symm).imp_left eq_zero_of_pow_eq_zero))
  refine End.isSemisimple_of_squarefree_aeval_eq_zero (p := P.map (algebraMap ℚ K))
    (PerfectField.separable_iff_squarefree.2 s).map.squarefree ?_
  rw [aeval_algHom_apply, aeval_map_algebraMap, ad_ratCast_eq_ratCastMatrix_ad]
  have := aeval_algHom_apply (Algebra.ofId ℚ K).mapMatrix (ad D.L ℚ t) P
  rw [e, map_zero] at this
  exact (congrArg _ this).trans (map_zero _)
theorem span_commuting_semisimple {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E] {S : Set (End K E)} (s : ∀ f ∈ S, f.IsSemisimple)
    (c : ∀ f ∈ S, ∀ g ∈ S, Commute f g) {f : End K E} (m : f ∈ Submodule.span K S) : f.IsSemisimple := by
  have c1 : ∀ f ∈ Submodule.span K S, ∀ g ∈ Submodule.span K S, Commute f g := fun f u g v =>
    Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulRight K g) (LinearMap.mulLeft K g)) |>.2 (fun f u =>
      Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulLeft K f) (LinearMap.mulRight K f)) |>.2 (c f u) v) u
  induction m using Submodule.span_induction with
  | mem f m => exact s f m
  | zero => exact End.isSemisimple_zero
  | add a b u v p q => exact p.add_of_commute (c1 a u b v) q
  | smul t a _ p => exact End.IsSemisimple_smul t p
theorem minpoly_separable_of_torus_conj {D : Datum2} {x : Vec2 D.n ℝ} {𝔱 : RationalSubspace D.n} (p : D.IsAdmissibleExtension 𝔱 x) (c : D.lieCenter 𝔱 = 𝔱) {W : SquareMatrix D.n K} (w : Lie.isAutomorphismMatrix D.L W)
    {a : Vec2 D.n K} (m : W⁻¹ *ᵥ a ∈ Submodule.span K (padicVal K '' (𝔱 : Set _))) : (minpoly K (ad D.L K a)).Separable := by
  have i := mul_nonsing_inv W ((isUnit_iff_isUnit_det W).1 w.1)
  have s : End.IsSemisimple (toLinAlgEquiv' (ad D.L K (W⁻¹ *ᵥ a))) := by
    generalize W⁻¹ *ᵥ a = b at m
    have := Submodule.apply_mem_span_image_of_mem_span ((toLinAlgEquiv' : SquareMatrix D.n K ≃ₐ[K] _).toLinearMap ∘ₗ adLinear D.L K) m
    refine span_commuting_semisimple ?_ ?_ this
    · rintro _ ⟨_, ⟨t, u, rfl⟩, rfl⟩
      exact ad_semisimple_of_regular_commute (connectedComponentIn_subset _ _ p.1) (mem_realSpan_centralizer_iff.1 (c.symm ▸ cast_mem_realSpan u : countable_algebraicClosure_rat t ∈ project2 (D.lieCenter 𝔱)) x p.2.2)
    · rintro _ ⟨_, ⟨t, u, rfl⟩, rfl⟩ _ ⟨_, ⟨t', u', rfl⟩, rfl⟩
      have : Commute (ad D.L K (padicVal K t)) (ad D.L K (padicVal K t')) := sub_eq_zero.1 (by
        rw [← ad_bracket_eq_commutator, ad_ratCast_eq_ratCastMatrix_ad, ratCastMatrix_mulVec, mem_centralizer_iff2.1 (c.ge u') t u, ad_ratCast_eq_ratCastMatrix_ad, ad_zero, ratCastMatrix_zero])
      exact this.map (toLinAlgEquiv' : SquareMatrix D.n K ≃ₐ[K] _)
  have e := s.minpoly_squarefree
  rw [minpoly.algEquiv_eq] at e
  refine (PerfectField.separable_iff_squarefree.2 e).of_dvd (minpoly.dvd _ _ ?_)
  have : ad D.L K a = MulSemiringAction.toAlgHom K _ (ConjAct.toConjAct w.1.unit) (ad D.L K (W⁻¹ *ᵥ a)) := by
    rw [MulSemiringAction.toAlgHom_apply, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, coe_units_inv, IsUnit.unit_spec,
      ← harm.ad_mulVec_eq_conj w.2 i, mulVec_mulVec, i, one_mulVec]
  rw [this, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
end PureShimura2.E7
