/- Reading edition
Develops complex spans of rational subspaces and spans of Galois conjugates. It covers
their stability, finrank equality, bracket closure, weight vectors and a projection
structure onto the root-generated component.
-/

import P.PureShimura.C.CartanGeneratorsAndSimplicity
import P.PureShimura.C.CartanWeightBasesAndKillingForm
import P.PureShimura.S.SubLieAlgebraPeriodDomainReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.normProduct.RealRootApproximation
open Matrix LieAlgebra LieModule LieSubalgebra PureShimura2.LT PureShimura2.LT.A PureShimura2.Lie PureShimura2.L Complex
open Module (finrank finBasis)
open Top (TriBits)
variable {n r : ℕ} {L : LieLattice2 n} {J : Vec2 n ℝ} {E : TriBits} {A : Matrix (Fin r) (Fin r) ℤ} {U : RationalSubspace n} {V : Submodule ℂ (Vec2 n ℂ)}
  {s : Set (Vec2 n ℂ)} {t x y : Vec2 n ℂ} {v : Fin r → ℤ} {σ : IsIntegralAutomorph}

def reindexRat (V : Submodule ℂ (Vec2 n ℂ)) : RationalSubspace n := (V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _)
def isGaloisStable (V : Submodule ℂ (Vec2 n ℂ)) : Prop := ∀ σ, ∀ v ∈ V, S σ v ∈ V
theorem degreeBlock_le_iff2 : degreeBlock U ≤ V ↔ ∀ u ∈ U, LT.A.ratVecToComplex u ∈ V := Submodule.span_le.trans Set.image_subset_iff
theorem cast_mem_complexSpan_iff {u} : LT.A.ratVecToComplex u ∈ degreeBlock U ↔ u ∈ U := (ofReal_mem_rationalSpan_iff (y := countable_algebraicClosure_rat u)).trans cast_mem_realSpan_iff
theorem bracket_mem_of_complexSpan {U' : RationalSubspace n} (h : ∀ u ∈ U, ∀ w ∈ U', B L (LT.A.ratVecToComplex u) (LT.A.ratVecToComplex w) ∈ V) (a : x ∈ degreeBlock U) (b : y ∈ degreeBlock U') : B L x y ∈ V :=
  mem_transporter_iff.1 (degreeBlock_le_iff2.2 (fun u c => mem_transporter_iff.2 fun _ d => degreeBlock_le_iff2 (V := V.comap (B L (LT.A.ratVecToComplex u))).2 (h u c) d) a) y b
theorem complexSpan_rationalPart_eq (a2 : Siegel2.F.GaloisTransitivity) (h : isGaloisStable V) : degreeBlock (reindexRat V) = V := by
  classical
  refine le_antisymm (degreeBlock_le_iff2.2 fun _ m => m) fun v m => ?_
  suffices k : ∀ s : Finset (Fin n), ∀ v ∈ V, (∀ i ∉ s, v i = 0) → v ∈ degreeBlock (reindexRat V) from k Finset.univ v m (by simp)
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro v m z
    have e : ∀ k ∈ s, ∀ w ∈ V, (∀ i ∉ s, w i = 0) → w k = 0 → w ∈ degreeBlock (reindexRat V) := fun k a w b c d =>
      ih _ (Finset.erase_ssubset a) w b fun i t => (eq_or_ne i k).elim (· ▸ d) fun q => c i fun u => t (Finset.mem_erase.2 ⟨q, u⟩)
    obtain rfl | v0 := eq_or_ne v 0
    · exact zero_mem _
    obtain ⟨w, hwNe, hwMem, hSupport, hDegree⟩ : ∃ w, w ≠ 0 ∧ w ∈ V ∧ (∀ i ∉ s, w i = 0) ∧ w ∈ degreeBlock (reindexRat V) := by
      by_contra! c
      obtain ⟨k, a : v k ≠ 0⟩ := Function.ne_iff.1 v0
      have u1 := V.smul_mem (v k)⁻¹ m
      have hNormZeroOff : ∀ i ∉ s, ((v k)⁻¹ • v) i = 0 := fun i t => by simp [z i t]
      have hNormAtK : ((v k)⁻¹ • v) k = 1 := inv_mul_cancel₀ a
      generalize (v k)⁻¹ • v = u at u1 hNormZeroOff hNormAtK
      have u4 : ∀ σ : IsIntegralAutomorph, ∀ i ∉ s, (S σ u - u) i = 0 := fun σ i t => show σ (u i) - u i = 0 by simp [hNormZeroOff i t]
      choose q hq using fun i => rational_of_galois_fixed a2 (c := u i) fun σ => congrFun (sub_eq_zero.1 (by_contra fun d =>
        c (S σ u - u) d (sub_mem (h σ u u1) u1) (u4 σ) (e k (by_contra fun t => a (z k t)) _ (sub_mem (h σ u u1) u1) (u4 σ)
          (show σ (u k) - u k = 0 by simp [hNormAtK])))) i
      obtain rfl : LT.A.ratVecToComplex q = u := funext hq
      exact c _ (fun d => by simp [d] at hNormAtK) u1 hNormZeroOff (cast_mem_complexSpan_iff.2 u1)
    obtain ⟨k, a : w k ≠ 0⟩ := Function.ne_iff.1 hwNe
    simpa using add_mem (e k (by_contra fun t => a (hSupport k t)) _ (sub_mem m (V.smul_mem (v k / w k) hwMem))
      (fun i t => by simp [z i t, hSupport i t]) (by simp [a])) (Submodule.smul_mem _ (v k / w k) hDegree)
theorem finrank_complexSpan_eq : finrank ℂ (degreeBlock U) = finrank ℚ U := by
  have b := finBasis ℚ U
  have e : degreeBlock U = Submodule.span ℂ (Set.range fun k => LT.A.ratVecToComplex (b k)) := le_antisymm (degreeBlock_le_iff2.2 fun x h =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun k => b.repr ⟨x, h⟩ k, funext fun i => by
      simpa [LT.A.ratVecToComplex, -Module.Basis.sum_repr] using congrArg (fun z : U => (z.1 i : ℂ)) (b.sum_repr ⟨x, h⟩)⟩)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => cast_mem_complexSpan_iff.2 (b k).2))
  rw [e, finrank_span_eq_card, Fintype.card_fin]
  exact ((linearIndependent_algebraMap_comp_iff (S := ℂ)).2 (b.linearIndependent.map' U.subtype U.ker_subtype) :)
def hbMem (s : Set (Vec2 n ℂ)) : Submodule ℂ (Vec2 n ℂ) := Submodule.span ℂ {y | ∃ σ, ∃ x ∈ s, S σ x = y}
theorem galoisSpan_le (h : ∀ σ, ∀ x ∈ s, S σ x ∈ V) : hbMem s ≤ V := Submodule.span_le.2 (by rintro _ ⟨σ, x, m, rfl⟩; exact h σ x m)
theorem conj_mem_galoisSpan (σ : IsIntegralAutomorph) (h : x ∈ s) : S σ x ∈ hbMem s := Submodule.subset_span ⟨σ, x, h, rfl⟩
theorem galoisSpan_stable : isGaloisStable (hbMem s) := fun σ _ m => galoisSpan_le (V := (hbMem s).comap (S σ)) (fun ρ _ a => conj_mem_galoisSpan (ρ.trans σ) a) m
theorem conj_span_mem_galoisSpan (σ : IsIntegralAutomorph) (h : x ∈ Submodule.span ℂ s) : S σ x ∈ hbMem s :=
  galoisSpan_stable σ x (Submodule.span_le.2 (fun _ m => conj_mem_galoisSpan (.refl ℂ) m) h)
theorem map_mem_of_galoisSpan {M : Type} [AddCommGroup M] [Module ℂ M] (f : Vec2 n ℂ →ₗ[ℂ] M) {N : Submodule ℂ M} {ι : Type} {g : ι → Vec2 n ℂ}
    (h : ∀ σ i, f (S σ (g i)) ∈ N) (m : y ∈ hbMem (Set.range g)) : f y ∈ N :=
  galoisSpan_le (V := N.comap f) (fun σ => Set.forall_mem_range.2 (h σ)) m
theorem semilinear_map_mem_of_span {M : Type} [AddCommGroup M] [Module ℂ M] {τ : ℂ →+* ℂ} (f : Vec2 n ℂ →ₛₗ[τ] M) {N : Submodule ℂ M} {ι : Type}
    {g : ι → Vec2 n ℂ} (h : ∀ i, f (g i) ∈ N) (m : y ∈ Submodule.span ℂ (Set.range g)) : f y ∈ N :=
  Submodule.span_le (p := N.comap f).2 (Set.range_subset_iff.2 h) m
theorem map_mem_of_complexSpan (f : Vec2 n ℂ →ₗ[ℂ] Vec2 n ℂ) (h : ∀ u ∈ U, f (LT.A.ratVecToComplex u) ∈ V) (m : y ∈ degreeBlock U) : f y ∈ V := degreeBlock_le_iff2 (V := V.comap f).2 h m
theorem mem_rationalPart_iff {u} : u ∈ reindexRat V ↔ LT.A.ratVecToComplex u ∈ V := Iff.rfl
theorem base_point_mem_domain (h : x = 0) : x ∈ V := h ▸ zero_mem V
theorem castComplex_zero : LT.A.ratVecToComplex (0 : Vec2 n ℚ) = 0 := funext fun _ => Rat.cast_zero
theorem ad_mem_rationalPart {U' : Submodule ℂ (Vec2 n ℂ)} (h : ∀ t ∈ U', ∀ w ∈ V, B L t w ∈ V) : ∀ u ∈ reindexRat U', ∀ w ∈ reindexRat V, PureShimura2.ad L ℚ u *ᵥ w ∈ reindexRat V :=
  fun u a w b => (congrArg (· ∈ V) (rat_cast_ad_mulVec u w)).mpr (h _ a _ b)
theorem bracket_conj_eq (σ : IsIntegralAutomorph) (t x : Vec2 n ℂ) : B L t (S σ x) = S σ (B L (S σ.symm t) x) := by rw [galoisMap_bracket, galoisMap_galoisMap_symm]
theorem exists_even_pairing {𝓜 : Set (Fin r → ℤ)} (c : eligible A) (hyPolar : Aᵀ = A) (r2 : 2 ≤ r) (ne : 𝓜.Nonempty)
    (h : ∀ μ ∈ 𝓜, ∀ l, μ - A *ᵥ Pi.single l (μ l) ∈ 𝓜) (a : LocalChartData3 A v) : ∃ μ ∈ 𝓜, Even (v ⬝ᵥ μ) := by
  obtain ⟨i, m, o, rfl⟩ := a
  induction o with
  | s m l _ ih =>
    obtain ⟨μ, a, b⟩ := ih
    refine ⟨_, h μ a l, (congrArg Even ?_).mp b⟩
    rw [← sub_sub, sub_dotProduct (_ - m), dotProduct_sub, dotProduct_mulVec, sub_vecMul, single_one_vecMul]
    simp [c.two, row]; ring
  | z =>
    obtain ⟨j, d, e⟩ : ∃ j, i ≠ j ∧ A i j ≠ 0 := by
      by_contra! k
      have := c.con {i} ⟨i, rfl⟩ fun _ a j b => by_contra fun z => b (a ▸ k j (Ne.symm z))
      have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 r2
      exact Set.singleton_ne_univ i ‹_›
    have e' : A j i = A i j := congrFun₂ hyPolar i j
    obtain ⟨δ, δ0, p⟩ := c.pos
    have p1 := congrFun₂ p.isHermitian i j
    have p2 := p.dotProduct_mulVec_pos (x := Pi.single i 1 + Pi.single j 1) fun z => by simpa [d] using congrFun z i
    simp [mulVec_add, c.two, e', e] at p1 p2
    replace e : A i j = -1 := by
      have := c.neg i j d
      have : -2 < A i j := by rw [p1] at p2; nlinarith [δ0 j]
      omega
    obtain ⟨μ, a⟩ := ne
    by_contra! k
    have hBaseCase := k _ a
    have hStepOnce := k _ (h _ a j)
    have hStepTwice := k _ (h _ (h _ a i) j)
    simp [e, e', c.two, Int.odd_iff] at hBaseCase hStepOnce hStepTwice
    omega

variable (P : RationalSlTwoFrame L J E A U)
abbrev W := generatedLieSubmodule L P.e P.f
abbrev coroot2 (i : Fin r) := B L (P.e i) (P.f i)
def IsWeightVector (v : Fin r → ℤ) (x : Vec2 n ℂ) : Prop := x ∈ W P ∧ ∀ i, B L (coroot2 P i) x = ((v ᵥ* A) i : ℂ) • x
theorem e_isWeightVector (i : Fin r) : IsWeightVector P (Pi.single i 1) (P.e i) := ⟨e_mem_generated i, fun j => by rw [single_one_vecMul]; exact (degree_blockSum_ge P).he i j⟩
include P in
theorem exists_vecMul_ne_zero (h : v ≠ 0) : ∃ i, ((v ᵥ* A) i : ℂ) ≠ 0 := by_contra fun z => Top.U.det_ne_zero_of_cartan P.isActiveSlot.1
  (exists_vecMul_eq_zero_iff.1 ⟨v, h, funext fun i => Int.cast_eq_zero (α := ℂ).1 (by_contra fun d => z ⟨i, d⟩)⟩)
variable {P}
theorem IsWeightVector.tor (h : IsWeightVector P v x) {a : Fin r → ℂ} (e : ∀ i, B L t (P.e i) = a i • P.e i) (f : ∀ i, ∃ b : ℂ, B L t (P.f i) = b • P.f i) :
    B L t x = (∑ k, v k * a k) • x := by
  obtain ⟨m, rfl⟩ : ∃ m, A.map (Int.cast : ℤ → ℂ) *ᵥ m = a := ⟨(A.map Int.cast)⁻¹ *ᵥ a, by
    rw [mulVec_mulVec, mul_nonsing_inv _ (by rw [← Int.cast_det]; exact (Int.cast_ne_zero.2 (Top.U.det_ne_zero_of_cartan P.isActiveSlot.1)).isUnit),
      one_mulVec]⟩
  have k : B L (t - ∑ j, m j • coroot2 P j) x = 0 := mem_transporter_iff.1 (mem_transporter_of_generators bracket_mem_bot fun i => by
    obtain ⟨b, f⟩ := f i
    have := map_log_jacobian_det (L := L) t (coroot2 P i) (P.e i)
    simp only [map_log_jacobian_det t (P.e i), e, f, map_smul, map_add, LinearMap.add_apply, LinearMap.smul_apply, (degree_blockSum_ge P).bracket_h_e_self, smul_smul,
      ← add_smul] at this
    obtain rfl : b = -(A.map (Int.cast : ℤ → ℂ) *ᵥ m) i := by
      linear_combination -(2 : ℂ)⁻¹ * smul_left_injective ℂ ((degree_blockSum_ge P).e0 i) this
    simp only [Submodule.mem_bot, map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, e, f,
      (degree_blockSum_ge P).he, (degree_blockSum_ge P).basisThreePointLimit, smul_smul, ← Finset.sum_smul, ← sub_smul]
    simp [mulVec, dotProduct, mul_comm]) x h.1
  simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, h.2, smul_smul,
    ← Finset.sum_smul, sub_eq_zero] at k
  rw [k]
  simp only [vecMul, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum, map_apply]
  rw [Finset.sum_comm]
  simp only [mul_comm (m _), mul_assoc]
theorem IsWeightVector.third_joint_of_generation_and_bounds (h : IsWeightVector P v x) (cm : IsSpecialPoint E) (σ : IsIntegralAutomorph) : B L (permutationTags J) (S σ x) = (I * (v ⬝ᵥ P.μ σ : ℤ)) • S σ x := by
  rw [bracket_conj_eq, h.tor (a := fun i => σ.symm (I * P.μ σ i)) (fun i => by rw [← galoisMap_symm_galoisMap σ (P.e i), ← galoisMap_bracket, LT.A.third_joint_of_generation_and_bounds, galoisMap_smul])
    fun i => ⟨_, by rw [← galoisMap_symm_galoisMap σ (P.f i), ← galoisMap_bracket, hDf2 P cm, galoisMap_smul]⟩, galoisMap_smul]
  simp [dotProduct, Finset.mul_sum, mul_left_comm]
theorem IsWeightVector.neg2 (h : IsWeightVector P v x) (a : S σ x ∈ W P) (e : ∀ i, S σ (coroot2 P i) = -coroot2 P i) : IsWeightVector P (-v) (S σ x) := ⟨a, fun i => by
  have := congrArg (S σ) (h.2 i)
  rw [galoisMap_bracket, e, galoisMap_smul, map_neg, LinearMap.neg_apply, neg_eq_iff_eq_neg] at this
  rw [this, neg_vecMul, map_intCast, Pi.neg_apply, Int.cast_neg, neg_smul]⟩
theorem IsWeightVector.powAct (h : IsWeightVector P v x) : IsWeightVector P (-v) (S powAct x) := h.neg2 ((degree_blockSum_ge P).conjMap_mem_generated h.1) (degree_blockSum_ge P).shift2
theorem conj_preserves_or_negates_weight (cm : IsSpecialPoint E) (p : LT.A.Place2 E σ (.refl ℂ)) : (∀ v x, IsWeightVector P v x → IsWeightVector P v (S σ x)) ∨ ∀ v x, IsWeightVector P v x → IsWeightVector P (-v) (S σ x) :=
  have i := fun i => ((degree_blockSum_ge P).hMemSmul i).monoElt (L := L) ((degree_blockSum_ge P).hMem54 i)
  (LT.A.Place2.eq_zero_of_zsmul_eq_zero cm p.symm).imp (fun k v x h => ⟨(degree_blockSum_ge P).galoisMap_mem_generated cm p h.1, fun j => by
    have := congrArg (S σ) (h.2 j)
    rwa [galoisMap_bracket, (i j).congr k, galoisMap_smul, map_intCast] at this⟩) fun k v x h =>
      h.neg2 ((degree_blockSum_ge P).galoisMap_mem_generated cm p h.1) fun j => ((i j).conj (σ := .refl ℂ) k).trans ((degree_blockSum_ge P).shift2 j)
variable (P) in
structure ComponentProjection (p : SquareMatrix n ℂ) : Prop where
  mem : ∀ x, p *ᵥ x ∈ W P
  stabilizer_proj_eq_of_cond_indep : ∀ x y, p *ᵥ B L x y = B L x (p *ᵥ y)
  id : ∀ x ∈ W P, p *ᵥ x = x
  line : ∀ v x y, v ≠ 0 → IsWeightVector P v x → x ≠ 0 → IsWeightVector P v y → ∃ c : ℂ, c • x = y
  span : W P ≤ Submodule.span ℂ (Set.range (coroot2 P) ∪ {x | x ≠ 0 ∧ ∃ v, v ≠ 0 ∧ LocalChartData3 A v ∧ IsWeightVector P v x})
variable (hIndexJ : J ∈ periodPoints2 L)
include hIndexJ
theorem exists_finite_fiber_values (id : ∀ x, ∀ y ∈ W P, B L x y ∈ W P) : ∃ p, ComponentProjection P p := by
  letI := hModLoc L ℂ
  letI := la L ℂ
  have := isKilling_of_period L ℂ hIndexJ
  let K : LieIdeal ℂ (Vec2 n ℂ) := { W P with lie_mem := fun h => id _ _ h }
  have := Top.U.lieIdeal_isKilling K
  have t := degree_blockSum_ge P
  obtain ⟨H, b, hSlTwoH, hSlTwoE, hSlTwoF⟩ := Top.U.exists_cartan_basis_of_generators (𝔤 := K) (Top.U.det_ne_zero_of_cartan P.isActiveSlot.1) P.isActiveSlot.1.two (e := fun i => ⟨P.e i, e_mem_generated i⟩)
    (f := fun i => ⟨P.f i, f_mem_generated i⟩) (fun i z => t.e0 i (congrArg Subtype.val z)) (fun i j => Subtype.ext (P.rel i j).1)
    (fun i j => Subtype.ext ((t.basisThreePointLimit i j).trans (by rw [← Int.cast_neg, Int.cast_smul_eq_zsmul]; rfl)))
    (fun i j d => Subtype.ext (t.hEq6 i j d)) (eq_top_iff.2 fun x _ => by
      obtain ⟨y, a, e⟩ := standard_le (W := (LieSubalgebra.map K.incl (lieSpan ℂ K (Set.range (fun i => ⟨P.e i, e_mem_generated i⟩) ∪
        Set.range fun i => ⟨P.f i, f_mem_generated i⟩))).toSubmodule) (fun _ a _ b => LieSubalgebra.lie_mem _ a b)
        (fun i => ⟨⟨_, subset_lieSpan (.inl ⟨i, rfl⟩), rfl⟩, _, subset_lieSpan (.inr ⟨i, rfl⟩), rfl⟩) x.2
      exact (Subtype.ext e : y = x) ▸ a)
  obtain ⟨p, p1, p2, hTripleSpec⟩ := Top.U.exists_killing_orthogonal_projection2 K
  obtain ⟨ι, _, β, w, hw⟩ := exists_weightBasis b
  have hHMatches : ∀ i, (b.h i).1 = coroot2 P i := fun i => by rw [← (b.sl2 i).lie_e_f, hSlTwoE, hSlTwoF]; rfl
  have hs : ∀ x ∈ H, x.1 ∈ Submodule.span ℂ (Set.range (coroot2 P)) := fun x m => Submodule.span_le
    (p := (Submodule.span ℂ (Set.range (coroot2 P))).comap K.incl.toLinearMap).2
      (Set.range_subset_iff.2 fun i => Submodule.subset_span ⟨i, (hHMatches i).symm⟩) (b.coe_cartan_eq_span.le m)
  have k : ∀ v x (a : IsWeightVector P v x) j, β.repr ⟨x, a.1⟩ j ≠ 0 → w j = v := fun v x a j => hw.wt fun z => Subtype.ext (a.tor
    (fun i => by have := congrArg Subtype.val (b.baseSupp_apply_smul_e i z); rw [hSlTwoE] at this; exact this.symm) fun i =>
      (Submodule.mem_span_singleton.1 (Submodule.span_le (p := (ℂ ∙ P.f i).comap ((B L).flip (P.f i))).2
        (Set.range_subset_iff.2 fun j => Submodule.mem_span_singleton.2 ⟨_, (t.basisThreePointLimit i j).symm⟩) (hs _ z.2))).imp fun _ => Eq.symm)
  refine ⟨LinearMap.toMatrix' p, fun x => ?_, fun x y => ?_, fun x a => ?_, fun v x y v0 a x0 a' => ?_, fun x a =>
    mem_of_basis_support_mem β (W := (Submodule.span ℂ _).comap K.incl.toLinearMap) (y := ⟨x, a⟩) fun j _ => ?_⟩
  · rw [LinearMap.toMatrix'_mulVec]; exact (p1 x).1
  · simp only [LinearMap.toMatrix'_mulVec]; exact hTripleSpec x y
  · rw [LinearMap.toMatrix'_mulVec]; exact p2 x a
  · obtain ⟨j, d⟩ := Finsupp.ne_iff.1 (β.repr.map_ne_zero_iff.2 fun z : (⟨x, a.1⟩ : K) = 0 => x0 (congrArg Subtype.val z))
    have l : ∀ y (a : IsWeightVector P v y), ∃ c : ℂ, c • (β j).1 = y := fun y a' => (Submodule.mem_span_singleton.1 (mem_of_basis_support_mem β (y := ⟨y, a'.1⟩)
      fun j' d' => hw.inj j j' ((k v x a j d).trans (k v y a' j' d').symm) ((k v x a j d).trans_ne v0) ▸
        Submodule.mem_span_singleton_self _)).imp fun _ => congrArg Subtype.val
    obtain ⟨⟨c, e⟩, c', rfl⟩ := And.intro (l x a) (l y a')
    exact ⟨c' / c, by rw [← e, smul_smul, div_mul_cancel₀ _ (left_ne_zero_of_smul (e.trans_ne x0))]⟩
  · by_cases z : w j = 0
    · exact Submodule.span_mono Set.subset_union_left (hs _ (hw.tor j z))
    refine Submodule.subset_span (.inr ⟨fun d => β.ne_zero j (Subtype.ext d), w j, z, hSlTwoH ▸ hw.mem_roots_map_of_eval_eq_zero j z, (β j).2, fun i => ?_⟩)
    have := congrArg Subtype.val (hw.norm_charpoly_root_le (b.h' i) j)
    simp only [b.baseSupp_apply_h', hSlTwoH] at this
    rw [← hHMatches]
    exact this.trans (congrArg (· • (β j).1) (by simp [vecMul, dotProduct]))
variable {p : SquareMatrix n ℂ} (R : ComponentProjection P p)
include R
theorem ComponentProjection.map_filter_compl (h : ∀ y ∈ W P, B L x y = 0) : p *ᵥ x = 0 := eq_zero_of_ad_eq_zero hIndexJ (ext_iff_mulVec.2 fun y => by
  rw [← bracket_apply, bracket_antisymm, ← R.stabilizer_proj_eq_of_cond_indep, bracket_antisymm, mulVec_neg, R.stabilizer_proj_eq_of_cond_indep, h _ (R.mem y), neg_neg, zero_mulVec])
variable (F : P.IsGaloisCompatible2)
include F
theorem ComponentProjection.agreeOff (q : ¬ LT.A.Place2 E σ (.refl ℂ)) (a : x ∈ W P) : p *ᵥ S σ x = 0 := R.map_filter_compl hIndexJ fun _ b => (degree_blockSum_ge P).stabilizer_proj_eq_of_cond_indep F q a b
theorem ComponentProjection.dim (cm : IsSpecialPoint E) : ∃ d : ℕ, ∀ (k : ℕ) (g : Fin k → Vec2 n ℂ), LinearIndependent ℂ g → (∀ i, g i ∈ W P) →
    (∀ σ, LT.A.Place2 E σ (.refl ℂ) → ∀ i, S σ (g i) ∈ Submodule.span ℂ (Set.range g)) → finrank ℂ (hbMem (Set.range g)) = d * k := by
  obtain ⟨θ, hThetaInj, -, hThetaAdd, hThetaMul, T, t1, t2⟩ := sum_product_of_injective_placement cm
  refine ⟨T.card, fun k g li m h => ?_⟩
  have e : hbMem (Set.range g) = Submodule.span ℂ (Set.range fun q : T × Fin k => S q.1.1 (g q.2)) :=
    le_antisymm (galoisSpan_le fun σ => Set.forall_mem_range.2 fun i => by
      obtain ⟨τ, a, b⟩ := t1 σ
      rw [← galoisMap_galoisMap_symm τ (S σ _), galoisMap_galoisMap τ.symm]
      exact Submodule.span_le (p := (Submodule.span ℂ (Set.range fun q : T × Fin k => S q.1.1 (g q.2))).comap (S τ)).2
        (Set.range_subset_iff.2 fun j => Submodule.subset_span ⟨(⟨τ, a⟩, j), rfl⟩) (h (σ.trans τ.symm)
          (fun u c d => τ.symm_apply_eq.2 (hThetaMul _ _ b u c d).symm) i))
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun q => conj_mem_galoisSpan _ ⟨_, rfl⟩))
  refine (congrArg (fun V : Submodule ℂ (Vec2 n ℂ) => finrank ℂ V) e).trans ((finrank_span_eq_card
    (Fintype.linearIndependent_iff.2 fun c z ⟨ρ, i⟩ => ?_)).trans (by simp))
  have := congrArg (fun u => p *ᵥ S ρ.1.symm u) z
  simp only [map_sum, galoisMap_smul, mulVec_sum, mulVec_smul, map_zero, mulVec_zero, Fintype.sum_prod_type] at this
  rw [Finset.sum_eq_single_of_mem ρ (Finset.mem_univ ρ) fun σ _ d => Finset.sum_eq_zero fun j _ => by
    rw [galoisMap_galoisMap, R.agreeOff hIndexJ F (fun q => d (Subtype.ext (t2 _ σ.2 _ ρ.2 (ρ.1.symm_apply_eq.1 (q θ hThetaInj hThetaAdd))))) (m j), smul_zero]] at this
  simp only [galoisMap_symm_galoisMap, R.id _ (m _)] at this
  exact (map_eq_zero ρ.1.symm).1 (Fintype.linearIndependent_iff.1 li _ this i)
end PureShimura2.normProduct.RealRootApproximation
