/- Reading edition
Packages compatibility data between two Lie data sets via a number field projection, and
studies the induced ℓ-adic coordinate map, its kernel idempotent, Lie compatibility, and
lifting of spans.
-/

import P.PureShimura.C.CentralizerTransportAlongLieEmbedding

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E7
open Matrix PureShimura2.L PureShimura2.GeometricPointStabilizers PureShimura2.E PureShimura2.E.Estimates31 PureShimura2.Top.U Module NumberField
open PureShimura2.LinearGroup (weights5 intCastVec_injective int_cast_mulVec_rat)
open W (AdmissibleExtension reindexRat isIrreducibleDatum)
variable {F : Type} [Field F] [NumberField F] {D₀ D : Datum2}
structure pairConsistencyIndicator (ι : SymplecticGrowth D₀ D) (ω : F →+* SquareMatrix D.n ℚ) (e : SquareMatrix D₀.n F) (P : weights5 D₀.n D.n F) : Prop where
  scaleChain : isIrreducibleDatum D
  quarterMin : ∃ X, AdmissibleExtension D₀ D ι 1 X
  lieCenter : Set.range ω = W.boundedIntegralGeneratorData D
  localShiftPoint : ∀ a, matrixCentralizer a ∈ Submodule.span ℤ {v | ∃ (b : 𝓞 F) (x : Vec2 D₀.n ℤ), v = ω b *ᵥ ι *ᵥ matrixCentralizer x}
  lt : AuxVar2 D₀.L e P
  ad_intertwine : IsAdjointIntertwiner D.L D₀.L P
  om : ∀ f, P * hqMem3 F (ω f) = f • P
  io : P * hqMem3 F ι = e
theorem exists_idempotent_splitting [IsTotallyReal F] (s : isIrreducibleDatum D₀) {ε : SquareMatrix D₀.n F} (c : ε ∈ adCentralizer D₀.L F) (id : ε * ε = ε) (ε0 : ε ≠ 0)
    (e2 : ∀ X ∈ adCentralizer D₀.L F, ∃ t : F, X * ε = t • ε) : ∃ D ι ω P, pairConsistencyIndicator (D := D) ι ω ε P := by
  obtain ⟨m, P, hm, h⟩ := localShiftPoint c id
  obtain ⟨L', l⟩ := h.uniform_points_of_bounds
  obtain ⟨ω, hω⟩ := h.logDeriv2
  obtain ⟨ι, hι⟩ := h.exists_int_matrix (k := D₀.n) 1
  rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one] at hι
  have pt := fun y (p : y ∈ periodPoints2 D₀.L) => h.point2 l hι p
  have gen : ∀ f x, P *ᵥ padicVal F (ω f *ᵥ Estimates31.queryKey ι *ᵥ x) = ε *ᵥ (f • padicVal F x) := fun f x => by
    rw [← ratCastMatrix_mulVec, ← ratCastMatrix_mulVec, mulVec_mulVec, hω, mulVec_mulVec, Matrix.smul_mul, hι, smul_mulVec, mulVec_smul]
  have hVectorExpansion : ∀ x w, P *ᵥ padicVal F x = ε *ᵥ w → x = ∑ i, ω (w i) *ᵥ Estimates31.queryKey ι *ᵥ Pi.single i 1 := fun x w q => h.eq_of_proj_mulVec_eq (by
    rw [show padicVal F (∑ i, ω (w i) *ᵥ Estimates31.queryKey ι *ᵥ Pi.single i 1) = ∑ i, padicVal F (ω (w i) *ᵥ Estimates31.queryKey ι *ᵥ Pi.single i 1) from
      funext fun a => by simp only [padicVal, Finset.sum_apply, Rat.cast_sum], mulVec_sum, q, congrArg ε.mulVec (pi_eq_sum_univ' w),
      mulVec_sum]
    simp only [gen, ratVecCast_single_one])
  have dq := fun x => hVectorExpansion x (P *ᵥ padicVal F x) (by rw [mulVec_mulVec, h.perm_apply_eq_of_fixes_torsion])
  have hPIntertwines : ∀ x, P * hqMem3 F (ad L' ℚ (Estimates31.queryKey ι *ᵥ x)) = hqMem3 F (ad D₀.L ℚ x) * P := fun x => by
    rw [← ad_ratCast_eq_ratCastMatrix_ad, l, ← ratCastMatrix_mulVec, mulVec_mulVec, hι, h.ad_proj_mulVec_mul_eq, ad_ratCast_eq_ratCastMatrix_ad]
  have ad_intertwine : ∀ x, Estimates31.queryKey ι * ad D₀.L ℚ x = ad L' ℚ (Estimates31.queryKey ι *ᵥ x) * Estimates31.queryKey ι := fun x => h.eq_of_proj_mul_ratCastMatrix_eq (by
    rw [castMatrix_mul6, castMatrix_mul6, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPIntertwines, Matrix.mul_assoc _ P, hι, ← ad_ratCast_eq_ratCastMatrix_ad, mem_centralizer_iff3.1 c])
  have ker := (s.2 (LinearMap.ker (Estimates31.queryKey ι).mulVecLin) fun x y (e : Estimates31.queryKey ι *ᵥ y = 0) => show Estimates31.queryKey ι *ᵥ _ = 0 by
    rw [mulVec_mulVec, ad_intertwine, ← mulVec_mulVec, e, mulVec_zero]).resolve_right fun t => ε0 (by
      rw [← hι, ext_iff_mulVec.2 fun v => (show Estimates31.queryKey ι *ᵥ v = 0 from t.ge (Submodule.mem_top (x := v))).trans (zero_mulVec v).symm,
        ratCastMatrix_zero, Matrix.mul_zero])
  have mem_centralizer : ∀ f, ω f ∈ adCentralizer L' ℚ := fun f => mem_centralizer_iff3.2 fun z => h.eq_of_proj_mul_ratCastMatrix_eq (by
    rw [castMatrix_mul6, castMatrix_mul6, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hω, ← ad_ratCast_eq_ratCastMatrix_ad, Matrix.smul_mul, l, Matrix.mul_assoc, hω, Matrix.mul_smul])
  have lieCenter : ∀ ψ ∈ adCentralizer L' ℚ, ∃ f, ω f = ψ := fun ψ a => by
    have b : P * hqMem3 F (ψ * Estimates31.queryKey ι) ∈ adCentralizer D₀.L F := mem_adCentralizer_of_comm_ratCast fun x => by
      rw [Matrix.mul_assoc, ← castMatrix_mul6, Matrix.mul_assoc, ad_intertwine, ← Matrix.mul_assoc ψ, mem_centralizer_iff3.1 a, Matrix.mul_assoc, castMatrix_mul6,
        ← Matrix.mul_assoc, hPIntertwines, Matrix.mul_assoc]
    obtain ⟨t, q⟩ := e2 _ b
    rw [adCentralizer_mul_comm D₀.mem b c, ← Matrix.mul_assoc, h.perm_apply_eq_of_fixes_torsion, ← hι, ← Matrix.smul_mul, ← hω, Matrix.mul_assoc, ← castMatrix_mul6] at q
    refine ⟨t, ext_iff_mulVec.2 fun x => ?_⟩
    rw [dq x, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec, mulVec_mulVec _ ψ, adCentralizer_mul_comm (pt _ D₀.mem) (mem_centralizer t) (mem_centralizer _), adCentralizer_mul_comm (pt _ D₀.mem) a (mem_centralizer _), ← mulVec_mulVec,
      ← mulVec_mulVec, mulVec_mulVec _ ψ, h.eq_of_proj_mul_ratCastMatrix_eq q, ← mulVec_mulVec]
  refine ⟨⟨m, L', _, pt _ D₀.mem⟩, Estimates31.queryKey ι, ω, P, isIrreducibleDatum_of_centralizer_division (fun z => s.1 ?_) fun a u z => ?_, ⟨(killingMatrix2 L' ℤ).det.natAbs,
    ⟨1, one_pos, le_rfl, fun i k => (Rat.den_intCast _).dvd⟩, ?_, ad_intertwine, fun y a => map_mem_hermitianDomain pt a, (Int.abs_eq_natAbs _).le,
      fun x _ => ?_⟩, Set.ext fun ψ => ⟨?_, fun a => lieCenter ψ (mem_centralizer_iff3.2 a)⟩, fun x => ?_, h, l, hω, hι⟩
  · have : D₀.y₀ ∈ project2 ((⊥ : RationalSubspace m).comap (Estimates31.queryKey ι).mulVecLin) := mem_realSpan_comap_iff.2 ((show realMatrix (Estimates31.queryKey ι) *ᵥ D₀.y₀ = 0 from z) ▸ zero_mem _)
    rw [Submodule.comap_bot, ker] at this
    exact (realSpan_le_iff (W := ⊥)).2 (fun x a => by rw [(Submodule.mem_bot ℚ).1 a]; exact funext fun _ => Rat.cast_zero) this
  · obtain ⟨f, rfl⟩ := lieCenter a u
    exact ⟨ω f⁻¹, by rw [← map_mul, mul_inv_cancel₀ fun q => z (by rw [q, map_zero]), map_one]⟩
  · exact (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 ker)).trans (finrank_fin_fun ℚ)
  · rw [dq x]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, _, mem_centralizer_iff3.1 (mem_centralizer _), rfl⟩
  · rintro ⟨f, rfl⟩
    exact mem_centralizer_iff3.1 (mem_centralizer f)
  · obtain ⟨P₀, q⟩ := h.int
    rw [hVectorExpansion (matrixCentralizer x) (optionExtend F ∘ (P₀ *ᵥ fun i => x i)) (by
      rw [mapMatrix_mulVec, mulVec_mulVec, ← q]
      exact congrArg _ (funext fun i => (Rat.cast_intCast _).trans (map_intCast (optionExtend F) _).symm))]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, Pi.single i 1, by rw [cast_single_eq_single]; rfl⟩
variable {l : ℕ} [Fact l.Prime] {ι : SymplecticGrowth D₀ D} {ω : F →+* SquareMatrix D.n ℚ} {e : SquareMatrix D₀.n F} {P : weights5 D₀.n D.n F} (i : F →+* isPrimrecApproximation l)
variable (P) in
def selectByKeyOrder : Vec2 D.n ℚ_[l] →ₗ[ℚ_[l]] Vec2 D₀.n (isPrimrecApproximation l) :=
  (P.map i).mulVecLin.restrictScalars ℚ_[l] ∘ₗ (Algebra.linearMap ℚ_[l] (isPrimrecApproximation l)).compLeft _
omit [NumberField F] in
theorem coordMap_apply2 (b : Vec2 D.n ℚ_[l]) : selectByKeyOrder P i b = P.map i *ᵥ (padicAlgebraMap l ∘ b) := rfl
variable (P) in
structure FieldInequalityAt (ε : SquareMatrix D.n ℚ_[l]) : Prop where
  c : ε ∈ adCentralizer D.L ℚ_[l]
  id : ε * ε = ε
  ker : ∀ b, selectByKeyOrder P i b = 0 ↔ ε *ᵥ b = 0
variable {i} {ε : SquareMatrix D.n ℚ_[l]} {a b : Vec2 D.n ℚ_[l]} {V : centralizerSet D.n ℚ_[l]}
omit [NumberField F] in
theorem FieldInequalityAt.perm_apply_eq_of_fixes_torsion (t : FieldInequalityAt P i ε) (b : Vec2 D.n ℚ_[l]) : selectByKeyOrder P i (ε *ᵥ b) = selectByKeyOrder P i b :=
  sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((t.ker _).2 (by rw [mulVec_sub, mulVec_mulVec, t.id, sub_self])))
omit [NumberField F] in
theorem FieldInequalityAt.inj (t : FieldInequalityAt P i ε) (u : ε *ᵥ a = a) (v : ε *ᵥ b = b) (h : selectByKeyOrder P i a = selectByKeyOrder P i b) : a = b := by
  have := (t.ker (a - b)).1 (by rw [map_sub, h, sub_self])
  rwa [mulVec_sub, u, v, sub_eq_zero] at this
namespace pairConsistencyIndicator
variable (h : pairConsistencyIndicator ι ω e P)
include h
omit [Fact l.Prime] in
theorem mem_centralizer (f : F) : ω f ∈ adCentralizer D.L ℚ := mem_centralizer_iff3.2 (h.lieCenter.le ⟨f, rfl⟩)
omit [Fact l.Prime] in
theorem int (b : 𝓞 F) : ∃ A, ω b = Transfer4.queryKey A := by
  obtain ⟨P₀, q⟩ := h.lt.int
  obtain ⟨B, r⟩ := h.lt.exists_int_matrix (b • P₀)
  refine ⟨B, h.lt.eq_of_proj_mul_ratCastMatrix_eq ((h.om b).trans (Eq.trans ?_ r.symm))⟩
  rw [q, ← Matrix.mul_smul]
  exact congrArg _ (Matrix.ext fun _ _ => (map_mul (optionExtend F) _ _).symm)
omit [Fact l.Prime] in
theorem height_bound_of_growth_and_placement (a : Vec2 D.n ℤ) : matrixCentralizer a ∈ Submodule.span ℤ {v | ∃ z x, E.boundedIntegralGeneratorData D ⊤ z ∧ v = Transfer4.queryKey z *ᵥ ι *ᵥ matrixCentralizer x} := by
  refine Submodule.span_mono ?_ (h.localShiftPoint a)
  rintro _ ⟨b, x, rfl⟩
  obtain ⟨A, r⟩ := h.int b
  refine ⟨A, x, fun a _ => ⟨trivial, fun b' _ => intCastVec_injective ?_⟩, by rw [r]⟩
  simp only [int_cast_mulVec_rat]
  rw [show LinearGroup.queryKey (ad D.L ℤ a) = _ from ad_map_ringHom (Int.castRingHom ℚ) a]
  exact mulVec_ad_comm (r ▸ h.mem_centralizer b : Transfer4.queryKey A ∈ _) _ _
theorem monoElt (a b) : selectByKeyOrder P i (ad D.L ℚ_[l] a *ᵥ b) = ad D₀.L _ (selectByKeyOrder P i a) *ᵥ selectByKeyOrder P i b := by
  rw [coordMap_apply2, mapMatrix_mulVec, ad_map_ringHom, (lieHom_map i h.ad_intertwine).monoElt, coordMap_apply2, coordMap_apply2]
theorem pm {r : ℕ} (A : weights5 D.n r ℚ) (b) : selectByKeyOrder P i (hqMem3 ℚ_[l] A *ᵥ b) = (P * hqMem3 F A).map i *ᵥ (padicAlgebraMap l ∘ b) := by
  rw [coordMap_apply2, mapMatrix_mulVec, map_ratCastMatrix, mulVec_mulVec, Matrix.map_mul, map_ratCastMatrix]
theorem select_mulVec_eq_smul (f : F) (b) : selectByKeyOrder P i (hqMem3 ℚ_[l] (ω f) *ᵥ b) = i f • selectByKeyOrder P i b := by
  rw [h.pm, h.om, coordMap_apply2, ← smul_mulVec]
  exact congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_mul i _ _)
theorem stack (b) : selectByKeyOrder P i (hqMem3 ℚ_[l] ι *ᵥ b) = e.map i *ᵥ (padicAlgebraMap l ∘ b) := by rw [h.pm, h.io]
theorem mulVec_select (b) : e.map i *ᵥ selectByKeyOrder P i b = selectByKeyOrder P i b := by rw [coordMap_apply2, mulVec_mulVec, ← Matrix.map_mul, h.lt.perm_apply_eq_of_fixes_torsion]
theorem map_mem_and_idempotent : e.map i ∈ adCentralizer D₀.L (isPrimrecApproximation l) ∧ e.map i * e.map i = e.map i := ⟨map_mem_centralizer i h.lt.cf, by rw [← Matrix.map_mul, h.lt.id]⟩
theorem top {N : centralizerSet D₀.n (isPrimrecApproximation l)} (u : ∀ b, selectByKeyOrder P i b ∈ N) (x) : e.map i *ᵥ x ∈ N :=
  mem_of_basis_mem2 (V := N.comap (e.map i).mulVecLin) (fun v => by
    rw [Submodule.mem_comap, mulVecLin_apply, ← map_ratVec (padicAlgebraMap l), ← h.stack]; exact u _) x
variable (i) in
theorem exists_heightConductorBound : ∃ ε, FieldInequalityAt P i ε := by
  obtain ⟨ε, c, d, r⟩ := consequence_of_common_and_shared D.mem (N := LinearMap.ker (selectByKeyOrder P i)) (eq_top_iff2.2 fun x b u => by
    rw [LinearMap.mem_ker, h.monoElt, LinearMap.mem_ker.1 u, mulVec_zero])
  refine ⟨1 - ε, sub_mem (one_mem _) c, IsIdempotentElem.one_sub d, fun b => ?_⟩
  rw [← LinearMap.mem_ker, ← r, mem_range_idempotent_iff d, sub_mulVec, one_mulVec, sub_eq_zero, eq_comm]
theorem diagonal_equalizer_stable (s : ∀ f, ∀ v ∈ V, hqMem3 ℚ_[l] (ω f) *ᵥ v ∈ V) {c} (m : c ∈ Algebra.adjoin ℚ_[l] (Set.range i)) :
    ∀ w ∈ V.map (selectByKeyOrder P i), c • w ∈ V.map (selectByKeyOrder P i) := by
  induction m using Algebra.adjoin_induction with
  | mem c m => exact fun _ ⟨v, u, q⟩ => m.elim fun f r => ⟨_, s f v u, by rw [h.select_mulVec_eq_smul, r, q]⟩
  | algebraMap c => exact fun w u => by rw [algebraMap_smul]; exact Submodule.smul_mem _ c u
  | add a b _ _ p q => exact fun w u => by rw [add_smul]; exact add_mem (p w u) (q w u)
  | mul a b _ _ p q => exact fun w u => by rw [mul_smul]; exact p _ (q w u)
theorem change_support_weight_bound (t : FieldInequalityAt P i ε) (s : ∀ f, ∀ v ∈ V, hqMem3 ℚ_[l] (ω f) *ᵥ v ∈ V) (m : selectByKeyOrder P i b ∈ Submodule.span (isPrimrecApproximation l) (selectByKeyOrder P i '' (V : Set _))) :
    ε *ᵥ b ∈ V := by
  let A := Algebra.adjoin ℚ_[l] (Set.range i)
  let E := A.toIntermediateField fun x u => A.inv_mem_of_algebraic (x := ⟨x, u⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨φ, q⟩ := (Algebra.linearMap E (isPrimrecApproximation l)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap E (isPrimrecApproximation l)).injective)
  have en : ∀ b (t : isPrimrecApproximation l), (fun k => (φ ((t • selectByKeyOrder P i b) k)).1) = (φ t).1 • selectByKeyOrder P i b := fun b t => funext fun k => by
    have : selectByKeyOrder P i b k ∈ A := show ∑ j, i (P k j) * padicAlgebraMap l (b j) ∈ A from sum_mem fun j _ =>
      A.mul_mem (Algebra.subset_adjoin (Set.mem_range_self _)) (A.algebraMap_mem _)
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (φ t).1]
    exact congrArg Subtype.val (linearForm_algebraMap_mul φ ⟨_, this⟩ t)
  have k : ∀ w ∈ Submodule.span (isPrimrecApproximation l) (selectByKeyOrder P i '' (V : Set _)), ∀ t : isPrimrecApproximation l, (fun k => (φ ((t • w) k)).1) ∈ V.map (selectByKeyOrder P i) := fun w u => by
    induction u using Submodule.span_induction with
    | mem w u => exact fun t => by obtain ⟨v, u, rfl⟩ := u; rw [en]; exact h.diagonal_equalizer_stable s (φ t).2 _ ⟨v, u, rfl⟩
    | zero => exact fun t => by simp only [smul_zero, Pi.zero_apply, map_zero]; exact zero_mem _
    | add x y _ _ p q => exact fun t => by simp only [smul_add, Pi.add_apply, map_add]; exact add_mem (p t) (q t)
    | smul c x _ p => exact fun t => by rw [smul_smul]; exact p _
  obtain ⟨v, u, r⟩ := k _ m 1
  rw [en, show φ 1 = 1 from LinearMap.congr_fun q 1, OneMemClass.coe_one, one_smul, ← sub_eq_zero, ← map_sub, t.ker, mulVec_sub,
    sub_eq_zero] at r
  exact r ▸ endo_preserves_of_rat_generators (fun X c => (h.lieCenter.ge (mem_centralizer_iff3.1 c)).elim fun f q => q ▸ s f) t.c v u
theorem lift (t : FieldInequalityAt P i ε) {w} (u : ∀ k, w k ∈ Submodule.span ℚ_[l] (Set.range i)) (v : e.map i *ᵥ w = w) :
    ∃ b, ε *ᵥ b = b ∧ selectByKeyOrder P i b = w := by
  obtain ⟨b, -, q⟩ : w ∈ (⊤ : centralizerSet D.n ℚ_[l]).map (selectByKeyOrder P i) := by
    rw [← v, pi_eq_sum_univ' w, mulVec_sum]
    refine sum_mem fun k _ => ?_
    rw [mulVec_smul, ← ratVecCast_single_one, ← map_ratVec (padicAlgebraMap l), ← h.stack]
    exact h.diagonal_equalizer_stable (V := ⊤) (fun _ _ _ => trivial) (Algebra.span_le_adjoin _ _ (u k)) _ ⟨_, trivial, rfl⟩
  exact ⟨ε *ᵥ b, by rw [mulVec_mulVec, t.id], (t.perm_apply_eq_of_fixes_torsion b).trans q⟩
theorem hProd5 (u : a ∈ lieNormalizer D.L V) : selectByKeyOrder P i a ∈ lieNormalizer D₀.L (Submodule.span (isPrimrecApproximation l) (selectByKeyOrder P i '' (V : Set _))) :=
  compat_iff.2 ((Submodule.span_le (p := (Submodule.span (isPrimrecApproximation l) (selectByKeyOrder P i '' (V : Set _))).comap (ad D₀.L _ (selectByKeyOrder P i a)).mulVecLin)).2
    fun _ ⟨v, w, q⟩ => Submodule.subset_span ⟨_, compat_iff.1 u v w, q ▸ h.monoElt a v⟩)
theorem bracket2 (hTransfer45 : IdempotentEndoIsIntegral) (t : FieldInequalityAt P i ε) (d : SupportingConsequences D₀.L (LinearMap.range (e.map i).mulVecLin)) : Place2 D ε := by
  refine ⟨⟨t.id, mem_centralizer_iff3.1 t.c, ⟨fun z => d.1.1 (eq_bot_iff.2 fun _ ⟨x, q⟩ => q ▸ h.top (N := ⊥) (fun b => (t.ker b).2 (z.le ⟨b, rfl⟩)) x),
    eq_top_iff2.2 fun x _ ⟨b, q⟩ => ⟨_, (mulVec_ad_comm t.c x b).trans (congrArg _ q)⟩⟩, fun V ⟨z, n⟩ le _ ⟨b, q⟩ => ?_⟩,
    hTransfer45 F _ ω l ε h.int (endo_mem_of_rat_generators (fun X c => Submodule.subset_span ⟨X, h.lieCenter.ge (mem_centralizer_iff3.1 c), rfl⟩) t.c) t.id⟩
  obtain ⟨η, c, -, r⟩ := consequence_of_common_and_shared D.mem n
  obtain ⟨v, u, v0⟩ := (Submodule.ne_bot_iff V).1 z
  refine q ▸ h.change_support_weight_bound t (fun f w m => ?_) ((eq_range_of_le (V := Submodule.span (isPrimrecApproximation l) (selectByKeyOrder P i '' (V : Set _))) h.map_mem_and_idempotent.1 h.map_mem_and_idempotent.2 d
    ((Submodule.ne_bot_iff _).2 ⟨_, Submodule.subset_span ⟨v, u, rfl⟩,
    fun z => v0 (((mem_range_idempotent_iff t.id).1 (le u)).symm.trans ((t.ker v).1 z))⟩) (Submodule.span_le.2 fun _ ⟨x, _, q⟩ => ⟨_, q ▸ h.mulVec_select x⟩)
    (h.top fun b => h.hProd5 (n.ge trivial))).ge ⟨_, h.mulVec_select b⟩)
  obtain ⟨x, rfl⟩ := r.ge m
  exact r.le ⟨hqMem3 _ (ω f) *ᵥ x, by simp only [mulVecLin_apply, mulVec_mulVec, adCentralizer_mul_comm D.mem c (ratCastMatrix_mem_adCentralizer (h.mem_centralizer f))]⟩
open Polynomial in
theorem trace_zero_on_real_span (t : FieldInequalityAt P i ε) {i' : F →+* isPrimrecApproximation l} (d : ∃ a, ‖i a‖ ≠ ‖i' a‖) (b) : selectByKeyOrder P i' (ε *ᵥ b) = 0 := by
  obtain ⟨a, d⟩ := d
  have q : ∀ (j : F →+* isPrimrecApproximation l) (Q : ℚ_[l][X]) b, selectByKeyOrder P j (aeval (hqMem3 ℚ_[l] (ω a)) Q *ᵥ b) = aeval (j a) Q • selectByKeyOrder P j b := fun j Q => by
    induction Q using Polynomial.induction_on with
    | C c =>
      exact fun b => by
        rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, map_smul, algebraMap_smul]
    | add p q u v => exact fun b => by rw [map_add, map_add, add_mulVec, map_add, u, v, add_smul]
    | monomial k c u =>
      exact fun b => by
        rw [pow_succ, ← mul_assoc, map_mul, map_mul _ _ X, aeval_X, aeval_X, ← mulVec_mulVec, u, h.select_mulVec_eq_smul, mul_smul]
  have z := (t.ker _).1 ((q i (minpoly _ (i a)) b).trans (by rw [minpoly.aeval, zero_smul]))
  rw [mulVec_mulVec, adCentralizer_mul_comm D.mem t.c (Algebra.adjoin_le (Set.singleton_subset_iff.2 (ratCastMatrix_mem_adCentralizer (h.mem_centralizer a)))
    (aeval_mem_adjoin_singleton _ _)), ← mulVec_mulVec] at z
  refine (smul_eq_zero.1 ((q i' _ _).symm.trans ((congrArg _ z).trans (map_zero _)))).resolve_left fun r => d ?_
  obtain ⟨σ, s⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic _) r
  rw [← s, CompletionExtension.norm_galois_apply_eq]
end pairConsistencyIndicator
end PureShimura2.E7
