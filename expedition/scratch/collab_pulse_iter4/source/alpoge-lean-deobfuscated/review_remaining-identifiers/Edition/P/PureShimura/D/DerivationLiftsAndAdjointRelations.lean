/- Reading edition
Studies derivations acting on coordinate rings, comparing adjoint relations of
weight-filtered matrices and showing derivations extend along coordinate maps so that
bounded valuation data persists after correction.
-/

import P.PureShimura.W.WittPairCompatibleLiftEvaluation
import P.PureShimura.A.AdicTransportBasicLemmas
import P.PureShimura.F.FrobeniusLiftsOnPowerSeries
import P.PureShimura.F.FirstOrderTaylorEstimates

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.DualNumberAndFrobeniusLifts
open Matrix LatticeModel LatticeModel.K LatticeModel.A LatticeModel.TriBits Datum2
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex PreservesIntegralityOnKernel BoxTagIndex SchemeClass)

theorem change_support_weight_bound {n l m : ℕ} {H : Transfer4.WeightedLieData n l} {μ} {A : Type} [CommRing A] (G : LatticeModel.TriBits.TaggedIndex H μ A) {Γ c Γ' c' X : SquareMatrix n A} {q r t : A} {u v : Fin m → A}
    {Y : Fin m → Vec2 n A} (lw : Fin m → Fin n) (hl : ∀ j, H.wt (lw j) ⬝ᵥ μ < 0) (hsCompat : IsUnit (of fun i j => Y i (lw j)).det)
    (h1 : Γ' + Γ * X = ad H.L A (∑ j, u j • Y j) * Γ) (h2 : c' + c * t • X = ad H.L A (∑ j, v j • Y j) * c) (h : q • Γ = r • c)
    (f : isWeightTriangular H μ Γ) (f1 : isWeightTriangular H μ Γ') (f2 : isWeightTriangular H μ c') (un : IsUnit (q • Γ).det) : t • u = v ∧ q • t • Γ' = r • c' := by
  have E : ad H.L A (∑ j, (t • u - v) j • Y j) * q • Γ = q • t • Γ' - r • c' := by
    have : ∑ j, (t • u - v) j • Y j = t • ∑ j, u j • Y j - ∑ j, v j • Y j := by
      simp only [Pi.sub_apply, Pi.smul_apply, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_assoc]
    rw [this, L.ad_sub, L.ad_smul, sub_mul, smul_mul_assoc, mul_smul_comm, ← h1, h, mul_smul_comm, ← h2, smul_add r, ← smul_mul_assoc, ← h]
    simp only [smul_add, smul_mul_assoc, mul_smul_comm, smul_comm t q]
    abel
  have F : isWeightTriangular H μ (q • t • Γ' - r • c') := fun i j k => by simp [f1 i j k, f2 i j k]
  rw [← E] at F
  have s := G.weightDifference (isWeightTriangular_iff_subFamily.1 (weightLowerTriangular_of_mul_right (fun i j k => by simp [f i j k]) un.isRegular F))
  have z : t • u - v = 0 := vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 hsCompat) (Eq.trans (funext fun j => by_contra fun k =>
    (hl j).not_ge (s (lw j) fun z => k ((Finset.sum_apply _ _ _).symm.trans z))) (zero_vecMul _).symm)
  rw [z] at E
  exact ⟨sub_eq_zero.1 z, sub_eq_zero.1 (E.symm.trans (by simp [L.ad_zero]))⟩
def ofDerivation {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (d : Derivation R A A) : right2 A :=
  .mk' d.toLinearMap.toAddMonoidHom.toIntLinearMap d.leibniz
theorem map_ad_sum {n l m : ℕ} {H : Transfer4.WeightedLieData n l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R] (s : A →+* B) (x : R →+* A) (u : Fin m → A)
    (Y : Fin m → Vec2 n R) : (ad H.L A (∑ j, u j • fun r => x (Y j r))).map s = ad H.L B (∑ j, s (u j) • fun r => s.comp x (Y j r)) :=
  (ad_map_ringHom s _).symm.trans (congrArg _ (funext fun r => by simp [Finset.sum_apply]))
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {L N k : ℕ} {a a' : LevelStructure2 e L}
  {S B A : Type} [CommRing S] [CommRing B] [CommRing A] {𝓗 : Set (SquareMatrix D.n ℚ)} (ι : a.R →+* B) (ι' : a'.R →+* B) {ω : B} {ζ : e.w.V} (c : SquareMatrix e.s.N B)
  (x : a.R →+* S) (x' : a'.R →+* S) (Γ : SquareMatrix e.s.N S)
theorem triangular_iff {g : SquareMatrix e.s.N A} : normProduct.isWeightTriangular g ↔ isWeightTriangular e.H e.μ g := forall₂_congr fun i j => imp_congr_left (by
  have := e.hH.2.2 i
  have := e.hH.2.2 j
  rw [Fin.lt_def]
  omega)
theorem chain_of_normal (m : a ∈ e.𝒜 L) (h : TorsionApproximation p S) (δ : right2 S) (f) : δ (x f) = ∑ j, δ (x (a.t j)) * x (a.d j f) :=
  have := h.2
  let ⟨_, l⟩ := Witness.exists_frobeniusLift e m
  IsPrimrecBoundedIndex.EtaleIdentityChart.chain_of_normal (Witness.selectedChart_withinBounds e m l).intervalProjection2 (Ideal.mem_span_singleton_self (p : S)) (δ := δ.toLinearMap.toAddMonoidHom.comp x)
    (fun f g => (congrArg δ (map_mul x f g)).trans (δ.leibniz _ _)) a.dt f
variable (N k) in
def IsCompatibleSpecialization2 (s : S →+* A) (β : B →+* A) : Prop := s.comp x = β.comp ι ∧ s.comp x' = β.comp ι' ∧
  (p : A) ^ k • Γ.map s = (p : A) ^ N • c.map β ∧ IsUnit (p : A) ∧ IsUnit (s Γ.det)
variable {ι ι' c x x' Γ}
theorem exists_sqZeroDerivationHom_compatibleSpecialization (T : BoxTagIndex a a' 𝓗 B ι ι' ω ζ k c) (G : LatticeModel.TriBits.TaggedIndex e.H e.μ a.R) (m : a ∈ e.𝒜 L) (m' : a' ∈ e.𝒜 L) (h : TorsionApproximation p S) (f : isWeightTriangular e.H e.μ Γ)
    (g : TriBits a a' x x' Γ) (δ : right2 S) (i) (t : ∀ j, δ (x (a.t j)) = if i = j then 1 else 0) {s : S →+* A} {β}
    (o : IsCompatibleSpecialization2 N k ι ι' c x x' Γ s β) : ∃ (j : ℕ) (d : right2 B), IsCompatibleSpecialization2 N k ι ι' c x x' Γ (sqZeroDerivationHom s (p ^ j) δ) (sqZeroDerivationHom β 1 d) := by
  obtain ⟨j, d, d1, d2, d3⟩ := T.shiftDerivation i
  obtain ⟨hOneLeIOne, hThreeLeTwoPow, hOneLeCo, hKCoLe, hCubicLe⟩ := o
  have h1 := congrArg s.mapMatrix (g (.id _) (.id _) δ)
  have h2 := congrArg β.mapMatrix d3
  rw [← e.hH.2.1, PureShimura2.L.ad_smul] at h2
  simp only [Environment.selectCoordinateBlock, t, map_add, map_mul, RingHom.mapMatrix_apply, map_ad_sum, map_pow_smul, ← hThreeLeTwoPow] at h1 h2
  simp only [apply_ite s, map_one, map_zero, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hOneLeIOne] at h1
  rw [← ad_map_ringHom] at h2
  have hsCompat := a'.hsCompat.map (s.comp x')
  rw [RingHom.map_det] at hsCompat
  obtain ⟨hPhiEq, hPsiEq⟩ := change_support_weight_bound (G.map (β.comp ι)) (Y := fun j r => s.comp x' (a'.A j r)) (fun j => (e.s.low j).1) (fun j => by
      have := e.hH.2.2 (e.s.low j).1
      rw [(e.s.low j).2] at this
      simp at this
      omega) hsCompat h1 h2 hOneLeCo (isWeightTriangular_map f s) (fun i j l => by simp [f i j l])
    (fun i j l => by simp [triangular_iff.1 T.lie.1 i j l]) (by
      rw [det_smul]
      rw [RingHom.map_det] at hCubicLe
      exact ((hKCoLe.pow _).pow _).mul hCubicLe)
  have hCongrA := RingHom.congr_fun hOneLeIOne
  have hCongrB := RingHom.congr_fun hThreeLeTwoPow
  have hCongrFun := congrFun hPhiEq
  simp only [RingHom.comp_apply, Pi.smul_apply, smul_eq_mul] at hCongrA hCongrB hCongrFun
  refine ⟨j, d, RingHom.ext fun r => TrivSqZeroExt.ext ?_ ?_, RingHom.ext fun r => TrivSqZeroExt.ext ?_ ?_,
    Matrix.ext fun u v => TrivSqZeroExt.ext ?_ ?_, TrivSqZeroExt.isUnit_iff_isUnit_fst.2 hKCoLe,
    TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by rwa [derivationHom_fst])⟩
  · simp [derivationHom_fst, hCongrA]
  · simp [dualNumberHom_snd, chain_of_normal x m h δ r, t, d1, hCongrA]
  · simp [derivationHom_fst, hCongrB]
  · simp only [RingHom.comp_apply, dualNumberHom_snd, chain_of_normal x' m' h δ r, d2 r, map_sum, map_mul, Finset.mul_sum, ← mul_assoc, hCongrB, hCongrFun, one_mul, mul_comm]
  · simpa [derivationHom_fst] using congrFun₂ hOneLeCo u v
  · simpa [derivationHom_fst, dualNumberHom_snd] using congrFun₂ hPsiEq u v
open MvPowerSeries in
theorem compatible_family_of_fiber_data (output : boundedFiberWitnesses) : EquivariantFiberLiftExists := fun D 𝒞 g _ => (curve_point_gives_solution g.hH.1).imp fun c h => ⟨h.1, by
  rintro p _ e rfl l M hMProp a m a' m' N κ
  have := (e.approxData.phi _ a m).1
  have := a.torsion_bound_of_projection_inputs
  have := hermitianDomain2 a.eq_one_of_pow_eq_one_of_reduction
  have := (e.w.V.subtype.comp e.ι).charZero
  by_cases n : ∃ α₀, congruentModAwayFromP (3 * M) (auxWidth p α₀) κ
  swap
  · exact ⟨1, one_ne_zero, fun α _ _ _ _ _ _ _ t => (n ⟨α, t.2.1⟩).elim⟩
  obtain ⟨α₀, g⟩ := n
  obtain ⟨B, _, ι, ι', ω, ζ, k, c, T⟩ := e.approxData.tg M hMProp a m a' m' (2 * N) False α₀
  obtain ⟨P, P0, hP⟩ := doubleCoverPoly ι (Sum.elim (ι' ∘ a'.t) fun l : _ × _ => c l.1 l.2) (Sum.elim 1 fun _ => p ^ k) (Sum.elim 1 fun _ => p ^ (2 * N))
    (Sum.rec (fun _ => one_ne_zero) fun _ => (a.eq_one_of_pow_eq_one_of_reduction.pow k).ne_zero)
    (Sum.rec (fun l => (T.alg _ (.inl ⟨l, rfl⟩)).1) fun l => (T.alg _ (.inr ⟨l.1, l.2, rfl⟩)).1)
  refine ⟨P, P0, fun α y x x' Γ ht f fl ⟨t1, t2, E, E', o, o', t⟩ => ?_⟩
  obtain ⟨c', c1, c2⟩ := exists_factor_of_pow_smul_eq (k := k) t
  obtain ⟨z, -, hZOrth, hTopGram, rfl⟩ := (T.periodPoints2 _ _ c').2 ⟨α, (weightLevelSet (three_mul_pos_of_coprime hMProp) g).2 ⟨t1, t2, False.elim⟩, y, E, E', o, o', c1⟩
  have b : IsCompatibleSpecialization2 (2 * N) k ι ι' c x x' Γ (e.w.V.subtype.comp (e.ι.comp constantCoeff)) (e.w.V.subtype.comp z) :=
    ⟨congrArg e.w.V.subtype.comp hZOrth.symm, congrArg e.w.V.subtype.comp hTopGram.symm, c2.symm, (Nat.cast_ne_zero.2 fact_prime.ne_zero).isUnit,
      by rw [RingHom.map_det]; exact det_unit_and_eq_inv_mul_vec o' t1 t⟩
  have v := @eq_zero_of_closure e.W _ (Fin e.s.m) _ _ (fun u => ∀ (A : Type) [CommRing A] (s : _ →+* A) β, IsCompatibleSpecialization2 (2 * N) k ι ι' c x x' Γ s β → s u = 0)
    (fun u h => Subtype.ext (Subtype.ext (h ℂ _ _ b))) fun u i hu A _ s β o => by
    obtain ⟨j, d, o'⟩ := exists_sqZeroDerivationHom_compatibleSpecialization T ((h.2 p _ fact_prime l (Witness.coe_add_le_add2 e.toTaggedSlotIndex)).2 _ _ a.torsion_bound_of_projection_inputs (Ideal.mem_span_singleton_self _)) m m'
      (AuxiliaryHypothesis.mvPowerSeries (output.2 p e.toLoc).2.1) f fl (ofDerivation (pderiv i)) i (fun j => by
        obtain ⟨c, h⟩ := ht j
        show pderiv i _ = _
        simp [h, pderiv_X, Pi.single_apply, eq_comm]) o
    exact (o.2.2.2.1.pow j).mul_right_eq_zero.1 ((dualNumberHom_snd s _ (ofDerivation (pderiv i)) u).symm.trans (congrArg TrivSqZeroExt.snd (hu _ _ _ o')))
  refine ⟨fun i => v fun A _ s β o => ?_, fun i j => v fun A _ s β o => ?_⟩ <;> rw [Polynomial.hom_eval₂, o.1]
  · exact hP (.inl i) A β _ (congrArg _ (RingHom.congr_fun o.2.1 _))
  · exact hP (.inr (i, j)) A β _ (by simpa using congrFun₂ o.2.2.1 i j)⟩

end PureShimura2.FrobeniusChartsAndTransfer.DualNumberAndFrobeniusLifts
