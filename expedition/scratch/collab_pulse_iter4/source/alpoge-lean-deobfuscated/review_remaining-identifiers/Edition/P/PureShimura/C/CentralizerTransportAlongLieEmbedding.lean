/- Reading edition
Studies the centralizer of the endomorphism algebra and builds a linear extension map
transporting centralizing matrices along a Lie embedding, proving it is multiplicative,
unital and preserves automorphisms.
-/

import P.PureShimura.Z.ZariskiClosureTorusConstruction

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E7
open Matrix PureShimura2.L PureShimura2.GeometricPointStabilizers PureShimura2.E.Estimates31 PureShimura2.Top.U Module PureShimura2.LinearGroup
open PureShimura2.E.TorsionApproximation hiding ad_map_ringHom mapMatrix_mulVec
open scoped PureShimura2.E.TorsionApproximation
open E (ComplexSubfield absoluteGaloisGroup FormAlgebra toPadicSquareMatrix UniformResiduesBelowDepth)
open W (AdmissibleExtension reindexRat)
variable {n m r : ℕ} {L : LieLattice2 n} {D₀ D : Datum2} {ι : SymplecticGrowth D₀ D} {K : Type} [Field K]
variable (L K) in
def linearCombo : Subalgebra K (SquareMatrix n K) := Subalgebra.centralizer K (adCentralizer L K)
theorem mem_filtration_iff2 {g : SquareMatrix n K} : g ∈ linearCombo L K ↔ ∀ X ∈ adCentralizer L K, g * X = X * g :=
  (Subalgebra.mem_centralizer_iff K).trans (forall₂_congr fun _ _ => eq_comm)
theorem ad_mem_centralizer (x : Vec2 n K) : ad L K x ∈ linearCombo L K := mem_filtration_iff2.2 fun _ c => (mem_centralizer_iff3.1 c x).symm
theorem inv_mem_centralizer {g g' : SquareMatrix n K} (h : g ∈ linearCombo L K) (i : g * g' = 1) : g' ∈ linearCombo L K := mem_filtration_iff2.2 fun X c => by
  rw [← mul_one (g' * X), ← i, ← mul_assoc, mul_assoc g', ← mem_filtration_iff2.1 h X c, ← mul_assoc, mul_eq_one_comm.1 i, one_mul]
variable [CharZero K]
theorem map_mem_centralizer2 {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') {g : SquareMatrix n K} (h : g ∈ linearCombo L K) : g.map f ∈ linearCombo L K' :=
  mem_filtration_iff2.2 fun _ => commute_of_commute_rational fun ω w => by rw [← map_ratCastMatrix f, ← Matrix.map_mul, ← Matrix.map_mul, mem_filtration_iff2.1 h _ (ratCastMatrix_mem_adCentralizer w)]
theorem ratCast_mem_centralizer {g : SquareMatrix n ℚ} (h : g ∈ linearCombo L ℚ) : hqMem3 K g ∈ linearCombo L K := map_mem_centralizer2 (Rat.castHom K) h
theorem uniformizationHoms_iff_mem {l : ℕ} [Fact l.Prime] {g : SquareMatrix D.n ℚ_[l]} : CommutesWithGenerators D g ↔ g ∈ linearCombo D.L ℚ_[l] :=
  ⟨fun h => mem_filtration_iff2.2 fun _ => commute_of_commute_rational fun ω w => h ω (mem_centralizer_iff3.1 w), fun h _ w => mem_filtration_iff2.1 h _ (ratCastMatrix_mem_adCentralizer (mem_centralizer_iff3.2 w))⟩
theorem mem_rat_centralizer_iff {g : SquareMatrix D.n ℚ} : g ∈ linearCombo D.L ℚ ↔ ∀ ω ∈ W.boundedIntegralGeneratorData D, g * ω = ω * g := mem_filtration_iff2.trans (forall_congr' fun _ => mem_centralizer_iff3.imp .rfl)
theorem eq_zero_of_killing_pairings_zero {J} (p : J ∈ periodPoints2 L) {v : Vec2 n K} (h : ∀ i, Pi.single i 1 ⬝ᵥ killingMatrix2 L K *ᵥ v = 0) : v = 0 :=
  eq_zero_of_mulVec_eq_zero (killing_det_ne_zero p) (funext fun i => by simpa using h i)
variable (ι K) in
def hj3 : weights5 D₀.n D.n K := (killingMatrix2 D₀.L K)⁻¹ * (hqMem3 K ι)ᵀ * killingMatrix2 D.L K
theorem killingAdjoint_pairing (a v) : a ⬝ᵥ killingMatrix2 D₀.L K *ᵥ hj3 ι K *ᵥ v = (hqMem3 K ι *ᵥ a) ⬝ᵥ killingMatrix2 D.L K *ᵥ v := by
  rw [hj3, mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ (killing_det_ne_zero D₀.mem).isUnit, Matrix.one_mul,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem killingAdjoint_conj_mem_endo (h : Top.U.IsAdjointIntertwiner D₀.L D.L ι) {ω} (c : ω ∈ adCentralizer D.L K) : hj3 ι K * ω * hqMem3 K ι ∈ adCentralizer D₀.L K :=
  mem_centralizer_iff3.2 fun x => ext_iff_mulVec.2 fun b => sub_eq_zero.1 (eq_zero_of_killing_pairings_zero D₀.mem fun i => by
    simp only [← mulVec_mulVec]
    rw [mulVec_sub, dotProduct_sub, killingAdjoint_pairing, (h.splitting_map K).monoElt, mulVec_ad_comm c, ← neg_neg (_ ⬝ᵥ _ *ᵥ ad D₀.L K x *ᵥ _), ← killing_ad_mulVec_left, killingAdjoint_pairing,
      (h.splitting_map K).monoElt, killing_ad_mulVec_left, neg_neg, sub_self])
structure CentralizerExtensionData (ι : SymplecticGrowth D₀ D) where
  m : Fin D.n → ℕ
  O : ∀ j, Fin (m j) → SquareMatrix D.n ℤ
  x : ∀ j, Fin (m j) → Vec2 D₀.n ℤ
  J : weights5 D.n D₀.n ℤ
  j : LinearGroup.queryKey J = ι
  o : ∀ j k, LinearGroup.queryKey (O j k) ∈ adCentralizer D.L ℚ
  one : ∀ j, ∑ k, (O j k * J) *ᵥ x j k = Pi.single j 1
  ad_intertwine : Top.U.IsAdjointIntertwiner D₀.L D.L ι
theorem integral_endo_cast_mem {z : SquareMatrix D.n ℤ} (h : E.boundedIntegralGeneratorData D ⊤ z) : LinearGroup.queryKey z ∈ adCentralizer D.L ℚ := mem_centralizer_iff3.2 fun y => by
  have e : ∀ i, LinearGroup.queryKey z * adLinear D.L ℚ (Pi.single i 1) = adLinear D.L ℚ (Pi.single i 1) * LinearGroup.queryKey z := fun i => by
    have := congrArg (·.map (Int.castRingHom ℚ)) (ext_iff_mulVec.2 fun b => (mulVec_mulVec _ _ _).symm.trans
      (((h (Pi.single i 1) trivial).2 b trivial).trans (mulVec_mulVec _ _ _)))
    simp only [Matrix.map_mul, ad_map_ringHom] at this
    rwa [show Int.castRingHom ℚ ∘ _ = _ from cast_single_eq_single i] at this
  rw [ad_eq_ad_linear, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem nonempty_extensionData_of_span {X : ℕ} (b : AdmissibleExtension D₀ D ι 1 X)
    (h : ∀ a, matrixCentralizer a ∈ Submodule.span ℤ {v | ∃ z x, E.boundedIntegralGeneratorData D ⊤ z ∧ v = Transfer4.queryKey z *ᵥ ι *ᵥ matrixCentralizer x}) : Nonempty (CentralizerExtensionData ι) := by
  choose m f g e using fun j => Submodule.mem_span_set'.1 (h (Pi.single j 1))
  choose z x c q using fun j k => (g j k).2
  obtain ⟨d, d0, d1, d2⟩ := b.1
  have hj : LinearGroup.queryKey (ι.map Rat.num) = ι := Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (Nat.dvd_one.1 (d1.antisymm d0 ▸ d2 i j))
  refine ⟨⟨m, z, fun j k => f j k • x j k, _, hj, fun j k => integral_endo_cast_mem (c j k), fun j => intCastVec_injective (Eq.trans ?_ (e j)), b.2.2.1⟩⟩
  refine (map_sum ((Int.castAddHom ℚ).compLeft _) _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [mulVec_smul, map_zsmul, q, ← mulVec_mulVec]
  exact congrArg _ ((int_cast_mulVec_rat _ _).trans (congrArg _ ((int_cast_mulVec_rat _ _).trans (congrArg (· *ᵥ _) hj))))
namespace CentralizerExtensionData
variable (t : CentralizerExtensionData ι)
def ex (R : Type) [CommRing R] : SquareMatrix D₀.n R →ₗ[R] SquareMatrix D.n R where
  toFun g := Matrix.of fun i j => (∑ k, (t.O j k * t.J).map (Int.castRingHom R) *ᵥ g *ᵥ (Int.castRingHom R ∘ t.x j k)) i
  map_add' g g' := Matrix.ext fun i j => by simp only [of_apply, add_mulVec, mulVec_add, Finset.sum_add_distrib, Pi.add_apply,
    Matrix.add_apply]
  map_smul' c g := Matrix.ext fun i j => by
    simp only [of_apply, smul_mulVec, mulVec_smul, ← Finset.smul_sum, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
theorem ex_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (g : SquareMatrix D₀.n R) : (t.ex R g).map f = t.ex R' (g.map f) :=
  Matrix.ext fun i j => by simp [ex, mulVec, dotProduct, mul_apply]
theorem norm_ex_le {l : ℕ} [Fact l.Prime] (g : SquareMatrix D₀.n ℚ_[l]) : ‖t.ex _ g‖ ≤ ‖g‖ := (matrix_norm_le_iff (norm_nonneg g)).2 fun i j => by
  simp only [ex, LinearMap.coe_mk, AddHom.coe_mk, of_apply, Finset.sum_apply, mulVec, dotProduct, Finset.mul_sum]
  iterate 3 refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg g) fun _ _ => ?_
  exact (norm_mul_le_of_norm_le_one (IsUltrametricDist.norm_intCast_le_one _ _) _).trans ((hProd5 (IsUltrametricDist.norm_intCast_le_one _ _) _).trans
    ((matrix_norm_le_iff (norm_nonneg g)).1 le_rfl _ _))
theorem ex_mulVec_single (g : SquareMatrix D₀.n K) (j) : t.ex K g *ᵥ Pi.single j 1 =
    ∑ k, hqMem3 K (LinearGroup.queryKey (t.O j k)) *ᵥ hqMem3 K ι *ᵥ g *ᵥ (Int.castRingHom K ∘ t.x j k) := by
  rw [mulVec_single_one]
  show ∑ k, (t.O j k * t.J).map (Int.castRingHom K) *ᵥ g *ᵥ (Int.castRingHom K ∘ t.x j k) = _
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.map_mul, ← mulVec_mulVec, ← congrArg (hqMem3 K) t.j]
  have q : ∀ {a b : ℕ} (A : weights5 a b ℤ), hqMem3 K (LinearGroup.queryKey A) = A.map (Int.castRingHom K) := fun A => Matrix.ext fun _ _ => Rat.cast_intCast _
  rw [q, q]
theorem ex_one : t.ex K 1 = 1 := Matrix.ext fun i j => by
  have := congrArg (Int.castRingHom K) (congrFun (t.one j) i)
  simp only [ex, LinearMap.coe_mk, AddHom.coe_mk, of_apply, one_mulVec, ← mapMatrix_mulVec, Finset.sum_apply, Function.comp_apply, map_sum] at this ⊢
  rw [this, one_apply, Pi.single_apply, apply_ite (Int.castRingHom K), map_one, map_zero]
include t in
theorem top {V : centralizerSet D.n K} (h : ∀ ω ∈ adCentralizer D.L ℚ, ∀ a, hqMem3 K ω *ᵥ hqMem3 K ι *ᵥ a ∈ V) (v : Vec2 D.n K) : v ∈ V := by
  rw [pi_eq_sum_univ' v]
  refine sum_mem fun j _ => V.smul_mem _ ?_
  rw [← one_mulVec (Pi.single j 1), ← t.ex_one, ex_mulVec_single]
  exact sum_mem fun k _ => h _ (t.o j k) _
include t in
theorem inj {A B : weights5 D.n r K} (h : ∀ ω ∈ adCentralizer D.L K, hj3 ι K * ω * A = hj3 ι K * ω * B) : A = B :=
  ext_iff_mulVec.2 fun v => sub_eq_zero.1 (eq_zero_of_killing_pairings_zero D.mem fun i => t.top (V := LinearMap.ker
    ((dotProductBilin K K).flip (killingMatrix2 D.L K *ᵥ (A *ᵥ v - B *ᵥ v)))) (fun ω w a => show (hqMem3 K ω *ᵥ hqMem3 K ι *ᵥ a) ⬝ᵥ killingMatrix2 D.L K *ᵥ (A *ᵥ v - B *ᵥ v) = 0 by
      rw [killingForm_centralizer_symm (ratCastMatrix_mem_adCentralizer w), ← killingAdjoint_pairing, mulVec_mulVec _ (hj3 ι K), mulVec_sub, mulVec_mulVec, h _ (ratCastMatrix_mem_adCentralizer w), mulVec_mulVec, sub_self,
        mulVec_zero, dotProduct_zero]) _)
include t in
theorem eq_of_mul_eq {A B : SquareMatrix D.n K} (a : A ∈ linearCombo D.L K) (b : B ∈ linearCombo D.L K) (e : A * hqMem3 K ι = B * hqMem3 K ι) : A = B :=
  ext_iff_mulVec.2 (t.top (V := LinearMap.eqLocus A.mulVecLin B.mulVecLin) fun ω w v => show A *ᵥ _ = B *ᵥ _ by
    rw [mulVec_mulVec, mulVec_mulVec _ B, mem_filtration_iff2.1 a _ (ratCastMatrix_mem_adCentralizer w), mem_filtration_iff2.1 b _ (ratCastMatrix_mem_adCentralizer w), ← mulVec_mulVec, ← mulVec_mulVec,
      mulVec_mulVec _ A, e, mulVec_mulVec _ B])
variable {g g' : SquareMatrix D₀.n K} (h : g ∈ linearCombo D₀.L K)
include h
theorem selectCoordinateBlock {ω} (c : ω ∈ adCentralizer D.L K) : hj3 ι K * ω * t.ex K g = g * (hj3 ι K * ω) := ext_of_mulVec_single fun j => by
  conv_rhs => rw [← one_mulVec (Pi.single j 1), ← t.ex_one]
  rw [← mulVec_mulVec, ex_mulVec_single, ex_mulVec_single, mulVec_sum, mulVec_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := mem_filtration_iff2.1 h _ (killingAdjoint_conj_mem_endo t.ad_intertwine (mul_mem c (ratCastMatrix_mem_adCentralizer (t.o j k))))
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_one] at this ⊢
  rw [this]
theorem ex_mul_embedding_eq : t.ex K g * hqMem3 K ι = hqMem3 K ι * g := t.inj fun ω c => by
  rw [← Matrix.mul_assoc, t.selectCoordinateBlock h c, Matrix.mul_assoc g, mem_filtration_iff2.1 h _ (killingAdjoint_conj_mem_endo t.ad_intertwine c), Matrix.mul_assoc]
theorem ex_mem_centralizer : t.ex K g ∈ linearCombo D.L K := mem_filtration_iff2.2 fun X c' => t.inj fun ω c => by
  rw [← Matrix.mul_assoc, t.selectCoordinateBlock h c, ← Matrix.mul_assoc _ X, Matrix.mul_assoc _ ω, t.selectCoordinateBlock h (mul_mem c c')]
  simp only [Matrix.mul_assoc]
theorem ex_eq_exp_value {A} (a : A ∈ linearCombo D.L K) (e : A * hqMem3 K ι = hqMem3 K ι * g) : t.ex K g = A := t.eq_of_mul_eq (t.ex_mem_centralizer h) a ((t.ex_mul_embedding_eq h).trans e.symm)
theorem ex_mul (h' : g' ∈ linearCombo D₀.L K) : t.ex K (g * g') = t.ex K g * t.ex K g' :=
  t.ex_eq_exp_value (mul_mem h h') (mul_mem (t.ex_mem_centralizer h) (t.ex_mem_centralizer h')) (by
    rw [Matrix.mul_assoc, t.ex_mul_embedding_eq h', ← Matrix.mul_assoc, t.ex_mul_embedding_eq h, Matrix.mul_assoc])
omit h in
theorem ex_ad_eq (x : Vec2 D₀.n K) : t.ex K (ad D₀.L K x) = ad D.L K (hqMem3 K ι *ᵥ x) := t.ex_eq_exp_value (ad_mem_centralizer x) (ad_mem_centralizer _) (t.ad_intertwine.splitting_map K x).symm
theorem ex_preserves_lieHom (a : harm D₀.L g) : harm D.L (t.ex K g) := t.top (V := LinearMap.eqLocus (LinearMap.mulLeft K (t.ex K g) ∘ₗ adLinear D.L K)
  (LinearMap.mulRight K (t.ex K g) ∘ₗ adLinear D.L K ∘ₗ (t.ex K g).mulVecLin)) fun ω w v =>
    show t.ex K g * ad D.L K _ = ad D.L K (t.ex K g *ᵥ _) * t.ex K g by
      have c := ratCastMatrix_mem_adCentralizer (R := K) w
      rw [mulVec_mulVec _ (t.ex K g), mem_filtration_iff2.1 (t.ex_mem_centralizer h) _ c, ← mulVec_mulVec, ad_mulVec_of_mem c, ad_mulVec_of_mem c, ← mul_assoc, mem_filtration_iff2.1 (t.ex_mem_centralizer h) _ c,
        mulVec_mulVec, t.ex_mul_embedding_eq h, ← mulVec_mulVec, mul_assoc, mul_assoc, ← t.ex_ad_eq, ← t.ex_ad_eq, ← t.ex_mul h (ad_mem_centralizer _),
        ← t.ex_mul (ad_mem_centralizer _) h, a]
theorem exp_mul_exp_neg2 (i : g * g' = 1) : t.ex K g * t.ex K g' = 1 := by rw [← t.ex_mul h (inv_mem_centralizer h i), i, ex_one]
omit h
theorem ex_mem_adjoin_ad {a} (m : g ∈ Algebra.adjoin K {ad D₀.L K a}) : t.ex K g ∈ Algebra.adjoin K {ad D.L K (hqMem3 K ι *ᵥ a)} := by
  have l : Algebra.adjoin K {ad D₀.L K a} ≤ linearCombo D₀.L K := Algebra.adjoin_le (Set.singleton_subset_iff.2 (ad_mem_centralizer a))
  induction m using Algebra.adjoin_induction with
  | mem g m => exact Algebra.subset_adjoin (m ▸ t.ex_ad_eq a)
  | algebraMap c => rw [Algebra.algebraMap_eq_smul_one, map_smul, ex_one]; exact Subalgebra.smul_mem _ (one_mem _) c
  | add a b _ _ p q => rw [map_add]; exact add_mem p q
  | mul a b u v p q => rw [t.ex_mul (l u) (l v)]; exact mul_mem p q
theorem ex_integral_automorphism {l : ℕ} [Fact l.Prime] {g : SquareMatrix D₀.n ℚ_[l]} (h : g ∈ linearCombo D₀.L ℚ_[l]) (a : hHeightAux4 D₀.L g) : hHeightAux4 D.L (t.ex _ g) :=
  heightAux_of_inverse (t.ex_preserves_lieHom h a.1.2) (mul_eq_one_comm.1 (t.exp_mul_exp_neg2 h (isAutomorphismMatrix_inv a.1).1)) ((matrix_norm_le_iff one_pos.le).1 ((t.norm_ex_le _).trans
    ((matrix_norm_le_iff one_pos.le).2 a.2.1))) ((matrix_norm_le_iff one_pos.le).1 ((t.norm_ex_le _).trans ((matrix_norm_le_iff one_pos.le).2 a.2.2)))
include t in
theorem lieCenter {ω} (w : ω ∈ W.boundedIntegralGeneratorData D₀) : ∃ ω' ∈ W.boundedIntegralGeneratorData D, ι * ω = ω' * ι := by
  have h : ω ∈ linearCombo D₀.L ℚ := mem_filtration_iff2.2 fun X c => adCentralizer_mul_comm D₀.mem (mem_centralizer_iff3.2 w) c
  refine ⟨t.ex ℚ ω, t.top (V := LinearMap.eqLocus (LinearMap.mulLeft ℚ (t.ex ℚ ω) ∘ₗ adLinear D.L ℚ)
    (LinearMap.mulRight ℚ (t.ex ℚ ω) ∘ₗ adLinear D.L ℚ)) fun X c v => show _ * ad D.L ℚ _ = ad D.L ℚ _ * _ from ?_, (t.ex_mul_embedding_eq h).symm⟩
  rw [ad_mulVec_of_mem (ratCastMatrix_mem_adCentralizer c), ← mul_assoc, mem_filtration_iff2.1 (t.ex_mem_centralizer h) _ (ratCastMatrix_mem_adCentralizer c), mul_assoc, mul_assoc, ← t.ex_ad_eq, ← t.ex_mul h (ad_mem_centralizer _),
    ← t.ex_mul (ad_mem_centralizer _) h, w]
end CentralizerExtensionData
omit [CharZero K]
theorem hom_of_preserves_domain {α α' : SquareMatrix D.n ℚ} (a : harm D.L α) (i : α * α' = 1) {x} (h : x ∈ D.X) (h' : reindexRat α x ∈ D.X) : D.Hom D α :=
  ⟨a, fun y u => (connectedComponentIn_eq h').ge (map_mem_hermitianDomain (α := realMatrix α) (fun _ => (isAut_map_ringHom (Rat.castHom ℝ) a).periodPoints2
    ((ratMatrixToReal_mul α α').symm.trans ((congrArg realMatrix i).trans realMatrix_one))) ((connectedComponentIn_eq h).le u))⟩
end PureShimura2.E7
