/- Reading edition
Develops localization-away subrings, integral closures, congruence-invariant subrings and
chart subrings of a function field, and proves how evaluation values at points behave
under sums, products, inverses and Galois-type actions.
-/

import P.PureShimura.M.ModularFieldChartData
import P.PureShimura.C.CommensuratorCongruenceGaloisLinks

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie
open Matrix MvPolynomial NumberField PureShimura2.normProduct Subring

section
variable {F : Type} [Field F] {S S' : Subring F} {a h : F}
theorem isIntegral_map_of_generators_integral {F' : Type} [CommRing F'] {T : Subring F'} (e : F →+* F') (l : ∀ s ∈ S, IsIntegral T (e s)) (i : IsIntegral S a) :
    IsIntegral T (e a) :=
  isIntegral_trans (A := integralClosure T F') _
    (i.map_of_comp_eq ((e.comp S.subtype).codRestrict (integralClosure T F') fun s => l _ s.2) e rfl)
theorem integers_mem_valuationSubring (m : a ∈ S) : IsIntegral S a := isIntegral_algebraMap (x := (⟨a, m⟩ : S))
theorem isIntegral_mono (l : S ≤ S') (i : IsIntegral S a) : IsIntegral S' a := isIntegral_map_of_generators_integral (.id F) (fun _ m => integers_mem_valuationSubring (l m)) i
def awaySubring (S : Subring F) (h : F) (m : h ∈ S) : Subring F where
  carrier := {a | ∃ n : ℕ, h ^ n * a ∈ S}
  mul_mem' := fun ⟨n, u⟩ ⟨k, w⟩ => ⟨n + k, by convert mul_mem u w using 1; ring⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨n, u⟩ ⟨k, w⟩ => ⟨n + k, by convert add_mem (mul_mem (pow_mem m k) u) (mul_mem (pow_mem m n) w) using 1; ring⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨n, u⟩ => ⟨n, by simpa using u⟩
theorem le_awaySubring (m : h ∈ S) : S ≤ awaySubring S h m := fun a u => ⟨0, by simpa using u⟩
theorem inv_mem_awaySubring (m : h ∈ S) : h⁻¹ ∈ awaySubring S h m := ⟨1, by rcases eq_or_ne h 0 with rfl | n <;> simp [*]⟩
theorem awaySubring_le (m : h ∈ S) (n : h ≠ 0) (l : S ≤ S') (i : h⁻¹ ∈ S') : awaySubring S h m ≤ S' := fun a ⟨k, u⟩ => by
  simpa [n] using mul_mem (pow_mem i k) (l u)
theorem awaySubring_isLocalizationAway (m : h ∈ S) (n : h ≠ 0) (e : S' = awaySubring S h m) (l : S ≤ S') :
    letI := (inclusion l).toAlgebra; IsLocalization.Away (⟨h, m⟩ : S) S' := by
  subst e
  letI := (inclusion l).toAlgebra
  exact IsLocalization.Away.mk _ (.of_mul_eq_one ⟨h⁻¹, inv_mem_awaySubring m⟩ (Subtype.ext (mul_inv_cancel₀ n)))
    (fun ⟨a, k, u⟩ => ⟨k, ⟨_, u⟩, Subtype.ext (mul_comm _ _)⟩) fun a b e => ⟨0, congrArg _ (Subtype.ext (congrArg Subtype.val e :))⟩
theorem awaySubring_inclusion_etale (m : h ∈ S) (n : h ≠ 0) (e : S' = awaySubring S h m) (l : S ≤ S') : (inclusion l).Etale := by
  letI := (inclusion l).toAlgebra
  haveI := awaySubring_isLocalizationAway m n e l
  exact RingHom.etale_algebraMap.2 (.of_isLocalizationAway (⟨h, m⟩ : S))
theorem exists_lift_awaySubring (m : h ∈ S) (n : h ≠ 0) (e : S' = awaySubring S h m) (l : S ≤ S') {R : Type} [CommRing R] (μ : S →+* R) (u : IsUnit (μ ⟨h, m⟩)) :
    ∃ ν : S' →+* R, ν.comp (inclusion l) = μ := by
  letI := (inclusion l).toAlgebra
  haveI := awaySubring_isLocalizationAway m n e l
  exact ⟨_, IsLocalization.Away.lift_comp _ u⟩
theorem exists_pow_mul_isIntegral_of_away (m : h ∈ S) (i : IsIntegral (awaySubring S h m) a) : ∃ n : ℕ, IsIntegral S (h ^ n * a) := by
  rcases eq_or_ne h 0 with rfl | n
  · exact ⟨1, by simpa using isIntegral_zero⟩
  letI := (inclusion (le_awaySubring m)).toAlgebra
  haveI := awaySubring_isLocalizationAway m n rfl (le_awaySubring m)
  haveI : IsScalarTower S (awaySubring S h m) F := .of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨_, k, rfl⟩, u⟩ := i.exists_multiple_integral_of_isLocalization (Submonoid.powers (⟨h, m⟩ : S)) a
  exact ⟨k, u⟩
theorem ringHom_ext_sup {R : Type} [CommRing R] {μ ν : ↥(S ⊔ S') →+* R} (e : μ.comp (inclusion le_sup_left) = ν.comp (inclusion le_sup_left))
    (e' : μ.comp (inclusion le_sup_right) = ν.comp (inclusion le_sup_right)) : μ = ν := RingHom.ext fun ⟨a, m⟩ => by
  have : S ⊔ S' ≤ (μ.eqLocus ν).map (S ⊔ S').subtype := sup_le (fun b u => ⟨_, RingHom.congr_fun e ⟨b, u⟩, rfl⟩)
    fun b u => ⟨_, RingHom.congr_fun e' ⟨b, u⟩, rfl⟩
  obtain ⟨b, u, rfl⟩ := this m
  exact u
theorem ringHom_ext_of_closure {R : Type} [CommRing R] {s : Set F} (e : S = closure s) {μ ν : S →+* R} (u : ∀ a : S, a.1 ∈ s → μ a = ν a) : μ = ν :=
  RingHom.ext fun ⟨a, m⟩ => by
    subst e
    obtain ⟨b, u, rfl⟩ := (closure_le (t := (μ.eqLocus ν).map (closure s).subtype)).2 (fun b k => ⟨⟨b, subset_closure k⟩, u _ k, rfl⟩) m
    exact u
variable [Algebra AlgNumbers F] {O O' : Subring ℂ}
theorem mem_constantLift_iff : a ∈ constantLift F O ↔ ∃ c : AlgNumbers, c.1 ∈ O ∧ algebraMap AlgNumbers F c = a := Iff.rfl
theorem algebraMap_mem5 {c : AlgNumbers} (m : c.1 ∈ O) : algebraMap AlgNumbers F c ∈ constantLift F O := ⟨c, m, rfl⟩
theorem constantLift_mono (l : O ≤ O') : constantLift F O ≤ constantLift F O' := fun _ ⟨c, m, e⟩ => ⟨c, l m, e⟩
theorem lift_le2 (l : ∀ c : AlgNumbers, c.1 ∈ O → algebraMap AlgNumbers F c ∈ S) : constantLift F O ≤ S := fun _ ⟨c, m, e⟩ => e ▸ l c m
end
def mapAlgebraic (σ : ℂ ≃+* ℂ) (c : AlgNumbers) : AlgNumbers := ⟨σ c, mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 c.2).algHom σ.toRingHom.toRatAlgHom)⟩
theorem exists_denom : IsPositiveMultipleOfThree 3 := ⟨three_pos, dvd_rfl⟩

namespace CompatibleTransport
variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {W : CompatibleTransport D C s K} {y y' : Vec2 D.n ℝ} {a b : W.F} {z z' : ℂ} {S S' : Subring W.F}
  {O : Subring ℂ} {M M' d d' : ℕ} {α β : SquareMatrix D.n ℚ} {i i' : Fin (C.r 3)} {j j' : Fin W.n} {γ : IntGL D.n}
instance : CharZero W.F := (algebraMap AlgNumbers W.F).charZero_iff (algebraMap AlgNumbers W.F).injective |>.1 inferInstance
theorem consistentBlockSum.mem_hom_iff_intertwines (h : W.consistentBlockSum y a z) : a ∈ W.L y := h.2.1
theorem consistentBlockSum_ev (m : y ∈ D.X) (a : W.L y) : W.consistentBlockSum y a (W.ev y a) := ⟨m, a.2, rfl⟩
theorem consistentBlockSum.model_hom_ext_of_projection (h : W.consistentBlockSum y a z) (h' : W.consistentBlockSum y a z') : z = z' := h.2.2.symm.trans h'.2.2
theorem consistentBlockSum.add (h : W.consistentBlockSum y a z) (h' : W.consistentBlockSum y b z') : W.consistentBlockSum y (a + b) (z + z') :=
  ⟨h.1, add_mem h.mem_hom_iff_intertwines h'.mem_hom_iff_intertwines, (map_add _ (⟨a, h.mem_hom_iff_intertwines⟩ : W.L y) ⟨b, h'.mem_hom_iff_intertwines⟩).trans (by rw [h.2.2, h'.2.2])⟩
theorem consistentBlockSum.mul (h : W.consistentBlockSum y a z) (h' : W.consistentBlockSum y b z') : W.consistentBlockSum y (a * b) (z * z') :=
  ⟨h.1, mul_mem h.mem_hom_iff_intertwines h'.mem_hom_iff_intertwines, (map_mul _ (⟨a, h.mem_hom_iff_intertwines⟩ : W.L y) ⟨b, h'.mem_hom_iff_intertwines⟩).trans (by rw [h.2.2, h'.2.2])⟩
theorem consistentBlockSum.consistentBlockSum_neg (h : W.consistentBlockSum y a z) : W.consistentBlockSum y (-a) (-z) := ⟨h.1, neg_mem h.mem_hom_iff_intertwines, (map_neg _ (⟨a, h.mem_hom_iff_intertwines⟩ : W.L y)).trans (by rw [h.2.2])⟩
theorem consistentBlockSum.sub2 (h : W.consistentBlockSum y a z) (h' : W.consistentBlockSum y b z') : W.consistentBlockSum y (a - b) (z - z') := by simpa only [sub_eq_add_neg] using h.add h'.consistentBlockSum_neg
theorem consistentBlockSum_one (m : y ∈ D.X) : W.consistentBlockSum y 1 1 := ⟨m, one_mem _, map_one _⟩
theorem consistentBlockSum_zero (m : y ∈ D.X) : W.consistentBlockSum y 0 0 := ⟨m, zero_mem _, map_zero _⟩
theorem hasValue_natCast (m : y ∈ D.X) (n : ℕ) : W.consistentBlockSum y n n := ⟨m, natCast_mem _ n, map_natCast (W.ev y) n⟩
theorem consistentBlockSum.pow (h : W.consistentBlockSum y a z) (n : ℕ) : W.consistentBlockSum y (a ^ n) (z ^ n) := by
  induction n with
  | zero => simpa using consistentBlockSum_one h.1
  | succ n u => simpa only [pow_succ] using u.mul h
theorem consistentBlockSum_sum {ι : Type} (m : y ∈ D.X) (t : Finset ι) {a : ι → W.F} {z : ι → ℂ} (h : ∀ i ∈ t, W.consistentBlockSum y (a i) (z i)) :
    W.consistentBlockSum y (∑ i ∈ t, a i) (∑ i ∈ t, z i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using consistentBlockSum_zero m
  | insert a t n u => simpa only [Finset.sum_insert n] using (h a (by simp)).add (u fun i k => h i (by simp [k]))
theorem consistentBlockSum.discriminant_ne_zero_of_adjoint (h : W.consistentBlockSum y a z) (n : a ≠ 0) (i : a⁻¹ ∈ W.L y) : z ≠ 0 := fun e => by
  have := (h.mul (consistentBlockSum_ev h.1 ⟨_, i⟩)).model_hom_ext_of_projection (mul_inv_cancel₀ n ▸ consistentBlockSum_one h.1)
  simp [e] at this
theorem consistentBlockSum.int (h : W.consistentBlockSum y a z) {V : ValuationSubring ℂ} (l : ∀ s ∈ S, ∃ z ∈ V, W.consistentBlockSum y s z) (i : a ∈ W.normalization4 S) : z ∈ V := by
  have le : S ≤ W.L y := fun s m => let ⟨_, _, u⟩ := l s m; u.mem_hom_iff_intertwines
  letI := (inclusion le).toAlgebra
  haveI : IsScalarTower S (W.L y) W.F := .of_algebraMap_eq fun _ => rfl
  have k : IsIntegral S (⟨a, h.mem_hom_iff_intertwines⟩ : W.L y) := (isIntegral_algebraMap_iff (A := W.L y) (B := W.F)).1 i
  have k := k.map_of_comp_eq (((W.ev y).comp (inclusion le)).codRestrict V fun s => let ⟨_, m, u⟩ := l _ s.2; u.2.2 ▸ m) (W.ev y) rfl
  obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 k
  exact h.2.2 ▸ e ▸ w.2
section
variable {ε ε' : S →+* ℂ}
theorem CoordinateFamily.mem_hom_iff_intertwines (h : W.CoordinateFamily y ε) : y ∈ D.X := (h 1).1
theorem CoordinateFamily.le (h : W.CoordinateFamily y ε) : S ≤ W.L y := fun a m => (h ⟨a, m⟩).mem_hom_iff_intertwines
theorem exists_point4 (m : y ∈ D.X) (l : S ≤ W.L y) : W.CoordinateFamily y ((W.ev y).comp (inclusion l)) := fun a => ⟨m, l a.2, rfl⟩
theorem CoordinateFamily.model_hom_ext_of_projection (h : W.CoordinateFamily y ε) (h' : W.CoordinateFamily y ε') : ε = ε' := RingHom.ext fun a => (h a).model_hom_ext_of_projection (h' a)
theorem CoordinateFamily.upper_companion (h : W.CoordinateFamily y ε) (l : S' ≤ S) : W.CoordinateFamily y (ε.comp (inclusion l)) := fun a => h ⟨a, l a.2⟩
theorem CoordinateFamily.wittFamily_sup {ε : ↥(S ⊔ S') →+* ℂ} (h : W.CoordinateFamily y (ε.comp (inclusion le_sup_left))) (h' : W.CoordinateFamily y (ε.comp (inclusion le_sup_right))) :
    W.CoordinateFamily y ε := by
  have k := exists_point4 h.mem_hom_iff_intertwines (sup_le h.le h'.le)
  rwa [ringHom_ext_sup ((k.upper_companion _).model_hom_ext_of_projection h) ((k.upper_companion _).model_hom_ext_of_projection h')] at k
theorem isEvalHom_of_closure {t : Set W.F} (e : S = closure t) (m : y ∈ D.X) (h : ∀ a : S, a.1 ∈ t → W.consistentBlockSum y a (ε a)) : W.CoordinateFamily y ε := by
  have k := exists_point4 m (e.le.trans (closure_le.2 fun a u => (h ⟨a, e.ge (subset_closure u)⟩ u).mem_hom_iff_intertwines))
  rwa [ringHom_ext_of_closure e fun a u => (k a).model_hom_ext_of_projection (h a u)] at k
theorem exists_evalHom_to_valuation {p : ℕ} (v : Place2 p) (l : ∀ s ∈ S, ∃ z ∈ v.V, W.consistentBlockSum y s z) : ∃ ε : S →+* v.V, W.CoordinateFamily y (flattenMatrix v ε) := by
  have le : S ≤ W.L y := fun s m => let ⟨_, _, u⟩ := l s m; u.mem_hom_iff_intertwines
  obtain ⟨_, _, u⟩ := l 1 (one_mem _)
  exact ⟨((W.ev y).comp (inclusion le)).codRestrict v.V fun s => let ⟨_, m, u⟩ := l _ s.2; u.2.2 ▸ m, exists_point4 u.1 le⟩
def pullbackSubring2 (W : CompatibleTransport D C s K) (y : Vec2 D.n ℝ) (O : Subring ℂ) : Subring W.F := (O.comap (W.ev y)).map (W.L y).subtype
theorem mem_preimageSubring_iff (m : y ∈ D.X) : a ∈ W.pullbackSubring2 y O ↔ ∃ z ∈ O, W.consistentBlockSum y a z :=
  ⟨fun ⟨b, u, e⟩ => ⟨_, u, e ▸ consistentBlockSum_ev m b⟩, fun ⟨_, u, h⟩ => ⟨⟨a, h.mem_hom_iff_intertwines⟩, (congrArg (· ∈ O) h.2.2).mpr u, rfl⟩⟩
end
theorem mem_intClosure_iff : a ∈ W.normalization4 S ↔ IsIntegral S a := Iff.rfl
theorem le_intClosure : S ≤ W.normalization4 S := fun _ => integers_mem_valuationSubring
theorem intClosure_le_of_le_intClosure (l : S ≤ W.normalization4 S') : W.normalization4 S ≤ W.normalization4 S' := fun _ => isIntegral_map_of_generators_integral (.id _) l
theorem intClosure_mono (l : S ≤ S') : W.normalization4 S ≤ W.normalization4 S' := intClosure_le_of_le_intClosure (l.trans le_intClosure)
theorem map_mem_intClosure (e : W.F →+* W.F) (l : ∀ s ∈ S, e s ∈ W.normalization4 S') (i : a ∈ W.normalization4 S) : e a ∈ W.normalization4 S' := isIntegral_map_of_generators_integral e l i
theorem intClosure_le_awaySubring (m : b ∈ W.normalization4 S') (l : S ≤ awaySubring _ b m) : W.normalization4 S ≤ awaySubring _ b m := fun _ i =>
  let ⟨n, u⟩ := exists_pow_mul_isIntegral_of_away m (isIntegral_mono l i); ⟨n, intClosure_le_of_le_intClosure le_rfl u⟩
theorem mem_invariantSubring_iff : a ∈ W.logT M ↔ ∀ γ ∈ D.level2 M, W.π (queryKey γ.1) a = a := by simp [logT, mem_iInf]
theorem invariantSubring_mono_of_dvd (l : M ∣ M') : W.logT M ≤ W.logT M' := fun _ u => mem_invariantSubring_iff.2 fun γ m => mem_invariantSubring_iff.1 u γ (roundedWeight_le_scaled l m)
theorem inv_mem_invariantSubring (h : a ∈ W.logT M) : a⁻¹ ∈ W.logT M := mem_invariantSubring_iff.2 fun γ m => by rw [map_inv₀, mem_invariantSubring_iff.1 h γ m]
theorem constantLift_le_invariantSubring : constantLift W.F O ≤ W.logT M := lift_le2 fun c _ => mem_invariantSubring_iff.2 fun _ _ => AlgEquiv.commutes _ c
theorem ratio_mem_chartSubring (l : Fin (C.r 3)) : W.f i l ∈ W.Z O i := le_sup_right (a := constantLift W.F O) (subset_closure ⟨l, rfl⟩)
theorem chartSubring_le (h : constantLift W.F O ≤ S) (h' : ∀ l, W.f i l ∈ S) : W.Z O i ≤ S := sup_le h (closure_le.2 (Set.range_subset_iff.2 h'))
theorem chartSubring_mono {O' : Subring ℂ} (l : O ≤ O') : W.Z O i ≤ W.Z O' i := sup_le_sup_right (constantLift_mono l) _
theorem f_mul_div_zeta (n : W.ζ 1 i' ≠ 0) (a : W.F) : W.f i i' * (a / W.ζ 1 i') = a / W.ζ 1 i := by unfold f; field_simp
theorem exists_pow_mul_mem3 (h : a ∈ W.normalization4 (W.Z O i)) (i' : Fin (C.r 3)) : ∃ n : ℕ, W.f i' i ^ n * a ∈ W.normalization4 (W.Z O i') := by
  refine intClosure_le_awaySubring (le_intClosure (ratio_mem_chartSubring i)) (chartSubring_le ((le_sup_left.trans le_intClosure).trans (le_awaySubring _)) fun l => ⟨1, le_intClosure ?_⟩) h
  rcases eq_or_ne (W.ζ 1 i) 0 with e | n
  · simp [f, e]
  · exact (pow_one (W.f i' i)).symm ▸ (f_mul_div_zeta n _).symm ▸ ratio_mem_chartSubring l
theorem mem_pullSubring_iff : a ∈ W.pS α S ↔ ∃ b ∈ S, W.π α b = a := Iff.rfl
theorem eval_mem_of_coeffs_mem {x : Fin (C.r 3) → W.F} (h : ∀ a, W.κ a ∈ S) (h' : ∀ l, x l ∈ S) (P : MvPolynomial _ (𝓞 K)) : eval₂ W.κ x P ∈ S :=
  eval₂_mem (fun _ _ => h _) h'

variable {l N : ℕ} {H : Transfer4.WeightedLieData s.N l} (A : W.FieldOfDefinition H N)
include A
namespace FieldOfDefinition
theorem eval_apply2 (m : y ∈ D.X) (c : AlgNumbers) : W.consistentBlockSum y (algebraMap _ _ c) c := (A.loc y m).1 c
theorem inv2 (h : W.consistentBlockSum y a z) (n : z ≠ 0) : W.consistentBlockSum y a⁻¹ z⁻¹ := by
  have k := consistentBlockSum_ev h.1 ⟨_, (A.loc y h.1).2 ⟨a, h.mem_hom_iff_intertwines⟩ (h.2.2.trans_ne n)⟩
  have a0 : a ≠ 0 := fun e => n (h.model_hom_ext_of_projection (e ▸ consistentBlockSum_zero h.1))
  have e := h.mul k
  rw [mul_inv_cancel₀ a0] at e
  exact eq_inv_of_mul_eq_one_right (e.model_hom_ext_of_projection (consistentBlockSum_one h.1)) ▸ k
theorem isBetweenAt_of_affine (h : W.consistentBlockSum y a z) (h' : W.consistentBlockSum y b z') (n : z' ≠ 0) : W.consistentBlockSum y (a / b) (z / z') := by
  simpa only [div_eq_mul_inv] using h.mul (A.inv2 h' n)
theorem ext' (E : Finset W.F) (h : ∀ y z z', (∀ e ∈ E, ∃ w, W.consistentBlockSum y e w ∧ (w = 0 → e = 0)) → W.consistentBlockSum y a z → W.consistentBlockSum y b z' → z = z') :
    a = b := by
  classical
  obtain ⟨y, -, k⟩ := A.den (E ∪ {a, b, a - b})
  obtain ⟨z, u, -⟩ := k a (by simp)
  obtain ⟨z', u', -⟩ := k b (by simp)
  obtain ⟨w, e, e'⟩ := k (a - b) (by simp)
  exact sub_eq_zero.1 (e' ((e.model_hom_ext_of_projection (u.sub2 u')).trans (sub_eq_zero.2 (h y z z' (fun e m => k e (by simp [m])) u u'))))
theorem ext (h : ∀ y z, W.consistentBlockSum y a z → W.consistentBlockSum y b z) : a = b := A.ext' ∅ fun y z _ _ u u' => (h y z u).model_hom_ext_of_projection u'
theorem action_one_apply2 (a : W.F) : W.π 1 a = a := A.ext fun y z u => by simpa only [translate_one] using (A.pull 1 1 absoluteHeight_self y u.1 a z).1 u
theorem action_comp_apply (h : IsBoundedIsogeny D D d α) (h' : IsBoundedIsogeny D D d' β) (a : W.F) : W.π α (W.π β a) = W.π (β * α) a := A.ext fun y z u =>
  (A.pull _ _ (rationalAut_mul h' h) y u.1 a z).2 (translate_mul β α y ▸ (A.pull _ _ h' _ (translate_mem_domain h u.1) a z).1 ((A.pull _ _ h y u.1 _ z).1 u))
theorem action_inv_right2 (h : IsBoundedIsogeny D D d α) (a : W.F) : W.π α (W.π α⁻¹ a) = a := by rw [A.action_comp_apply h (rationalAut_inv h), rationalAut_inv_mul h, A.action_one_apply2]
theorem action_inv_left2 (h : IsBoundedIsogeny D D d α) (a : W.F) : W.π α⁻¹ (W.π α a) = a := by rw [A.action_comp_apply (rationalAut_inv h) h, rationalAut_mul_inv h, A.action_one_apply2]
theorem hasValue_action_iff (m : γ ∈ D.level2 M) (k : y ∈ D.X) : W.consistentBlockSum y (W.π (queryKey γ.1) a) z ↔ W.consistentBlockSum (PureShimura2.act2 γ y) a z :=
  mulVec_castInt_eq γ y ▸ A.pull 1 _ (rationalAut_of_mem_congruenceSubgroup m) y k a z
theorem hasValue_translate_of_invariant (m : γ ∈ D.level2 M) (u : a ∈ W.logT M) (h : W.consistentBlockSum y a z) : W.consistentBlockSum (PureShimura2.act2 γ y) a z :=
  (A.hasValue_action_iff m h.1).1 ((mem_invariantSubring_iff.1 u γ m).symm ▸ h)
theorem action_mem_invariantSubring (h : IsBoundedIsogeny D D d α) (u : a ∈ W.logT M) : W.π α a ∈ W.logT (M * d ^ 2) := mem_invariantSubring_iff.2 fun γ m => by
  obtain ⟨δ, k, e⟩ := exists_congruence_conj_mul h m
  rw [A.action_comp_apply (rationalAut_of_mem_congruenceSubgroup m) h, e, ← A.action_comp_apply h (rationalAut_of_mem_congruenceSubgroup k), mem_invariantSubring_iff.1 u δ k]
theorem zeta_congruence_eq (m : γ ∈ D.level2 3) : W.ζ (queryKey γ.1) = W.ζ 1 := by simpa using (A.spliceComm 1 1 1 1 absoluteHeight_self absoluteHeight_self).2 γ m
theorem action_ratio_eq (h : IsBoundedIsogeny D D d α) (i l : Fin (C.r 3)) : W.π α (W.f i l) = W.ζ α l / W.ζ α i := by
  simpa only [one_mul, f] using (A.spliceComm d α 1 1 h absoluteHeight_self).1 i l
theorem zeta_ratio_mem_invariant (h : IsBoundedIsogeny D D d α) (i l : Fin (C.r 3)) : W.ζ α l / W.ζ 1 i ∈ W.logT (3 * d ^ 2) := mem_invariantSubring_iff.2 fun γ m => by
  obtain ⟨δ, k, e⟩ := exists_congruence_conj_mul h m
  rw [(A.spliceComm _ _ _ _ (rationalAut_of_mem_congruenceSubgroup m) h).1, e, (A.spliceComm _ _ _ _ h h).2 δ k, A.zeta_congruence_eq (roundedWeight_le_scaled (dvd_mul_right _ _) m)]
theorem ratio_mem_invariantSubring (h : 3 ∣ M) (i l : Fin (C.r 3)) : W.f i l ∈ W.logT M := invariantSubring_mono_of_dvd h (A.zeta_ratio_mem_invariant absoluteHeight_self i l)
theorem chartSubring_le_boundedSubring (h : 3 ∣ M) : W.Z O i ≤ W.B O M i := le_inf (chartSubring_le constantLift_le_invariantSubring (A.ratio_mem_invariantSubring h i)) le_intClosure
theorem ackermannBound2 (a : 𝓞 K) : ∃ c : AlgNumbers, c.1 = (a : K) ∧ IsIntegral ℤ c.1 ∧ W.κ a = algebraMap _ _ c := by
  have i : IsIntegral ℤ ((a : K) : ℂ) := a.isIntegral_coe.map K.val.toRingHom.toIntAlgHom
  exact ⟨⟨_, mem_algebraicClosure_iff'.2 i.tower_top⟩, rfl, i, A.fin.2.2.2 a _ rfl⟩
theorem consistentBlockSum_kappa (m : y ∈ D.X) (a : 𝓞 K) : W.consistentBlockSum y (W.κ a) (a : K) := let ⟨c, e, _, u⟩ := A.ackermannBound2 a; e ▸ u ▸ A.eval_apply2 m c
theorem integer_mem_constantLift (V : ValuationSubring ℂ) (a : 𝓞 K) : W.κ a ∈ constantLift W.F V.toSubring := by
  obtain ⟨c, -, i, u⟩ := A.ackermannBound2 a
  obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.tower_top (A := V))
  exact ⟨c, (congrArg (· ∈ V) e).mp w.2, u.symm⟩
theorem action_integer_fixed (a : 𝓞 K) : W.π α (W.κ a) = W.κ a := let ⟨c, _, _, u⟩ := A.ackermannBound2 a; u ▸ AlgEquiv.commutes _ c
theorem S_le_iff : W.S j ≤ S ↔ ((∀ a, W.κ a ∈ S) ∧ ∀ l, W.f (W.i j) l ∈ S) ∧ (N : W.F)⁻¹ ∈ S ∧ (W.h (W.i j) j 1)⁻¹ ∈ S := by
  rw [(A.gen j).1, closure_le]
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
theorem integer_mem_baseChart (a : 𝓞 K) : W.κ a ∈ W.S j := (A.S_le_iff.1 le_rfl).1.1 a
theorem ratio_mem_baseChart (l : Fin (C.r 3)) : W.f (W.i j) l ∈ W.S j := (A.S_le_iff.1 le_rfl).1.2 l
theorem generator_mem_baseChart (j' : Fin W.n) : W.h (W.i j) j' 1 ∈ W.S j := eval_mem_of_coeffs_mem A.integer_mem_baseChart A.ratio_mem_baseChart _
theorem generator_mem_chartSubring (V : ValuationSubring ℂ) : W.h i j 1 ∈ W.Z V.toSubring i := eval_mem_of_coeffs_mem (fun a => le_sup_left (a := constantLift _ _) (A.integer_mem_constantLift V a)) ratio_mem_chartSubring _
theorem chartSubring_le_sup : W.Z O (W.i j) ≤ W.S j ⊔ constantLift W.F O := chartSubring_le le_sup_right fun l => le_sup_left (a := W.S j) (A.ratio_mem_baseChart l)
theorem generator_action_mem_invariant (h : IsBoundedIsogeny D D d α) : W.h i j α ∈ W.logT (3 * d ^ 2) := eval_mem_of_coeffs_mem (fun a => constantLift_le_invariantSubring (A.integer_mem_constantLift ⊤ a)) (A.zeta_ratio_mem_invariant h i) _
theorem baseChart_le_invariantSubring (h : 3 ∣ M) : W.S j ≤ W.logT M := A.S_le_iff.2 ⟨⟨fun a => constantLift_le_invariantSubring (A.integer_mem_constantLift ⊤ a), A.ratio_mem_invariantSubring h _⟩, inv_mem_invariantSubring (natCast_mem (W.logT M) N),
  inv_mem_invariantSubring (invariantSubring_mono_of_dvd (M := 3 * 1 ^ 2) h (A.generator_action_mem_invariant absoluteHeight_self))⟩
theorem congruence_fixes_baseChart (m : γ ∈ D.level2 3) (u : a ∈ W.S j) : W.π (queryKey γ.1) a = a := mem_invariantSubring_iff.1 (A.baseChart_le_invariantSubring dvd_rfl u) γ m
theorem exists_monomial_divisor (j : Fin W.n) : ∃ T ∈ C.𝒯 3, ∀ l, l = W.i j ∨ l ∈ T → ∃ P, W.U j = X l * P := by
  obtain ⟨T, m, u⟩ := (A.gen j).2.2.2
  exact ⟨T, m, fun l h => h.elim (fun e => e ▸ (dvd_mul_right _ _).trans u) fun k =>
    ((Finset.dvd_prod_of_mem _ k).mul_left _).trans u⟩
theorem exists_ev_ne_zero (j : Fin W.n) : W.ζ 1 (W.i j) ≠ 0 := fun e => by
  obtain ⟨_, -, u⟩ := A.exists_monomial_divisor j
  obtain ⟨P, u⟩ := u _ (.inl rfl)
  exact (A.gen j).2.1 (by simp [h, u, e])
theorem eval_smul_homogeneous6 (j : Fin W.n) : ∃ e : ℕ, ∀ (R : Type) [CommRing R] (κ : 𝓞 K →+* R) (c : R) x,
    eval₂ κ (fun l => c * x l) (W.U j) = c ^ e * eval₂ κ x (W.U j) := by
  obtain ⟨e, u⟩ := (A.gen j).2.2.1
  refine ⟨e, fun R _ κ c x => ?_⟩
  simp only [eval₂_eq', Finset.mul_sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun m k => ?_
  rw [show ∑ i, m i = e by simp [← u (mem_support_iff.1 k), Finsupp.weight_apply, Finsupp.sum_fintype]]
  ring
theorem zeta_action_ne_zero (h : IsBoundedIsogeny D D d α) (n : W.ζ 1 i ≠ 0) : W.ζ α i ≠ 0 := fun e => by
  have := A.action_ratio_eq h i i
  simp [f, e, n] at this
theorem generator_action_eq (h : IsBoundedIsogeny D D d α) (i : Fin (C.r 3)) (j' : Fin W.n) :
    ∃ e : ℕ, W.h i j' α = (W.ζ α (W.i j') / W.ζ 1 i) ^ e * W.π α (W.h (W.i j') j' 1) := by
  obtain ⟨e, u⟩ := A.eval_smul_homogeneous6 j'
  have n := A.zeta_action_ne_zero h (A.exists_ev_ne_zero j')
  refine ⟨e, Eq.trans ?_ (congrArg _ (eval₂_comp_left (W.π α : W.F →+* W.F) _ _ _).symm)⟩
  rw [← u, show (W.π α : W.F →+* W.F).comp W.κ = W.κ from RingHom.ext A.action_integer_fixed]
  exact congrArg (eval₂ _ · _) (funext fun l => ((congrArg _ (A.action_ratio_eq h _ l)).trans (by field_simp)).symm)
theorem generator_action_ne_zero (h : IsBoundedIsogeny D D d α) (n : W.ζ 1 i ≠ 0) : W.h i j' α ≠ 0 := by
  obtain ⟨e, u⟩ := A.generator_action_eq h i j'
  exact u ▸ mul_ne_zero (pow_ne_zero _ (div_ne_zero (A.zeta_action_ne_zero h (A.exists_ev_ne_zero j')) n)) ((map_ne_zero _).2 (A.gen j').2.1)
theorem pullSubring_le_of_inverses (h : IsBoundedIsogeny D D d α) (n : W.ζ 1 i ≠ 0) (k : ∀ a, W.κ a ∈ S) (k' : (N : W.F)⁻¹ ∈ S) (w : ∀ l, W.ζ α l / W.ζ 1 i ∈ S)
    (u : (W.h i j' α)⁻¹ ∈ S) : W.pS α (W.S j') ≤ S := by
  obtain ⟨e, he⟩ := A.generator_action_eq h i j'
  obtain ⟨_, -, q⟩ := A.exists_monomial_divisor j'
  obtain ⟨P, q⟩ := q _ (.inl rfl)
  have n1 := A.zeta_action_ne_zero h (A.exists_ev_ne_zero j')
  have hGenSpec := A.generator_action_ne_zero (j' := j') h n
  have hProjectedGenNeZero : W.π α (W.h (W.i j') j' 1) ≠ 0 := (map_ne_zero _).2 (A.gen j').2.1
  have q' : W.h i j' α = W.ζ α (W.i j') / W.ζ 1 i * eval₂ W.κ (fun l => W.ζ α l / W.ζ 1 i) P := by simp [CompatibleTransport.h, q]
  refine map_le_iff_le_comap.2 (A.S_le_iff.2 ⟨⟨fun a => (congrArg (· ∈ S) (A.action_integer_fixed a)).mpr (k a), fun l => ?_⟩, by simpa using k', ?_⟩)
  · refine (congrArg (· ∈ S) ((A.action_ratio_eq h _ l).trans ?_)).mpr (mul_mem (mul_mem (w l) (eval_mem_of_coeffs_mem k w P)) u)
    have hRightNeZero := right_ne_zero_of_mul (q' ▸ hGenSpec)
    rw [q']; field_simp
  · refine (congrArg (· ∈ S) ((map_inv₀ (W.π α) _).trans ?_)).mpr (mul_mem (pow_mem (w (W.i j')) e) u)
    rw [he]; field_simp
theorem pullSubring_one : W.pS 1 S = S := Subring.ext fun _ => ⟨fun ⟨b, u, e⟩ => e ▸ (A.action_one_apply2 b).symm ▸ u, fun u => ⟨_, u, A.action_one_apply2 _⟩⟩
theorem sup_baseChart_eq_away (l : W.S j ≤ S) (j' : Fin W.n) : S ⊔ W.S j' = awaySubring S _ (l (A.generator_mem_baseChart j')) := by
  refine le_antisymm (sup_le (le_awaySubring _) (A.pullSubring_one.ge.trans (A.pullSubring_le_of_inverses absoluteHeight_self (A.exists_ev_ne_zero j) (fun a => le_awaySubring _ (l (A.integer_mem_baseChart a)))
    (le_awaySubring _ (l (A.S_le_iff.1 le_rfl).2.1)) (fun a => le_awaySubring _ (l (A.ratio_mem_baseChart a))) (inv_mem_awaySubring _)))) (awaySubring_le _ (A.generator_action_ne_zero absoluteHeight_self (A.exists_ev_ne_zero j)) le_sup_left ?_)
  obtain ⟨e, he⟩ := A.generator_action_eq absoluteHeight_self (W.i j) j'
  rw [he, A.action_one_apply2, mul_inv, ← inv_pow, inv_div]
  exact le_sup_right (a := S) (mul_mem (pow_mem (A.ratio_mem_baseChart _) _) (A.S_le_iff.1 le_rfl).2.2)
theorem baseChart_sup_eq_away (V : ValuationSubring ℂ) (n : V.valuation N = 1) : W.S j ⊔ constantLift W.F V.toSubring = awaySubring _ _ (A.generator_mem_chartSubring (i := W.i j) (j := j) V) := by
  refine le_antisymm (sup_le (A.S_le_iff.2 ⟨⟨fun a => le_awaySubring _ (le_sup_left (a := constantLift _ _) (A.integer_mem_constantLift V a)), fun l => le_awaySubring _ (ratio_mem_chartSubring l)⟩,
    le_awaySubring _ (le_sup_left (a := constantLift _ _) ⟨(N : AlgNumbers)⁻¹, ?_, by simp⟩), inv_mem_awaySubring _⟩) (le_sup_left.trans (le_awaySubring _)))
    (awaySubring_le _ (A.gen j).2.1 A.chartSubring_le_sup (le_sup_left (a := W.S j) (A.S_le_iff.1 le_rfl).2.2))
  exact (V.valuation_le_one_iff _).1 (by simp [n])
theorem theta_zero_ne_zero (m : y ∈ D.X) (l : W.S j ≤ W.L y) : C.θ 3 y (W.i j) ≠ 0 := fun e => by
  obtain ⟨i, n⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y m)
  refine (((A.val 1 1 absoluteHeight_self i (W.i j)).2 y m).2 n).2.discriminant_ne_zero_of_adjoint (div_ne_zero (A.exists_ev_ne_zero j) ((A.reg y m i).1 n).1) ?_ (by simp [e])
  rw [f, inv_div]
  exact l (A.ratio_mem_baseChart i)
theorem hasValue_ratio_theta (m : y ∈ D.X) (n : C.θ 3 y i ≠ 0) (l : Fin (C.r 3)) : W.consistentBlockSum y (W.f i l) (C.θ 3 y l / C.θ 3 y i) :=
  (((A.val 1 1 absoluteHeight_self i l).2 y m).2 n).2
theorem intClosure_le_domain_of_baseChart (m : y ∈ D.X) (l : W.S j ≤ W.L y) : W.normalization4 (W.S j ⊔ constantLift W.F ⊤) ≤ W.L y :=
  (intClosure_le_awaySubring (le_intClosure (A.generator_mem_chartSubring ⊤)) ((A.baseChart_sup_eq_away ⊤ (by
    simpa using ((⊤ : ValuationSubring ℂ).valuation_eq_one_iff ⟨N, trivial⟩).1 (.of_mul_eq_one ⟨(N : ℂ)⁻¹, trivial⟩
      (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')))))).le.trans fun _ ⟨n, u⟩ => ⟨n, le_intClosure u⟩)).trans
    (awaySubring_le _ (A.gen j).2.1 ((A.reg y m _).1 (A.theta_zero_ne_zero m l)).2 (l (A.S_le_iff.1 le_rfl).2.2))
theorem selectCoordinateBlock {p : ℕ} {v : Place2 p} {ε : W.S j →+* v.V} (h : W.CoordinateFamily y (flattenMatrix v ε)) : LocalAlgebraicChart v C (W.i j) y := by
  have n := A.theta_zero_ne_zero h.mem_hom_iff_intertwines h.le
  have e : ∀ l, C.θ 3 y l / C.θ 3 y (W.i j) = ε ⟨_, A.ratio_mem_baseChart l⟩ := fun l => (A.hasValue_ratio_theta h.mem_hom_iff_intertwines n l).model_hom_ext_of_projection (h ⟨_, A.ratio_mem_baseChart l⟩)
  obtain ⟨T, m, q⟩ := A.exists_monomial_divisor j
  refine ⟨h.mem_hom_iff_intertwines, n, fun l => e l ▸ (ε _).2, T, m, fun l k => ?_⟩
  obtain ⟨P, q⟩ := q l (.inr k)
  rw [e, ← v.V.valuation_eq_one_iff]
  refine (IsUnit.of_mul_eq_one (⟨_, eval_mem_of_coeffs_mem A.integer_mem_baseChart A.ratio_mem_baseChart P⟩ * ⟨_, (A.S_le_iff.1 le_rfl).2.2⟩) (Subtype.ext ?_)).map ε
  exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (by simp [CompatibleTransport.h, q, f]; exact .inl rfl)).trans (mul_inv_cancel₀ (A.gen j).2.1))
end FieldOfDefinition
end CompatibleTransport

end PureShimura2.extendLie
