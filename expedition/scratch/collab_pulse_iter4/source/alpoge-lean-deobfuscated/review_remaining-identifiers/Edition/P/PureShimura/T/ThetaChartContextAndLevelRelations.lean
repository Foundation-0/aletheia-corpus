/- Reading edition
Builds a chart context from theta coordinates at level three, relating good points, chart
membership, and unit generators, and shows that residue relations at deeper congruence
levels correspond to scaled same-value pairs.
-/

import P.PureShimura.M.ModelTransferForThetaCoordinates

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusNorm.B
open Matrix PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel MvPolynomial PureShimura2.isBoundedMeasurable2
open PureShimura2.DerivationTools (aeval_mul_const_of_homogeneous)
open PureShimura2.AsympMonotone.T (inv_mem')
open normProduct (IsBoundedIsogeny translateWitt queryKey ratMatrixToComplex Place2 LocalAlgebraicChart inSomeLocalChart Control SubFamily affineLineGrading)
variable {T : AuxiliaryBounds} {D D' : Datum2} {o : TorsionExponents T D} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {C : D'.ThetaFamilyData} {m : T.termModel} {x x' : T.X}
  {γ : IntGL D'.n} {d M N a j p w : ℕ} {A : Subgroup T.G} {κ : Type} {v : Place2 p} {i : Fin (C.r 3)} {y y' : Vec2 D'.n ℝ} {F : Vec2 D'.n ℝ → ℂ}

theorem exists_homogeneous_of_product_substitution {R : Type} (S : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra R ℂ] [Algebra S ℂ] [IsScalarTower R S ℂ] [Finite κ]
    {P : MvPolynomial (Fin a → κ) R} (h : P.IsHomogeneous j) : ∃ Q : MvPolynomial κ S, Q.IsHomogeneous (a * j) ∧
      ∀ (θ : κ → ℂ) s ξ, (∀ I, ξ I = s * ∏ l, θ (I l)) → aeval ξ P = aeval θ Q * s ^ j :=
  ⟨_, h.aeval _ (isHomogeneous_prod_X2 S), fun θ s ξ e => by
    rw [show ξ = _ from _root_.funext fun I => (e I).trans (mul_comm _ _), aeval_mul_const_of_homogeneous h]
    exact congrArg (· * _) (((comp_aeval_apply _ ((aeval θ).restrictScalars R) P).trans (by simp)).symm)⟩
theorem mem_level_set_of_deep_congruence (k : γ ∈ D'.level2 (N * p ^ j)) : γ ∈ affineLineGrading v D' N j := ⟨LinearGroup.roundedWeight_le_scaled (Dvd.intro _ rfl) k, fun ξ q _ i => by
  choose c e using congr_one_of_mem_congruence k i
  refine ⟨∑ l, ((N * c l : ℤ) : ℂ) * ξ l, sum_mem fun l _ => mul_mem (intCast_mem v.V _) (q l), ?_⟩
  rw [Finset.mul_sum, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show ratMatrixToComplex (queryKey γ.1 - 1) i l = (γ.1 - 1) i l by by_cases z : i = l <;> simp [z], e]; push_cast; ring⟩
theorem chart_of_unit_ratio {i'} (c : LocalAlgebraicChart v C i' y) (u : v.V.valuation (C.θ 3 y i / C.θ 3 y i') = 1) : LocalAlgebraicChart v C i y := by
  have e := fun l => (div_div_div_cancel_right₀ c.2.1 (C.θ 3 y l) (C.θ 3 y i)).symm.trans (div_eq_mul_inv _ _)
  exact ⟨c.1, (div_ne_zero_iff.1 (ne_zero_of_valuation_eq_one4 u)).1, fun l => e l ▸ mul_mem (c.2.2.1 l) (inv_mem' _ u.not_lt), c.2.2.2.imp fun _ =>
    And.imp_right fun q l r => by rw [e, map_mul, map_inv₀, q l r, u, inv_one, one_mul]⟩
theorem chart_function_invariant (p0 : 0 < N) (t : 3 ∣ N) (rowSchedule : Control v C N i F) (k : γ ∈ D'.level2 N) (q : y ∈ D'.X) (n : C.θ 3 y i ≠ 0) : F (act2 γ y) = F y := by
  have q' : act2 γ y ∈ D'.X := mulVec_castInt_eq γ y ▸ (exists_denomIso_of_mem_congruence k).choose_spec.2.1.2 y q
  obtain ⟨s, s0, e⟩ := ((C.base N p0 t).1.sep y q _ q').2 ⟨γ, k, rfl⟩
  obtain ⟨r, hSepMem, e'⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y q _ q').2 ⟨γ, LinearGroup.roundedWeight_le_scaled t k, rfl⟩
  obtain ⟨l, P, Q, a, b, c, f⟩ := rowSchedule.2 y q n
  have := f _ q' (by simp [e', hSepMem, n])
  rw [e, show s • C.θ N y = _ from _root_.funext fun _ => mul_comm _ _, ← aeval_eq_eval, aeval_mul_const_of_homogeneous a, aeval_mul_const_of_homogeneous b, aeval_eq_eval, ← f y q n,
    ← mul_assoc] at this
  exact mul_right_cancel₀ c (mul_right_cancel₀ (pow_ne_zero _ s0) this)
variable (o α)
theorem exists_level_subgroup (N) : ∃ A, GradingRep o α N A := ⟨⟨⟨⟨{g | ∃ γ ∈ D'.level2 N, α * o.mat g = queryKey γ.1 * α}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ =>
  ⟨_, mul_mem a c, intertwine_mul2 b d⟩⟩, 1, one_mem _, mat_one_intertwines⟩, fun ⟨_, a, b⟩ => ⟨_, inv_mem a, intertwine_inv b⟩⟩, fun _ => Iff.rfl⟩
def correspondsToLevelSet (S : Set (IntGL D'.n)) (A : Subgroup T.G) : Prop := ∀ g, g ∈ A ↔ ∃ γ ∈ S, α * o.mat g = queryKey γ.1 * α
variable (C)
def thetaChar : Prop := ∀ N A, 0 < N → 3 ∣ N → GradingRep o α N A → ∃ (a w : ℕ) (b : (Fin (a + 1) → Fin (C.r N)) → T.R),
  (∀ I, T.extendedDegree (w + 1) (b I) ∧ b I ∈ T.fixedPoints A) ∧ (∀ x, IsPowerProductForm (fun I => T.ev x (b I)) (C.θ N (point2 o α x))) ∧
    ∀ j, ∀ f ∈ T.fixedPoints A, T.extendedDegree ((w + 1) * j) f → ∃ P : MvPolynomial _ AlgNumbers, P.IsHomogeneous j ∧ f = aeval b P
structure fiberTranslationCentralizer (m : T.termModel) (v : Place2 p) (w : ℕ) (b : (Fin (a + 1) → Fin (C.r 3)) → T.R) : Prop where
  hk : ∃ d, IsBoundedIsogeny D D' d α
  exceptionRateNNReal : thetaChar o α C
  hRelation3 : ModPFrobenius.TaggedIndex m v.V p
  dg : ∀ I, T.extendedDegree (w + 1) (b I) ∧ b I ∈ m.A v.V ⊤
  vr : ∀ x, IsPowerProductForm (fun I => T.ev x (b I)) (C.θ 3 (point2 o α x))
  un : ∀ x, m.CoordinateFamily v.V x → ∃ I, v.V.valuation (T.ev x (b I)) = 1
  orbit_iff : ∀ x, (∃ t : ℂˣ, m.CoordinateFamily v.V (t • x)) ↔ inSomeLocalChart v C (point2 o α x)
variable {o α C}
theorem corresponds_level_zero (l : GradingRep o α N A) : correspondsToLevelSet o α (affineLineGrading v D' N 0) A := fun g =>
  (l g).trans (exists_congr fun _ => and_congr_left' ⟨fun k => mem_level_set_of_deep_congruence (by rwa [pow_zero, mul_one]), And.left⟩)
section
variable (h : IsBoundedIsogeny D D' d α) (p0 : 0 < M) (t0 : 3 ∣ M) (is : Is o α C M m)
include h p0 t0 is
theorem thetaChar_of_generated_invariants (exceptionRateNNReal : ModularFormStatement) : thetaChar o α C := fun N A p t l => by
  obtain ⟨w, wt⟩ := (C.base N p t).1.full
  have := exceptionRateNNReal T D D' o α C M m N w ⟨d, h⟩ p0 t0 is p t wt A l
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 wt.1
  obtain ⟨a, e⟩ := Nat.exists_eq_add_one.2 T.kpos
  rw [e] at this
  obtain ⟨b, s, q, r⟩ := this
  obtain ⟨l, -⟩ := Function.ne_iff.1 ((C.base N p t).1.model.ne _ EntrywiseAnalyticAt.P.base_point_mem_domain)
  exact ⟨a, w, b, fun I => ⟨(q I).1, (q I).2.1⟩, fun x => ⟨s x, ((q fun _ => l).2.2 x).1, fun I => ((q I).2.2 x).2⟩, r⟩
theorem exists_scaled_good_iff_chart (V : ValuationSubring ℂ) (x : T.X) : (∃ t : ℂˣ, m.CoordinateFamily V (t • x)) ↔ ∃ j, point2 o α x ∈ D'.X ∧ C.θ M (point2 o α x) j ≠ 0 ∧
    (∀ l, C.θ M (point2 o α x) l / C.θ M (point2 o α x) j ∈ V) ∧ ∃ A ∈ C.𝒯 M, ∀ l ∈ A, V.valuation (C.θ M (point2 o α x) l / C.θ M (point2 o α x) j) = 1 := by
  classical
  obtain ⟨a, e, v, cd, ch⟩ := is.hVertical
  refine ⟨fun ⟨t, k⟩ => ?_, fun ⟨j, _, n, u, A, k, b⟩ => ?_⟩
  · rw [← pointToModel_units_smul t x]
    obtain ⟨j, n, u⟩ := exists_dominant_index V.valuation.toMonoidWithZeroHom ((C.base M p0 t0).1.model.ne _ (pointToModel_mem2 (o := o) h (t • x)))
    obtain ⟨c, q, r⟩ := (membership_iff.1 k).2
    have u' := fun l => (V.valuation_le_one_iff _).1 (u l)
    refine ⟨j, pointToModel_mem2 h _, n, u', ((ch c).1 q).2.imp fun A => And.imp_right fun s l z => ?_⟩
    obtain ⟨i, s, l, rfl⟩ := s l z
    have := (packed_of_product_form (v _)).eq n (e i)
    rw [e.symm_apply_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)] at this
    exact (valuation_eq_one_of_mul3 (u' _) (prod_mem fun _ _ => u' _) (valuation_eq_one_of_mul3 (k.1 _) (mul_mem (u' _) (prod_mem fun _ _ => u' _)) (this ▸ r i s)).2).1
  · have n' := ((packed_of_product_form (v x)).discriminant_ne_zero_of_adjoint j).2 n
    have z : ∀ I, T.ev ((Units.mk0 _ n')⁻¹ • x) (m.z (e.symm I)) = ∏ l, C.θ M (point2 o α x) (I l) / C.θ M (point2 o α x) j := fun I => by
      rw [ev_smul_z, (packed_of_product_form (v x)).eq n I, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ n']; rfl
    refine ⟨_, membership_iff.2 ⟨e.symm.surjective.forall.2 fun I => z I ▸ prod_mem fun _ _ => u _, ∑ l ∈ A, .single (e.symm fun _ => l) 1 +
      .single (e.symm fun _ => j) (m.e - A.card), (ch _).2 ⟨by simp [cd A k, -Finsupp.single_tsub], A, k, fun l q =>
        ⟨e.symm fun _ => l, Finsupp.mem_support_iff.2 fun z => ?_, 0, by simp⟩⟩, fun i s => ?_⟩⟩
    · rw [Finsupp.add_apply, Finsupp.finset_sum_apply, add_eq_zero, Finset.sum_eq_zero_iff] at z
      simpa using z.1 l q
    · rcases Finset.mem_union.1 (Finsupp.support_add s) with s | s
      · obtain ⟨l, q, s⟩ := Finsupp.mem_support_finset_sum _ s
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset s), z, map_prod]
        exact Finset.prod_eq_one fun _ _ => b l q
      · simp [Finset.mem_singleton.1 (Finsupp.support_single_subset s), z, n]
end
theorem exists_chart_context (exceptionRateNNReal : ModularFormStatement) (h : IsBoundedIsogeny D D' d α) (is : Is o α C 3 m) : ∃ (a : ℕ) (e : m.κ ≃ (Fin (a + 1) → _)), ∀ p (v : Place2 p), ModPFrobenius.TaggedIndex m v.V p →
    fiberTranslationCentralizer o α C m v 0 fun I => m.z (e.symm I) :=
  let ⟨a, e, q, _⟩ := is.hVertical
  ⟨a, e, fun _ v hRelation3 => ⟨⟨d, h⟩, thetaChar_of_generated_invariants h three_pos dvd_rfl is exceptionRateNNReal, hRelation3, fun _ => ⟨m.hOneLeZ2 _, m.z_mem2 _ _⟩, fun x => packed_of_product_form (q x),
    fun _ k => e.symm.surjective.exists.1 (exists_unit_coordinate2 k), exists_scaled_good_iff_chart h three_pos dvd_rfl is v.V⟩⟩
namespace fiberTranslationCentralizer
variable {b : (Fin (a + 1) → Fin (C.r 3)) → T.R} (c : fiberTranslationCentralizer o α C m v w b)
include c
theorem diagonal_generator_unit (k : m.CoordinateFamily v.V x) (q : LocalAlgebraicChart v C i (point2 o α x)) : v.V.valuation (T.ev x (b fun _ => i)) = 1 :=
  let ⟨I, u⟩ := c.un x k
  (valuation_eq_one_of_mul3 (m.ev_mem_of_coords_mem k.1 _ (c.dg _).2) (prod_mem fun _ _ => q.2.2.1 _) ((congrArg _ ((c.vr x).eq q.2.1 I)).symm.trans u)).1
theorem exists_chart_of_good (k : m.CoordinateFamily v.V x) : ∃ i, LocalAlgebraicChart v C i (point2 o α x) := (c.orbit_iff x).1 ⟨1, (one_smul ℂˣ x).symm ▸ k⟩
theorem chart_of_diagonal_generator_unit (k : m.CoordinateFamily v.V x) (u : v.V.valuation (T.ev x (b fun _ => i)) = 1) : LocalAlgebraicChart v C i (point2 o α x) := by
  obtain ⟨l, q⟩ := c.exists_chart_of_good k
  have := (congrArg _ ((c.vr x).eq q.2.1 fun _ => i)).symm.trans u
  rw [map_mul, c.diagonal_generator_unit k q, one_mul, Fin.prod_const, map_pow] at this
  exact chart_of_unit_ratio q ((pow_eq_one_iff_of_nonneg zero_le a.succ_ne_zero).1 this)
theorem exists_preimage_point (q : LocalAlgebraicChart v C i y) : ∃ x, point2 o α x = y ∧ m.CoordinateFamily v.V x :=
  let ⟨x, e⟩ := pointToModel_surjective c.hk.choose_spec o q.1; let ⟨t, k⟩ := (c.orbit_iff x).2 ⟨i, e ▸ q⟩
  ⟨_, (pointToModel_units_smul t x).trans e, k⟩
variable (p0 : 0 < N) (t0 : 3 ∣ N)
include p0 t0
theorem exists_chart_ratio_function (l : GradingRep o α N A) (le : A ≤ m.Γ) {f n} (k : f ∈ m.B v.V A) (dg : T.extendedDegree ((w + 1) * n) f) :
    ∃ F, Control v C N i F ∧ ∀ x, F (point2 o α x) = T.ev x f / T.ev x (b fun _ => i) ^ n := by
  obtain ⟨d, h⟩ := c.hk
  have e := Function.FactorsThrough.extend_apply (f := point2 o α) (g := fun x => T.ev x f / T.ev x (b fun _ => i) ^ n) (fun x x' q => by
    obtain ⟨s, rfl⟩ := exists_unit_smul_of_pointToModel_eq h q
    simp only [ev_smul_of_homogeneous dg, ev_smul_of_homogeneous (c.dg _).1, mul_pow, pow_mul]
    exact (mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ s.ne_zero))).symm) 0
  refine ⟨_, ⟨fun y q => ?_, fun y q z => ?_⟩, e⟩
  · obtain ⟨x, rfl, r⟩ := c.exists_preimage_point q
    rw [e, div_eq_mul_inv, ← inv_pow]
    exact mul_mem (ev_mem r.1 k) (pow_mem (inv_mem' _ (c.diagonal_generator_unit r q).not_lt) n)
  obtain ⟨a', w', b', -, vr, fl⟩ := c.exceptionRateNNReal N A p0 t0 l
  have u : b (fun _ => i) ∈ IsTrivialOn A := (m.mem_integral_iff.1 (m.A_top_le_B le (c.dg _).2)).1
  obtain ⟨P, one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ := fl ((w + 1) * n) _ ((IsTrivialOn A).mul_mem (m.mem_integral_iff.1 k).1 (pow_mem u (n * w'))) (by
    convert degree_mul4 dg (extended_degree_pow (c.dg _).1 _) using 1; ring)
  obtain ⟨Q, hQMem, hQSpec⟩ := fl ((w + 1) * n) _ (mul_mem (pow_mem u n) (pow_mem u (n * w'))) (by
    convert degree_mul4 (extended_degree_pow (c.dg _).1 _) (extended_degree_pow (c.dg _).1 _) using 1; ring)
  obtain ⟨P', one_le_second_constant, scaled_second_constant_le_aux⟩ := exists_homogeneous_of_product_substitution ℂ one_le_I_two
  obtain ⟨Q', hQPrimeNeZero, hQPrimeEval⟩ := exists_homogeneous_of_product_substitution ℂ hQMem
  have : ∀ y ∈ D'.X, C.θ 3 y i ≠ 0 → eval (C.θ N y) Q' ≠ 0 ∧ _ * eval (C.θ N y) Q' = eval (C.θ N y) P' := fun y q z => by
    obtain ⟨x, rfl⟩ := pointToModel_surjective h o q
    obtain ⟨s, s0, hs⟩ := vr x
    have n0 := pow_ne_zero n (((c.vr x).discriminant_ne_zero_of_adjoint i).2 z)
    have hSecondBound := scaled_second_constant_le_aux _ s _ hs
    have hEstimate := hQPrimeEval _ s _ hs
    rw [← comp_aeval_apply, aeval_eq_eval] at hSecondBound hEstimate
    rw [← alpha_add_three_le_two_pow_I_two, map_mul] at hSecondBound
    rw [← hQSpec, map_mul, map_pow] at hEstimate
    refine ⟨left_ne_zero_of_mul (hEstimate ▸ mul_ne_zero n0 (by rw [map_pow, pow_mul]; exact pow_ne_zero _ n0)),
      (congrArg (· * _) (e x)).trans (mul_right_cancel₀ (pow_ne_zero ((w + 1) * n) s0) ?_)⟩
    rw [mul_assoc, ← hSecondBound, ← hEstimate, ← mul_assoc, div_mul_cancel₀ _ n0]
  exact ⟨_, P', Q', one_le_second_constant, hQPrimeNeZero, (this y q z).1, fun y q z => (this y q z).2⟩
theorem hasGraphSizeBound_of_invariant (rowSchedule : Control v C N i F) {S} (l : correspondsToLevelSet o α S A) (inv : ∀ γ ∈ S, ∀ y ∈ D'.X, C.θ 3 y i ≠ 0 → F (act2 γ y) = F y) :
    hasGraphSizeBound m v.V A (b fun _ => i) fun x => F (point2 o α x) := by
  obtain ⟨d, h⟩ := c.hk
  obtain ⟨a', -, b', -, vr, -⟩ := c.exceptionRateNNReal N _ p0 t0 (exists_level_subgroup o α N).choose_spec
  refine ⟨⟨(c.dg _).2, _, (c.dg _).1⟩, ⟨_, inferInstance, b', fun x z => ?_⟩, fun s x => by simp [pointToModel_units_smul], fun g k x z =>
    let ⟨γ, q, r⟩ := (l g).1 k; (congrArg F (pointToModel_equivariant r x)).trans (inv γ q _ (pointToModel_mem2 h x) (((c.vr x).discriminant_ne_zero_of_adjoint i).1 z)),
    fun x k u => rowSchedule.1 _ (c.chart_of_diagonal_generator_unit k u)⟩
  obtain ⟨n, P, Q, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux⟩ := rowSchedule.2 _ (pointToModel_mem2 h x) (((c.vr x).discriminant_ne_zero_of_adjoint i).1 z)
  obtain ⟨l, hCoordNe⟩ := Function.ne_iff.1 ((C.base N p0 t0).1.model.ne _ (pointToModel_mem2 (o := o) h x))
  choose s s0 hs using vr
  have e : ∀ x, ∀ P : MvPolynomial _ ℂ, P.IsHomogeneous n → aeval (fun I => T.ev x (b' I)) (rename (Fin.cons · fun _ => l) P) =
      eval (C.θ N (point2 o α x)) P * (s x * C.θ N (point2 o α x) l ^ a') ^ n := fun x P k => by
    rw [aeval_rename, ← aeval_eq_eval, ← aeval_mul_const_of_homogeneous k]
    exact congrArg (aeval · P) (_root_.funext fun j => (hs x _).trans (by simp [Fin.prod_univ_succ, mul_left_comm]))
  exact ⟨_, _, (e x Q alpha_add_three_le_two_pow_I_two).trans_ne (mul_ne_zero one_le_second_constant (pow_ne_zero _ (mul_ne_zero (s0 x) (pow_ne_zero _ hCoordNe)))), fun x z =>
    Eq.trans (by rw [e x Q alpha_add_three_le_two_pow_I_two, ← mul_assoc, scaled_second_constant_le_aux _ (pointToModel_mem2 h x) (((c.vr x).discriminant_ne_zero_of_adjoint i).1 z)]) (e x P one_le_I_two).symm⟩
variable (invariant_integrality_holds : invariantIntegralityAtPrimes) (l : correspondsToLevelSet o α (affineLineGrading v D' N j) A) (le : A ≤ m.Γ) (intervalProjection2 : m.EtaleIdentityChart v.V A)
include l
omit t0 in
theorem sub2 : 0 < N * p ^ j ∧ A ∈ T.Op ∧ ∃ B ≤ A, GradingRep o α (N * p ^ j) B :=
  let ⟨B, q⟩ := exists_level_subgroup o α (N * p ^ j)
  have z := Nat.mul_pos p0 (pow_pos c.hRelation3.1.pos j)
  have s : B ≤ A := fun g k => (l g).2 (((q g).1 k).imp fun _ => And.imp_left mem_level_set_of_deep_congruence)
  ⟨z, (T.up B (mem_op_of_lift c.hk.choose_spec z q)).1 A s, B, s, q⟩
include le
theorem exists_units_sameValue_of_subFamily (k : m.CoordinateFamily v.V x) (k' : m.CoordinateFamily v.V x') (q : SubFamily v C N j (point2 o α x) (point2 o α x')) : ∃ s s' : ℂˣ, m.sameValueAt v.V A (s • x) (s' • x') := by
  obtain ⟨i, c1, c2, q⟩ := q
  obtain ⟨p1, -, B, s, lb⟩ := c.sub2 p0 l
  have r : ∀ n, ∀ f ∈ m.B v.V A, T.extendedDegree ((w + 1) * n) f →
      (T.ev x f / T.ev x (b fun _ => i) ^ n, T.ev x' f / T.ev x' (b fun _ => i) ^ n) ∈ congruentPairs v.V := fun n f t dg => by
    obtain ⟨F, rowSchedule, e⟩ := c.exists_chart_ratio_function (i := i) p1 (t0.mul_right _) lb (s.trans le) (m.mem_integral_iff.2 ⟨fun g a => (m.mem_integral_iff.1 t).1 g (s a), (m.mem_integral_iff.1 t).2⟩) dg
    rw [← e, ← e]
    refine ⟨rowSchedule.1 _ c1, rowSchedule.1 _ c2, q F rowSchedule fun γ a y z _ => ?_⟩
    obtain ⟨x, rfl⟩ := pointToModel_surjective c.hk.choose_spec o z
    obtain ⟨g, r⟩ := lift c.hk.choose_spec o a.1
    rw [← pointToModel_equivariant r, e, e, ev_smul_of_invariant2 (m.mem_integral_iff.1 t).1 ((l g).2 ⟨γ, a, r⟩), ev_smul_of_invariant2 (m.mem_invariants_of_mem_A (c.dg _).2) (le ((l g).2 ⟨γ, a, r⟩))]
  obtain ⟨n, u⟩ := exists_unit_coordinate2 k
  have z := m.A_top_le_B (V := v.V) le (m.z_mem2 _ n)
  have g := r 1 _ (pow_mem z (w + 1)) (mul_comm 1 _ ▸ extended_degree_pow (m.hOneLeZ2 n) _)
  have u' : v.V.valuation (T.ev x' (m.z n)) = 1 := (pow_eq_one_iff_of_nonneg zero_le w.succ_ne_zero).1 (by
    simpa [c.diagonal_generator_unit k' c2] using valuation_eq_one_of_congruent g (by simp [u, c.diagonal_generator_unit k c1]))
  refine ⟨(Units.mk0 _ (ne_zero_of_valuation_eq_one4 u))⁻¹, (Units.mk0 _ (ne_zero_of_valuation_eq_one4 u'))⁻¹, sameValue_of_homogeneous_congruent (k.eq_one_of_unit (by simp [u])) (k'.eq_one_of_unit (by simp [u'])) fun e f t dg =>
    right_mem_congruent_of_mul (show (_ ^ e, _ ^ e) ∈ _ from pow_mem g e) (by simp [u, c.diagonal_generator_unit k c1]) ?_⟩
  have := ne_zero_of_valuation_eq_one4 u
  have := ne_zero_of_valuation_eq_one4 u'
  convert r e _ (mul_mem t (pow_mem z (w * e))) (by convert degree_mul4 dg (extended_degree_pow (m.hOneLeZ2 n) _) using 1; ring) using 2 <;>
    simp only [ev_smul_of_homogeneous dg, map_mul, map_pow, Units.val_inv_eq_inv_val, Units.val_mk0, pow_one, div_pow, inv_pow] <;> field_simp <;> ring
include invariant_integrality_holds intervalProjection2
theorem subFamily_of_sameValue (k : m.sameValueAt v.V A x x') : SubFamily v C N j (point2 o α x) (point2 o α x') :=
  let ⟨i, q⟩ := c.exists_chart_of_good k.1; let ⟨p1, op, _⟩ := c.sub2 p0 l
  ⟨i, q, c.chart_of_diagonal_generator_unit k.2.1 (valuation_eq_one_of_congruent (eval_pair_mem_congruent k (m.A_top_le_B le (c.dg _).2)) (c.diagonal_generator_unit k.1 q)), fun _ rowSchedule inv =>
    (function_values_congruent invariant_integrality_holds ⟨c.hRelation3, op, le, intervalProjection2⟩ (c.hasGraphSizeBound_of_invariant p1 (t0.mul_right _) rowSchedule l inv) k.1 (c.diagonal_generator_unit k.1 q) k).2.2⟩
theorem related_iff_scaled_sameValue (x x') : SubFamily v C N j (point2 o α x) (point2 o α x') ↔ ∃ s s' : ℂˣ, m.sameValueAt v.V A (s • x) (s' • x') := by
  refine ⟨fun q => ?_, fun ⟨s, s', k⟩ => pointToModel_units_smul s x ▸ pointToModel_units_smul s' x' ▸ c.subFamily_of_sameValue p0 t0 invariant_integrality_holds l le intervalProjection2 k⟩
  obtain ⟨t, k⟩ := (c.orbit_iff x).2 (q.imp fun _ => And.left)
  obtain ⟨t', k'⟩ := (c.orbit_iff x').2 (q.imp fun _ r => r.2.1)
  obtain ⟨s, s', r⟩ := c.exists_units_sameValue_of_subFamily p0 t0 l le k k' (by rwa [pointToModel_units_smul, pointToModel_units_smul])
  exact ⟨_, _, mul_smul s t x ▸ mul_smul s' t' x' ▸ r⟩
end fiberTranslationCentralizer
theorem subgroup_le_base_of_level (l₀ : GradingRep o α M m.Γ) (t : M ∣ N) (l : correspondsToLevelSet o α (affineLineGrading v D' N j) A) : A ≤ m.Γ := fun g k =>
  (l₀ g).2 (((l g).1 k).imp fun _ => And.imp_left fun q => LinearGroup.roundedWeight_le_scaled t q.1)
theorem chart_assembly_holds (exceptionRateNNReal : ModularFormStatement) (invariant_integrality_holds : invariantIntegralityAtPrimes) : ReductionMatchesSubfamily := fun _ _ _ _ _ _ _ ⟨_, h⟩ is p v _ _ hRelation3 p0 t0 l intervalProjection2 =>
  let ⟨_, _, c⟩ := exists_chart_context exceptionRateNNReal h is
  (c p v hRelation3).related_iff_scaled_sameValue p0 t0 invariant_integrality_holds (corresponds_level_zero l) (subgroup_le_base_of_level is.level2 t0 (corresponds_level_zero (v := v) l)) intervalProjection2

end PureShimura2.FrobeniusNorm.B
