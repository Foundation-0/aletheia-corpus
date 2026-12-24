/- Reading edition
Transfers points, divisibility, primality and proportionality between the ultraproduct
limit field and its coordinates, constructs limit parametrizations and steps of the curve
chain, and assembles the dense or bounded steps alternative.
-/

import P.AdditionalResults.L.LimitFieldSpecializationLemmas
import P.AdditionalResults.H.HeightBoundsForHomogeneousMaps
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace SupplementaryConditions.TraceForms
open MvPolynomial Module
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open ArithmeticBackground (Qbar ArithmeticCompatibleForms CoordDual)
open BoundContext (algebraicTupleLogHeight)
open SupplementaryConditions.ThetaHeights (Support2 IsRelAlgClosed2)
noncomputable section
variable {τ : Type}

theorem exists_eventually_choice {X : ℕ → Type} [∀ n, Nonempty (X n)] {p : ∀ n, X n → Prop} (h : ∀ᶠ n in hyperfilterNat, ∃ x, p n x) :
    ∃ x : ∀ n, X n, ∀ᶠ n in hyperfilterNat, p n (x n) := ⟨fun n => Classical.epsilon (p n), h.mono fun _ => Classical.epsilon_spec⟩
theorem dvd_of_map_dvd2 {K L : Type} [Field K] [Field L] [Infinite K] (s : K →+* L) {a b : MvPolynomial τ K}
    (h : map s a ∣ map s b) : a ∣ b := by
  obtain ⟨r, e⟩ := h
  obtain ⟨φ, Φ, hPhiSpec, k1_2, hEvalEq59⟩ := exists_coeff_descent_separating (σ := τ) s one_ne_zero
  refine ⟨C (φ 1)⁻¹ * Φ r, MvPolynomial.funext fun x => ?_⟩
  have : φ (1 * eval (s ∘ x) (map s b)) = φ (eval (s ∘ x) r * eval (s ∘ x) (map s a)) := by
    rw [e, one_mul, map_mul (eval _), mul_comm]
  rw [eval_map_comp2, eval_map_comp2, k1_2, k1_2, ← (hEvalEq59 r).2.2] at this
  rw [map_mul, map_mul, eval_C, mul_left_comm, mul_comm (eval x a), ← this, inv_mul_cancel_left₀ hPhiSpec]
theorem prime_of_map_prime {K L : Type} [Field K] [Field L] [Infinite K] (s : K →+* L) {q : MvPolynomial τ K}
    (h : Prime (map s q)) : Prime q :=
  ⟨fun z => h.ne_zero (by rw [z, map_zero]), fun u => h.not_unit (u.map _), fun a b d =>
    (h.dvd_or_dvd (by rw [← map_mul]; exact _root_.map_dvd _ d)).imp (dvd_of_map_dvd2 s) (dvd_of_map_dvd2 s)⟩
theorem exists_small_iterate_mem {K V : Type} [SMul K V] {Φ : V → V} {Z : V → Prop} {l : ℕ} (hLPos17 : 0 < l) (inv : ∀ y, Z y ↔ Z (Φ^[l] y))
    (scaleChain : ∀ (c : K) y, Z y → Z (c • y)) (hΦ : ∀ (c : K) y, ∃ c' : K, Φ (c • y) = c' • Φ y) {x y : V} {a b : ℕ} {c : K}
    (hx : Z x) (e : Φ^[a] y = c • Φ^[b] x) : ∃ r < l, Z (Φ^[r] y) := by
  have it : ∀ u y, Z y ↔ Z (Φ^[l * u] y) := fun u y => by
    induction u with
    | zero => rfl
    | succ u ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ← inv, ih]
  have st : ∀ k, ∃ c' : K, Φ^[a + k] y = c' • Φ^[b + k] x := fun k => by
    induction k with
    | zero => exact ⟨c, e⟩
    | succ k ih =>
      obtain ⟨c', ih⟩ := ih
      rw [← add_assoc, ← add_assoc, Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact hΦ _ _
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left b hLPos17)
  obtain ⟨c', e'⟩ := st k
  refine ⟨(a + k) % l, Nat.mod_lt _ hLPos17, (it ((a + k) / l) _).2 ?_⟩
  rw [← Function.iterate_add_apply, Nat.div_add_mod, e', ← hk]
  exact scaleChain _ _ ((it b x).1 hx)

namespace DescentSequence
variable {δ : ℕ} (S : DescentSequence δ)
abbrev specializeVec (n : ℕ) (y : τ → S.LimitAlgebraicClosure) : τ → Qbar := germFamilyRep n fun i => (y i : Q)
theorem specialize_eval2 (y : τ → S.LimitAlgebraicClosure) (A : MvPolynomial τ S.LimitAlgebraicClosure) :
    ∀ᶠ n in hyperfilterNat, germRep ((eval y A : S.LimitAlgebraicClosure) : Q) n = eval (S.specializeVec n y) (S.specializePoly n A) := by
  rw [S.coe_eval_eq_aeval2]; exact S.specialize_aeval _ A
theorem eval_eq_zero_iff_eventually {y : τ → S.LimitAlgebraicClosure} {A : MvPolynomial τ S.LimitAlgebraicClosure} : eval y A = 0 ↔ ∀ᶠ n in hyperfilterNat, eval (S.specializeVec n y) (S.specializePoly n A) = 0 := by
  rw [← S.aeval_eq_zero_iff_eventually_specialize, ← S.coe_eval_eq_aeval2]; exact ZeroMemClass.coe_eq_zero.symm
theorem eq_of_eventually_specialize {y y' : τ → S.LimitAlgebraicClosure} (h : ∀ᶠ n in hyperfilterNat, S.specializeVec n y = S.specializeVec n y') : y = y' :=
  _root_.funext fun i => Subtype.ext (germ_eq_iff_eventually.2 (h.mono fun _ a => congrFun a i))
theorem eventually_specializeVec_ne_zero {y : τ → S.LimitAlgebraicClosure} (h : y ≠ 0) : ∀ᶠ n in hyperfilterNat, S.specializeVec n y ≠ 0 :=
  eventually_component_ne_zero fun z => h (_root_.funext fun i => Subtype.ext (congrFun z i))
theorem exists_limit_point [Finite τ] (x : ∀ n, τ → (S.d n).K) : ∃ y : τ → S.LimitAlgebraicClosure, ∀ᶠ n in hyperfilterNat, S.specializeVec n y = (S.d n).σ ∘ x n := by
  obtain ⟨y, h⟩ := exists_germ_vector fun n => (S.d n).σ ∘ x n
  exact ⟨fun i => ⟨y i, S.mem_algClosure_of_eventually_range (h.mono fun n a => ⟨x n i, (congrFun a i).symm⟩)⟩, h⟩
theorem eventually_specialize_eval {τ' : Type} [Finite τ'] {F : τ' → MvPolynomial τ S.LimitAlgebraicClosure} {G : ℕ → τ' → MvPolynomial τ Qbar}
    (h : ∀ᶠ n in hyperfilterNat, ∀ i, S.specializePoly n (F i) = G n i) (t : τ → S.LimitAlgebraicClosure) :
    ∀ᶠ n in hyperfilterNat, S.specializeVec n (fun i => eval t (F i)) = fun i => eval (S.specializeVec n t) (G n i) := by
  filter_upwards [h, eventually_all.2 fun i => S.specialize_eval2 t (F i)] with n a b
  exact _root_.funext fun i => (b i).trans (congrArg _ (a i))
theorem exists_smul_of_eventually_smul {t t' : τ → S.LimitAlgebraicClosure} (t0 : t ≠ 0) (h : ∀ᶠ n in hyperfilterNat, ∃ c : Qbar, S.specializeVec n t' = c • S.specializeVec n t) :
    ∃ c : S.LimitAlgebraicClosure, t' = c • t := by
  obtain ⟨i, i0⟩ := Function.ne_iff.1 t0
  refine ⟨t' i / t i, _root_.funext fun l => ?_⟩
  have : t' l * t i = t' i * t l := Subtype.ext (germ_eq_iff_eventually.2 (by
    filter_upwards [h, eventually_out_mul (t' l : Q) (t i), eventually_out_mul (t' i : Q) (t l)] with n ⟨c, a⟩ x y
    have u : germRep (t' l : Q) n = c * germRep (t l : Q) n := congrFun a l
    have v : germRep (t' i : Q) n = c * germRep (t i : Q) n := congrFun a i
    exact x.trans ((by rw [u, v]; ring : _ = _).trans y.symm)))
  exact ((eq_div_iff i0).2 this).trans (div_mul_eq_mul_div _ _ _).symm
theorem height_embed_eq : ∀ᶠ n in hyperfilterNat, ∀ x : CoordSpace (S.d n).K 1, algebraicTupleLogHeight ((S.d n).σ ∘ x) = ht x := by
  obtain ⟨_, E, h, -⟩ := S.fin ∅
  exact h.mono fun n a x => (BoundContext.affineHeight_comp_embedding (E n) ((S.d n).σ.codRestrict (E n).F a.1 ∘ x)).trans (logHouse_comp_ringHom _ x)
theorem exists_smul_bounded_of_eventually_height_le [Fintype τ] {t : τ → S.LimitAlgebraicClosure} (h : ∀ᶠ n in hyperfilterNat, algebraicTupleLogHeight (S.specializeVec n t) ≤ (S.d n).τ) :
    ∃ (c : S.LimitAlgebraicClosure) (y : τ → S.boundedLimitSubfield), t = c • S.boundedLimitSubfield.subtype ∘ y := by
  rcases eq_or_ne t 0 with rfl | t0
  · exact ⟨0, 0, (zero_smul _ _).symm⟩
  obtain ⟨i, i0⟩ := Function.ne_iff.1 t0
  have k : uniformHeightOrSubspace (fun n => (S.d n).D) (fun n => (S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J) fun i => (t i : Q) :=
    ⟨1, (h.and S.limit_weights_ge_one).mono fun n a => by
      rw [Nat.cast_one, one_mul, pow_one]
      exact a.1.trans ((le_add_of_nonneg_right (div_nonneg (zero_le_one.trans (S.d n).one.2) (by positivity))).trans
        (le_mul_of_one_le_left (zero_le_one.trans a.2.2) (Nat.one_le_cast.2 a.2.1)))⟩
  exact ⟨t i, fun l => ⟨t l / t i, Subfield.mem_comap.2 (by rw [map_div₀]; exact (mem_boundedField_iff S.limit_weights_ge_one).2 (k.isBetweenAt_of_affine S.limit_weights_ge_one l i))⟩,
    _root_.funext fun l => (mul_div_cancel₀ _ i0).symm⟩
theorem index_lt_three_J (j : ℤ) : ∀ᶠ n in hyperfilterNat, S.level2 n j < 3 * (S.d n).J := (S.eventually_index_shift j 1).mono fun n h => by omega
theorem index_natCast (n j : ℕ) : S.level2 n j = S.j₀ n + j := by simp only [level2]; omega
theorem eventually_mem_curve_of_mem {j : ℤ} {z : PointParamIndex → S.LimitAlgebraicClosure} (h : z ∈ S.Y j) : ∀ᶠ n in hyperfilterNat, ∃ x ∈ (S.d n).C.X (S.level2 n j),
    S.specializeVec n (z ∘ .inr) = (S.d n).σ ∘ x ∧ S.specializeVec n (z ∘ .inl) = fun i => eval (S.specializeVec n (z ∘ .inr)) (S.ι n j i) :=
  h.mono fun n ⟨x, a, b⟩ => by
    have k : S.specializeVec n (z ∘ .inr) = (S.d n).σ ∘ x := _root_.funext fun i => congrFun b (.inr i)
    exact ⟨x, a, k, k ▸ _root_.funext fun i => congrFun b (.inl i)⟩
theorem representativeOrZero (j : ℤ) (H : ℕ → ArithmeticCompatibleForms Qbar 1) (h : ∀ᶠ n in hyperfilterNat, H n ≠ 0 ∧ ∃ e ≤ n * (S.d n).D, (H n).IsHomogeneous e) :
    ∃ z ∈ S.Y j, ∀ᶠ n in hyperfilterNat, eval (S.specializeVec n (z ∘ .inr)) (H n) ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_eventually_choice (p := fun n (x : CoordSpace (S.d n).K 1) => x ∈ (S.d n).C.X (S.level2 n j) ∧
      eval ((S.d n).σ ∘ x) (H n) ≠ 0) (by
    filter_upwards [h, S.index_lt_three_J j, eventually_ge 1] with n ⟨a, e, b, c⟩ l n1
    by_contra z
    refine a (generalPosition_iff.1 ((generalPosition_image_iff (S.d n).σ).2 ((S.d n).C.gen _ l.le).1) _ e c (b.trans (Nat.mul_le_mul_left _
      ((Nat.le_mul_of_pos_left _ finrank_pos).trans (Nat.le_self_pow (by omega) _)))) ?_)
    rintro _ ⟨x, u, rfl⟩
    exact by_contra fun v => z ⟨x, u, v⟩)
  obtain ⟨z, hz⟩ := S.exists_limit_point fun n => Sum.elim (fun i => eval (x n) (((S.d n).C.C (S.level2 n j)).ι i)) (x n)
  refine ⟨z, (hx.and hz).mono fun n a => ⟨x n, a.1.1, a.2.trans (_root_.funext fun i => ?_)⟩, (hx.and hz).mono fun n a => ?_⟩
  · cases i
    exacts [(eval_map_comp2 _ _ _).symm, rfl]
  · rw [show S.specializeVec n (z ∘ .inr) = (S.d n).σ ∘ x n from _root_.funext fun i => congrFun a.2 (.inr i)]
    exact a.1.2
theorem denseSpecializations_zero (ratio_mem_adjoin : CurveParamFacts) (u : S.TendsToInfinity) : AvoidsForms (S.Y 0) := fun G g => by
  obtain ⟨z, a, b⟩ := S.representativeOrZero 0 (fun n => bind₁ (S.ι n 0) (S.specializePoly n G)) (by
    filter_upwards [S.specialize_ne_zero2 g.1, u.eventually_gt_atTop G.totalDegree, S.index_lt_three_J 0, eventually_ge G.totalDegree] with n a b c d
    obtain ⟨k1_2, hEvalEq59⟩ := CoordDual.of_homogeneous_ne_zero (S.specialize_isHomogeneous g.2 n) a
    have p := S.prob n 0
    refine ⟨fun z => b.not_ge ?_, _, (mul_comm _ _).le.trans (Nat.mul_le_mul d ((S.d n).C.le _ c.le)),
      (S.specialize_isHomogeneous g.2 n).aeval _ p.hom.1⟩
    rw [← hEvalEq59, ← p.hom.2.totalDegree p.prime.ne_zero]
    exact totalDegree_le_of_dvd_of_isDomain (((ratio_mem_adjoin _ _ _ _ p).1 _ k1_2).1 z) a)
  refine ⟨z, a, fun e => ((S.eval_eq_zero_iff_eventually.1 e).and ((S.eventually_mem_curve_of_mem a).and b)).exists.elim fun n ⟨x, ⟨_, _, _, y⟩, w⟩ => w ?_⟩
  rw [eval_compose, ← y, x]
theorem exists_mem_eval_ne_zero2 (j : ℤ) (G : ArithmeticCompatibleForms S.LimitAlgebraicClosure 1) (g : CoordDual G) : ∃ z ∈ S.Y j, eval (z ∘ .inr) G ≠ 0 := by
  obtain ⟨z, a, b⟩ := S.representativeOrZero j (fun n => S.specializePoly n G) (((S.specialize_ne_zero2 g.1).and (eventually_ge G.totalDegree)).mono fun n a =>
    ⟨a.1, _, a.2.trans (Nat.le_mul_of_pos_right _ (S.d n).one_le_degree2), S.specialize_isHomogeneous g.2 n⟩)
  exact ⟨z, a, fun e => ((S.eval_eq_zero_iff_eventually.1 e).and b).exists.elim fun n x => x.2 x.1⟩

theorem exists_limit_forms_of_eventually_le (j : ℤ) {b : ℕ} (h : ∀ᶠ n in hyperfilterNat, S.m n j ≤ b) : ∃ (m : ℕ) (ι : Fin 3 → ArithmeticCompatibleForms S.LimitAlgebraicClosure 1) (q : ArithmeticCompatibleForms S.LimitAlgebraicClosure 2),
    (m ≤ b ∧ pairConsistencyIndicator m ι q) ∧ (∀ᶠ n in hyperfilterNat, ∀ i, S.specializePoly n (ι i) = S.ι n j i) ∧
      ∀ᶠ n in hyperfilterNat, S.specializePoly n q = map (S.d n).σ ((S.d n).C.C (S.level2 n j)).q := by
  obtain ⟨m, hmSpec, hm⟩ := eventually_const_of_bounded h
  choose ι hι using fun i => S.exists_specialize_eq_map (fun n => ((S.d n).C.C (S.level2 n j)).ι i)
    (h.mono fun n a => (((S.d n).C.C _).hom.1 i).totalDegree_le.trans a)
  obtain ⟨q, hq⟩ := S.exists_specialize_eq_map (fun n => ((S.d n).C.C (S.level2 n j)).q)
    (h.mono fun n a => ((S.d n).C.C _).hom.2.totalDegree_le.trans a)
  replace hι : ∀ᶠ n in hyperfilterNat, ∀ i, S.specializePoly n (ι i) = S.ι n j i := eventually_all.2 hι
  refine ⟨m, ι, q, ⟨hmSpec, ⟨fun i => S.isHomogeneous_of_specialize ((hι.and hm).mono fun n a => ?_), S.isHomogeneous_of_specialize ((hq.and hm).mono fun n a => ?_)⟩,
    fun t z => by_contra fun t0 => ?_, prime_of_map_prime (algebraMap S.LimitAlgebraicClosure Q) (prime_iff_eventually.2 (hq.mono fun n a => ?_)), S.eq_iff_eventually_specialize.2 ?_⟩,
    hι, hq⟩
  · rw [a.1, ← a.2]; exact (S.prob n j).hom.1 i
  · rw [a.1, ← a.2]; exact (S.prob n j).hom.2
  · obtain ⟨n, a, c, d⟩ := ((S.eventually_specializeVec_ne_zero t0).and (hι.and (eventually_all.2 fun i => S.eval_eq_zero_iff_eventually.1 (z i)))).exists
    exact a ((S.prob n j).nz _ fun i => by rw [← c]; exact d i)
  · change Prime (S.specializePoly n q)
    rw [a]; exact (S.prob n j).prime
  · filter_upwards [hι, hq, S.specialize_bind ι q] with n a c d
    rw [d, _root_.funext a, c, (S.prob n j).on, specializePoly, map_zero, slice_zero2]

theorem squareInterp (j : ℤ) : ∃ (φ φ' : ArithmeticBackground.HomogeneousSelfMap S.LimitAlgebraicClosure 1) (r : S.LimitAlgebraicClosure), (∀ i, Support2 S.boundedLimitSubfield (φ'.F i)) ∧ (φ'.F = fun i => C r * φ.F i) ∧
    ∀ᶠ n in hyperfilterNat, ∀ i, S.specializePoly n (φ.F i) = map (S.d n).σ (((S.d n).C.φ (S.level2 n j)).F i) := by
  have st := (S.index_lt_three_J j).mono fun n => (S.d n).C.step _
  obtain ⟨e, -, he⟩ := eventually_const_of_bounded (st.mono fun n a => a.2.1)
  have e0 : 0 < e := (st.and he).exists.elim fun n a => a.2 ▸ Nat.pos_of_mul_pos_right
    (a.1.1 ▸ Nat.mul_pos (zero_lt_two.trans_le S.two) (S.prob n j).scaled_adjoint_product_nonneg)
  obtain ⟨φ, -, hφ⟩ := S.exists_limit_selfMap e0 he fun n => (S.d n).C.φ (S.level2 n j)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : HomogeneousSelfMap S.LimitAlgebraicClosure 1 φ.d, ψ.F = φ.F :=
    ⟨⟨φ.F, φ.hom, fun x h => by_contra fun x0 => φ.eval_ne_zero x0 (_root_.funext h)⟩, rfl⟩
  have g : GeneralPosition2 (2 * φ.d) ((· ∘ Sum.inr) '' S.Y j : Set (CoordSpace S.LimitAlgebraicClosure 1)) := generalPosition_iff.2 fun G m a _ c => by_contra fun z =>
    (S.exists_mem_eval_ne_zero2 j G (CoordDual.of_homogeneous_ne_zero a z).1).elim fun y w => w.2 (c _ ⟨y, w.1, rfl⟩)
  obtain ⟨f₁, r, hf1Spec, hr⟩ := ψ.exists_factor_of_surjective S.boundedLimitSubfield.subtype (X := {x | ∃ (c : S.LimitAlgebraicClosure) (y : CoordSpace S.boundedLimitSubfield 1),
      ψ.act2 (S.boundedLimitSubfield.subtype ∘ x) = c • S.boundedLimitSubfield.subtype ∘ y}) ((generalPosition_image_iff S.boundedLimitSubfield.subtype).1 (g.smul (by
    rintro _ ⟨z, hz, rfl⟩
    have k : ∀ᶠ n in hyperfilterNat, S.specializeVec n (z ∘ .inr) ≠ 0 ∧ algebraicTupleLogHeight (S.specializeVec n (z ∘ .inr)) ≤ (S.d n).τ ∧
        algebraicTupleLogHeight (S.specializeVec n fun i => eval (z ∘ .inr) (φ.F i)) ≤ (S.d n).τ := by
      filter_upwards [S.eventually_mem_curve_of_mem hz, S.index_lt_three_J j, st, S.height_embed_eq, S.eventually_specialize_eval hφ (z ∘ .inr)] with n ⟨x, a1, a2, _⟩ a3 hModLt4 hLt15 hGrowth10
      obtain ⟨c, c0, hc⟩ := hModLt4.2.2.1 x a1
      have lo := (S.d n).low _ a3.le x a1
      rw [hGrowth10, a2]
      refine ⟨fun w => lo.1 (_root_.funext fun i => (map_eq_zero _).1 (congrFun w i)), (hLt15 x).trans_le lo.2, ?_⟩
      exact ((congrArg algebraicTupleLogHeight (HomogeneousSelfMap.map_arithmeticAction _ (S.d n).σ x)).trans ((hLt15 _).trans (logHouse_smul _ c0).symm)).trans_le
        ((S.d n).low _ a3 _ hc).2
    obtain ⟨c, y, e1⟩ := S.exists_smul_bounded_of_eventually_height_le (k.mono fun _ a => a.2.1)
    obtain ⟨c', y', e2⟩ := S.exists_smul_bounded_of_eventually_height_le (k.mono fun _ a => a.2.2)
    have c0 : c ≠ 0 := fun w => (k.and (eventually_rep_zero (K := Qbar))).exists.elim fun n a => a.1.1 (by
      rw [e1, w, zero_smul]; exact _root_.funext fun _ => a.2)
    have hSubtypeComp : S.boundedLimitSubfield.subtype ∘ y = c⁻¹ • (z ∘ .inr) := by rw [e1, inv_smul_smul₀ c0]
    rw [← hψ] at e2
    exact ⟨c⁻¹, inv_ne_zero c0, y, ⟨c⁻¹ ^ φ.d * c', y', by rw [hSubtypeComp, HomogeneousSelfMap.arithmeticAction_smul_apply, mul_smul, ← e2]; rfl⟩, hSubtypeComp⟩))) fun _ h => h
  rw [hψ] at hr
  exact ⟨φ, ⟨fun i => C r * φ.F i, φ.d, φ.d_pos, fun i => (φ.hom i).C_mul r, fun y h => φ.hSolutions y fun i =>
    (mul_eq_zero.1 (by simpa only [map_mul, eval_C] using h i)).resolve_left hf1Spec⟩, r,
    fun i α => by change (C r * φ.F i).coeff α ∈ _; rw [← hr, coeff_map]; exact Subtype.mem _, rfl, hφ⟩

variable {S} {f : ArithmeticBackground.HomogeneousSelfMap S.LimitAlgebraicClosure 2} (hf : S.isLimitMap f)
include hf
theorem isLimitMap.exists_selfMap_pull_eq_C_mul_bind (j : ℕ) {ι ι' : Fin 3 → ArithmeticCompatibleForms S.LimitAlgebraicClosure 1} {m : ℕ} (hm : ∀ i, (ι' i).IsHomogeneous m)
    (h : ∀ᶠ n in hyperfilterNat, ∀ i, S.specializePoly n (ι i) = S.ι n j i) (h' : ∀ᶠ n in hyperfilterNat, ∀ i, S.specializePoly n (ι' i) = S.ι n (j + 1 : ℕ) i) :
    ∃ φ : ArithmeticBackground.HomogeneousSelfMap S.LimitAlgebraicClosure 1, (∀ i, Support2 S.boundedLimitSubfield (φ.F i)) ∧ ∃ c : S.LimitAlgebraicClosure, ∀ i, φ.pull (ι' i) = C c * bind₁ ι (f.F i) := by
  obtain ⟨φ, φ', r, a1, a2, a3⟩ := S.squareInterp j
  obtain ⟨c, hc⟩ := exists_eventually_choice ((S.index_lt_three_J j).mono fun n a => ((S.d n).C.step _ a).2.2.2)
  obtain ⟨γ, hγ⟩ := S.exists_limit_point fun n (_ : Unit) => c n
  refine ⟨φ', a1, r ^ m * γ (), fun i => ?_⟩
  have k : bind₁ φ.F (ι' i) = C (γ ()) * bind₁ ι (f.F i) := S.eq_iff_eventually_specialize.2 (by
    filter_upwards [h, h', a3, hc, hγ, hf.2, S.specialize_bind φ.F (ι' i), S.eventually_specialize_mul (C (γ ())) (bind₁ ι (f.F i)),
      S.specialize_C2 (τ := Fin (1 + 1)) (γ ()), S.specialize_bind ι (f.F i)] with n b1 b2 first_index_card_le_two_pow_T hMapEq59 hSigmaEq15 hEqB2 hFiniteSum2 hEqC hEqD hPowLeIterate
    have := congrArg (map (S.d n).σ) (hMapEq59 i)
    rw [map_mul, map_bind₁, map_bind₁, map_C] at this
    rw [hFiniteSum2, hEqC, hEqD, hPowLeIterate, _root_.funext b1, b2, _root_.funext first_index_card_le_two_pow_T, hEqB2, show germRep (γ () : Q) n = (S.d n).σ (c n) from congrFun hSigmaEq15 (),
      DescentSequence.ι, show S.level2 n (j + 1 : ℕ) = S.level2 n j + 1 by rw [index_natCast, index_natCast, add_assoc]]
    exact this)
  rw [ArithmeticBackground.HomogeneousSelfMap.pull, a2, map_mul, map_pow, mul_assoc, ← k]
  exact ArithmeticBackground.aeval_smul_of_is_homogeneous (hm i) (C r) φ.F
theorem isLimitMap.reductionDefect {l : ℕ} {Z : Finset (ArithmeticCompatibleForms S.LimitAlgebraicClosure 2)} (hLPos17 : 0 < l) (ne : Z.Nonempty) (hDual13 : ∀ G ∈ Z, CoordDual G)
    (inv : ∀ y, (∀ G ∈ Z, eval y G = 0) ↔ ∀ G ∈ Z, eval ((f.pow l).map_mem2 y) G = 0) : ∀ᶠ n in hyperfilterNat, ∀ x,
      (∀ G ∈ Z, eval x (S.specializePoly n G) = 0) → IsExceptional (S.d n).f (S.d n).σ n x := by
  classical
  obtain ⟨G₀, hG0Mem⟩ := ne
  obtain ⟨H, h1, h2⟩ : ∃ H, CoordDual H ∧ ∀ r ∈ Finset.range l, (f.pow r).pull G₀ ∣ H :=
    ⟨_, Finset.prod_induction (fun r => (f.pow r).pull G₀) CoordDual (fun _ _ => CoordDual.mul)
      (CoordDual.of_homogeneous_ne_zero (isHomogeneous_one _ _) one_ne_zero).1 fun r _ => ((f.pow r).pull_form_and_total_degree (hDual13 _ hG0Mem)).1,
      fun r => Finset.dvd_prod_of_mem _⟩
  have ap : ∀ (y : Fin 3 → S.LimitAlgebraicClosure) G, eval y ((f.pow l).pull G) = eval ((f.pow l).map_mem2 y) G := fun y G => (f.pow l).aeval_pull y G
  filter_upwards [S.specialize_ne_zero2 h1.1, eventually_ge H.totalDegree, (eventually_all_finset Z).2 fun G _ => hf.pull l G,
    (eventually_all_finset _).2 fun r (_ : r ∈ Finset.range l) => hf.pull r G₀,
    (eventually_all_finset _).2 fun r s => dvd_iff_eventually.1 (_root_.map_dvd (map (algebraMap S.LimitAlgebraicClosure Q)) (h2 r s)),
    (eventually_all_finset Z).2 fun G s => S.dropUnit (Z := Z) (A := (f.pow l).pull G) fun y h => (ap y G).trans ((inv y).1 h G s),
    (eventually_all_finset Z).2 fun G s => S.dropUnit (Z := Z.image (f.pow l).pull) (A := G) fun y h =>
      (inv y).2 (fun G' s' => (ap y G').symm.trans (h _ (Finset.mem_image_of_mem _ s'))) G s] with n b1 b2 first_index_card_le_two_pow_T hMapEq59 hSigmaEq15 hEqB2 hFiniteSum2 x hx g
  refine g ⟨_, _, b1, S.specialize_isHomogeneous h1.2 n, b2, fun y ⟨_, a, b, c, e⟩ nz => nz ?_⟩
  obtain ⟨r, r1, r2⟩ := exists_small_iterate_mem (Z := fun y => ∀ G ∈ Z, eval y (S.specializePoly n G) = 0) hLPos17
    (fun y => ⟨fun h G s => (first_index_card_le_two_pow_T G s y).symm.trans (hEqB2 G s y h), fun h G s => hFiniteSum2 G s y
      (Finset.forall_mem_image.2 fun G' s' => (first_index_card_le_two_pow_T G' s' y).trans (h G' s'))⟩)
    (fun c y h G s => by rw [eval_smul_of_isHomogeneous2 (S.specialize_isHomogeneous (hDual13 G s).2 n), h G s, mul_zero])
    (fun c y => ⟨c ^ δ, _root_.funext fun i => by
      have := eval_smul_of_isHomogeneous2 (((S.d n).f.hom i).map (S.d n).σ) c y
      rw [eval_map, eval_map] at this
      exact this⟩) hx e
  exact zero_dvd_iff.1 (((hMapEq59 r (Finset.mem_range.2 r1) y).trans (r2 _ hG0Mem)).symm.dvd.trans
    (_root_.map_dvd (eval y) (hSigmaEq15 r (Finset.mem_range.2 r1))))
theorem isLimitMap.one2 (j : ℤ) {ι : Fin 3 → ArithmeticCompatibleForms S.LimitAlgebraicClosure 1} (h : ∀ᶠ n in hyperfilterNat, ∀ i, S.specializePoly n (ι i) = S.ι n j i) : One f ι := by
  intro l Z hLPos17 ne hDual13 inv t t' t0 z
  rcases eq_or_ne t' 0 with rfl | t1
  · exact ⟨0, (zero_smul _ _).symm⟩
  have k : ∀ t : Fin 2 → S.LimitAlgebraicClosure, (∀ G ∈ Z, eval (fun i => eval t (ι i)) G = 0) → ∀ᶠ n in hyperfilterNat,
      IsExceptional (S.d n).f (S.d n).σ n (((S.d n).C.C (S.level2 n j)).point2 (S.specializeVec n t)) := fun t z => by
    filter_upwards [hf.reductionDefect hLPos17 ne hDual13 inv, S.eventually_specialize_eval h t, (eventually_all_finset Z).2 fun G s => S.eval_eq_zero_iff_eventually.1 (z G s)] with n a b c
    rw [b] at c
    rw [← S.pointToModel_eq_curve]
    exact a _ c
  refine S.exists_smul_of_eventually_smul t0 ?_
  filter_upwards [S.index_lt_three_J j, S.eventually_specializeVec_ne_zero t0, S.eventually_specializeVec_ne_zero t1, k t fun G s => (z G s).1, k t' fun G s => (z G s).2] with n a b c d e
  exact (S.d n).C.one _ a.le _ _ b c d e
end DescentSequence

theorem dense_or_steps_from_rigidity : DenseOrStepsFromRigidity := fun ratio_mem_adjoin fx δ S f hf => by
  refine ⟨S.denseSpecializations_zero ratio_mem_adjoin, fun u => ?_⟩
  obtain ⟨b, hb⟩ := not_forall.1 (mt tendsto_atTop.2 u)
  choose m ι q a1 a2 a3 using fun j : ℕ => S.exists_limit_forms_of_eventually_le j (b := δ * b) (((S.joinShiftedUnit j).and (eventually_not_of_not hb)).mono fun n a => by
    have := (not_le.1 a.2).le
    rw [DescentSequence.m, show S.level2 n 0 = S.j₀ n from S.index_natCast n 0] at this
    rw [DescentSequence.m, S.index_natCast]
    exact a.1.2.2.trans (Nat.mul_le_mul_left _ this))
  choose φ b1 b2 using fun j => hf.exists_selfMap_pull_eq_C_mul_bind j (a1 (j + 1)).2.hom.1 (a2 j) (a2 (j + 1))
  refine ⟨δ * b, m, ι, q, φ, ⟨a1, fun j => (b2 j).imp fun c e i => (e i).trans
    (congrArg (fun A => C c * bind₁ (ι j) A) (map_id _).symm)⟩, b1, fun i j d => ?_, fun j => hf.one2 j (a2 j),
    fun j => ⟨fun z hz => S.eq_of_eventually_specialize ?_, S.exists_mem_eval_ne_zero2 j⟩, fun j => fx δ S f hf j⟩
  · obtain ⟨n, c1, ⟨c2, hFiniteBranch⟩, hSlotLabels, hWidthFactor⟩ := ((dvd_iff_eventually.1 (_root_.map_dvd (map (algebraMap S.LimitAlgebraicClosure Q)) d)).and
      (((a3 i).and (a3 j)).and ((S.index_lt_three_J i).and (S.index_lt_three_J j)))).exists
    have := (S.d n).C.ne _ hSlotLabels.le _ hWidthFactor.le (dvd_of_map_dvd2 (S.d n).σ (by rw [← c2, ← hFiniteBranch]; exact c1))
    rw [S.index_natCast, S.index_natCast] at this
    omega
  · filter_upwards [S.eventually_mem_curve_of_mem hz, S.eventually_specialize_eval (a2 j) (z ∘ .inr)] with n ⟨_, _, _, x⟩ y using x.trans y.symm

end
end SupplementaryConditions.TraceForms
