/- Reading edition
Proves that scaling by a unit close to one preserves reduction equivalence, that
equivalence transports along transition elements, and that conjugation respects congruence
subgroups under intertwining.
-/

import P.PureShimura.C.CommutingEndomorphismsAndReductions
import P.PureShimura.C.CongruenceReductionSeparation

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.isBoundedMeasurable2
open PureShimura2.LinearGroup hiding k
open Matrix PureShimura2.L PureShimura2.LinearGroup.SubmoduleModel PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel PureShimura2.AsympMonotone.T PureShimura2.ModPFrobenius
open PureShimura2.normProduct (IsBoundedIsogeny translateWitt coprimeLevelSet Place2 inSomeLocalChart LocalAlgebraicChart SubFamily ShiftChainCondition SubFamilyIsogenyCompatible)
variable {T : AuxiliaryBounds} {D D' E : Datum2} {o : TorsionExponents T D} {m m' : T.termModel} {x x' : T.X} {g : T.G} {V : ValuationSubring ℂ} {A A' : Subgroup T.G} {d M p : ℕ}

theorem equiv_unit_smul_of_close_one (a : m.CoordinateFamily V x) {t : ℂˣ} (u : V.valuation (t.1 - 1) < 1) : m.sameValueAt V A (t • x) x := ⟨a.eq_one_of_unit (exists_unit_term V u), a, fun f b => by
  have k : ∀ j : ℕ, V.valuation (t.1 ^ j - 1) < 1 := fun j => by
    induction j with
    | zero => simp
    | succ j i => rw [pow_succ]; exact mul_near_one V i u
  have e := torusCoaction_eval f x 1
  rw [one_smul] at e
  rw [← e, ← torusCoaction_eval, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
  rw [← mul_sub, map_mul, Units.val_one, one_pow]
  exact mul_lt_one_of_nonneg_of_lt_one_right ((V.valuation_le_one_iff _).2 (ev_mem a.1 (coeff_torusConjugate_mem_B b j))) zero_le (k j)⟩
theorem sameValue_smul_of_scalar (le : A ≤ m.Γ) (a : g ∈ m.Γ) {s s' : ℂˣ} (c : m.sameValueAt V A (s • g • x) (s' • x)) : m.sameValueAt V A (g • s' • x) (s' • x) := by
  rw [show s • g • x = (s * s'⁻¹) • g • s' • x by rw [T.stabilizer_proj_eq_of_cond_indep, mul_smul, inv_smul_smul]] at c
  obtain ⟨_, k, u⟩ := (membership_iff.1 c.2.1).2
  obtain ⟨i, r⟩ := support_nonempty4 k
  have e := c.2.2 _ (m.A_top_le_B le (m.z_mem2 V i))
  rw [ev_smul_z (s * s'⁻¹), ev_smul_of_mem a, ← sub_one_mul, map_mul, u i r, mul_one] at e
  exact ⟨c.2.1.smul a, c.2.1, fun f b => by
    simpa only [sub_sub_sub_cancel_left] using Valuation.map_sub_lt _ (c.2.2 f b) ((equiv_unit_smul_of_close_one (c.2.1.smul a) e).2.2 f b)⟩
theorem equiv_translate_of_transition (i : m.EquivariantBasisChanges V m' g) (powAct : ∀ a ∈ A, g * a * g⁻¹ ∈ A') (c : m.sameValueAt V A x x') : m'.sameValueAt V A' (g • x) (g • x') :=
  ⟨(i.2 x).2 c.1, (i.2 x').2 c.2.1, fun f b => by
    have := c.2.2 (T.ρ g⁻¹ f) (m.mem_integral_iff.2 ⟨fun a r => by
      rw [← rho_mul_apply, show a * g⁻¹ = g⁻¹ * (g * a * g⁻¹) by group, rho_mul_apply, (m'.mem_integral_iff.1 b).1 _ (powAct a r)], (m.mem_integral_iff.1 ((i.1 _).1 (by
        rw [rho_rho_inv]; exact m'.mem_integral_iff.2 ⟨fun t r => by simp [Subgroup.mem_bot.1 r], (m'.mem_integral_iff.1 b).2⟩))).2⟩)
    rwa [ev_rho, ev_rho, inv_inv] at this⟩
theorem exists_conjugate_congruence {α : weights5 D'.n D.n ℚ} {γ : IntGL D.n} (h : IsBoundedIsogeny D D' d α) (a : γ ∈ D.level2 (M * d ^ 2)) :
    ∃ γ' ∈ D'.level2 M, α * queryKey γ.1 = queryKey γ'.1 * α := by
  obtain ⟨β, k, hBetaCondition, hKSpec⟩ := exists_inverse_denomIso h
  obtain ⟨A, eA⟩ := exists_integral_scaled h
  obtain ⟨B, eB⟩ := exists_integral_scaled k
  choose Z hDataZ using congr_one_of_mem_congruence a
  have e0 : queryKey γ.1 = 1 + ((M : ℚ) * d ^ 2) • queryKey (of Z) := Matrix.ext fun i j => by
    have := congrArg (Int.cast : ℤ → ℚ) (hDataZ i j)
    by_cases c : i = j <;> simp [c, one_apply] at this ⊢ <;> linear_combination this
  have e : queryKey (1 + (M : ℤ) • (A * (of Z * B))) = α * (queryKey γ.1 * β) := by
    rw [cast_add4, intCast_matrix_one2, intCast_matrix_smul, Int.cast_natCast, intMatrixToRat_mul, intMatrixToRat_mul, eA, eB, e0]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, hKSpec, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]
  obtain ⟨γ', b, c⟩ := mem_congruenceSubgroup_of (M := M) (e ▸ equivariantBasisChange_of_height (isogeny_trans (isogeny_trans k (exists_denomIso_of_mem_congruence a).choose_spec).choose_spec h).choose_spec)
    fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl
  exact ⟨γ', b, by rw [c, e, Matrix.mul_assoc, Matrix.mul_assoc, hBetaCondition, Matrix.mul_one]⟩
theorem conj_mem_of_intertwine {α : weights5 D'.n D.n ℚ} {β : weights5 E.n D.n ℚ} {δ : weights5 E.n D'.n ℚ} (h : β * o.mat g = δ * α) (k : IsBoundedIsogeny D' E d δ)
    (l : GradingRep o α (M * d ^ 2) A) (l' : GradingRep o β M A') : ∀ a ∈ A, g * a * g⁻¹ ∈ A' := fun a r => by
  obtain ⟨γ, b, e⟩ := (l a).1 r
  obtain ⟨γ', b', e'⟩ := exists_conjugate_congruence k b
  refine (l' _).2 ⟨γ', b', ?_⟩
  rw [map_mul, map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.mul_assoc δ, e, ← Matrix.mul_assoc δ, e', Matrix.mul_assoc _ δ,
    ← h, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
theorem of_algebraic_integer_galois (c2 : F.hTwoLeC) : LevelThreeActsFreely := fun _ _ a _ b => scaleFactor5.ChartAssembly.linear_combination_not_torsion c2 a b

theorem main_theorem_holds : MainStatement5 := by
  classical
  intro hIdealUnit hIdealCondition ignoreExtra hAuxCondition sg fr ta bv h2 monoElt b2 weightedMonomial pathValue hLinearIndep dl S D D'
  have hChartTransfer : ∀ D D' : Datum2, ForAlmostAllPrimes fun p V => ∀ h d α y, IsBoundedIsogeny D D' d α → HasBoundedAnnihilatingPolynomial (S.C D) y → inSomeLocalChart (p := p) ⟨V, h⟩ (S.C D) y →
      inSomeLocalChart (p := p) ⟨V, h⟩ (S.C D') (translateWitt α y) := fun D D' => by
    obtain ⟨Q, q, k⟩ := dl D' (S.C D')
    refine large_primes_mono_imp (large_primes_and_max (hLinearIndep D (S.C D)) (large_primes_and_max k (large_primes_valid_act D.n q))) fun p V _ _ ⟨a, b, c⟩ h d α y e al it => ?_
    obtain ⟨s, u⟩ := a h y al it
    have hThreeMulDSqPos := Nat.mul_pos three_pos (pow_pos e.1 2)
    refine b h (insert ((S.C D').ζ 3) (s ∪ thetaQuotientSet (S.C D) (3 * d ^ 2) y)) _ (uniformResidues_translate hIdealUnit weightedMonomial e q (Finset.mem_insert_self _ _)
      (mono32 (fun a t => by simp [t]) (u Q c)) fun σ w f n _ => ?_)
    obtain ⟨w', n', c'⟩ := exists_trivial_action_of_fixed_theta hIdealUnit hThreeMulDSqPos (Dvd.intro _ rfl) al fun a t => f a (by simp [t])
    exact sameValueAt_trans (congr_of_compatible ignoreExtra n' n hThreeMulDSqPos) c'
  have lv : ∀ {T D D' o α C m}, (∃ d, IsBoundedIsogeny D D' d α) → Is (T := T) (D := D) (D' := D') o α C 3 m → ∀ {p} (v : Place2 p) {N}, TaggedIndex m v.V p →
      N ∈ coprimeLevelSet D'.n p → 3 ∣ N → ∃ A, GradingRep o α N A ∧ m.logT A ∧ m.EtaleIdentityChart v.V A ∧ ∀ x x', SubFamily v C N 0 (point2 o α x) (point2 o α x') ↔
        ∃ s s' : ℂˣ, m.sameValueAt v.V A (s • x) (s' • x') := fun h is p v N hRelation3 al t =>
    let ⟨A, a, b, c⟩ := (monoElt _ _ _ _ _ _ _ h is).2.2.2.2 N al.1 t
    have e := ta _ _ _ _ hRelation3 A b (c p hRelation3.1 al)
    ⟨A, a, b, e, b2 _ _ _ _ _ _ _ h is p v N A hRelation3 al.1 t a e⟩
  have t1 : ForAlmostAllPrimes fun p V => ∀ h, ∀ M ∈ coprimeLevelSet D.n p, ShiftChainCondition (p := p) ⟨V, h⟩ (S.C D) (3 * M) 0 := by
    obtain ⟨T, o, m, is⟩ := expTower hAuxCondition (S.C D)
    obtain ⟨c1, -, hIdentitySpec, -⟩ := monoElt T D D o 1 _ m (hkBound5 D) is
    refine large_primes_mono_imp (large_primes_and_max (sg T m o.can.1) (large_primes_valid_act D.n three_pos)) fun p V _ _ ⟨hRelation3, a3⟩ h M al y y' sp => ?_
    obtain ⟨x, rfl, -⟩ := c1 y sp.choose_spec.1.1
    obtain ⟨x', rfl, -⟩ := c1 y' sp.choose_spec.2.1.1
    obtain ⟨A₀, l₀, -, -, k₀⟩ := lv (hkBound5 D) is ⟨V, h⟩ hRelation3 a3 dvd_rfl
    obtain rfl : A₀ = m.Γ := Subgroup.ext fun g => (l₀ g).trans (is.level2 g).symm
    obtain ⟨A, l, n, intervalProjection2, k⟩ := lv (hkBound5 D) is ⟨V, h⟩ hRelation3 (bounded_mul6 a3 al) (Dvd.intro _ rfl)
    refine ⟨?_, fun γ a sp => ⟨?_, fun z i _ j => ⟨∑ r, normProduct.ratMatrixToComplex (queryKey γ.1 - 1) j r * z r, sum_mem fun r _ => mul_mem ?_ (i r), by
      rw [pow_zero, one_mul]; rfl⟩⟩⟩
    · obtain ⟨s, s', c⟩ := (k₀ x x').1 sp
      obtain ⟨g, a, c⟩ := (fr T m V p hRelation3 A).2 n _ _ c
      obtain ⟨γ, b, e⟩ := (is.level2 g).1 a
      exact ⟨γ, b, pointToModel_smul e x ▸ (k _ _).2 ⟨s, s', T.stabilizer_proj_eq_of_cond_indep g s x ▸ c⟩⟩
    · obtain ⟨g, e⟩ := hIdentitySpec _ _ (exists_denomIso_of_mem_congruence a).choose_spec
      have b := (is.level2 g).2 ⟨γ, a, e⟩
      obtain ⟨s, s', c⟩ := (k (g • x) x).1 ((pointToModel_smul e x).symm ▸ sp)
      exact gradingRep_of_identity_isogeny l e ((fr T m V p hRelation3 A).1 n.op n.le intervalProjection2 g b _ (sameValue_smul_of_scalar n.le b c))
    · by_cases c : j = r <;> simp [c, one_apply, sub_mem]
  have t2 : ForAlmostAllPrimes fun p V => ∀ h, ∀ y ∈ D.X, D.sd y = 0 → inSomeLocalChart (p := p) ⟨V, h⟩ (S.C D) y := by
    obtain ⟨Q, q, k⟩ := dl D (S.C D)
    exact large_primes_mono_imp (large_primes_and_max k (large_primes_valid_act D.n q)) fun p V hp _ ⟨a, b⟩ h y i z =>
      let ⟨s, u⟩ := pathValue D (S.C D) y p ⟨V, h⟩ (((hIdealCondition D).2.1 y i).2 z) hp; a h s y (u Q b)
  have hMapPreserves : ForAlmostAllPrimes fun p V => ∀ h d α, IsBoundedIsogeny D D' d α → (∀ y, inSomeLocalChart (p := p) ⟨V, h⟩ (S.C D) y → inSomeLocalChart (p := p) ⟨V, h⟩ (S.C D') (translateWitt α y)) ∧
      ∀ M ∈ coprimeLevelSet D.n p, d ∈ coprimeLevelSet D.n p → ∀ y y', SubFamily (p := p) ⟨V, h⟩ (S.C D) (3 * M * d ^ 2) 0 y y' →
        SubFamily (p := p) ⟨V, h⟩ (S.C D') (3 * M) 0 (translateWitt α y) (translateWitt α y') := by
    by_cases ex : ∃ α d, IsBoundedIsogeny D D' d α
    swap
    · exact large_primes_of_forall fun _ _ _ d α k => absurd ⟨α, d, k⟩ ex
    obtain ⟨α₀, h₀⟩ := ex
    let P : Fin 2 → Σ E : Datum2, weights5 E.n D.n ℚ := ![⟨D, 1⟩, ⟨D', α₀⟩]
    obtain ⟨T, o, k⟩ := hAuxCondition D 2 (fun i => (P i).1) (fun i => S.C _) (fun i => (P i).2) (fun _ => 3) two_pos
      (Fin.forall_fin_two.2 ⟨⟨hkBound5 D, three_pos, dvd_rfl⟩, h₀, three_pos, dvd_rfl⟩)
    obtain ⟨m, is⟩ : ∃ m, Is o 1 (S.C D) 3 m := k 0
    obtain ⟨m', is'⟩ : ∃ m, Is o α₀ (S.C D') 3 m := k 1
    clear k P
    obtain ⟨c1, c2, -⟩ := monoElt T D D o 1 _ m (hkBound5 D) is
    obtain ⟨-, hAlphaSpec, -⟩ := monoElt T D D' o α₀ _ m' h₀ is'
    refine large_primes_mono_imp (large_primes_and_max (large_primes_and_max (sg T m o.can.1) (sg T m' o.can.1)) (large_primes_and_max (large_primes_and_max (hChartTransfer D D') (hChartTransfer D' D)) (large_primes_valid_act D.n three_pos)))
      fun p V _ _ ⟨⟨hRelation3, hTargetCondition⟩, ⟨f, f'⟩, a3⟩ h d α k => ?_
    obtain ⟨β₀, k₀, -, j₀⟩ := exists_inverse_denomIso h₀.choose_spec
    obtain ⟨β, k', j, -⟩ := exists_inverse_denomIso k
    obtain ⟨g, e⟩ := (o.inj.2 _).2 (isogeny_trans k k₀)
    have e1 : α₀ * o.mat g = α * (1 : SquareMatrix D.n ℚ) := by rw [e, ← Matrix.mul_assoc, j₀, Matrix.one_mul, Matrix.mul_one]
    have e2 : (1 : SquareMatrix D.n ℚ) * o.mat g⁻¹ = β * α₀ := by
      rw [← j, ← Matrix.mul_one α, ← e1, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
    have w := (bv T m m' V p g hRelation3 fun x r a => ((hAlphaSpec _).2.2.2 p ⟨V, h⟩).2 ((pointToModel_smul_of_intertwine e1 x).symm ▸ f h d α _ k ((c2 x).2.1 r)
      (((c2 x).2.2.2 p ⟨V, h⟩).1 ⟨1, (one_smul ℂˣ x).symm ▸ a⟩))).1
    have w' := (bv T m' m V p g⁻¹ hTargetCondition fun x r a => ((c2 _).2.2.2 p ⟨V, h⟩).2 ((pointToModel_smul_of_intertwine e2 x).symm ▸ f' h d β _ k' ((hAlphaSpec x).2.1 r)
      (((hAlphaSpec x).2.2.2 p ⟨V, h⟩).1 ⟨1, (one_smul ℂˣ x).symm ▸ a⟩))).1
    have q : ∀ x, (∃ s : ℂˣ, m.CoordinateFamily V (s • x)) ↔ ∃ s : ℂˣ, m'.CoordinateFamily V (s • g • x) := fun x =>
      ⟨fun ⟨s, a⟩ => let ⟨t, b⟩ := w _ a; ⟨t * s, by rwa [mul_smul, ← T.stabilizer_proj_eq_of_cond_indep g s]⟩,
        fun ⟨s, a⟩ => let ⟨t, b⟩ := w' _ a; ⟨t * s, by rwa [T.stabilizer_proj_eq_of_cond_indep, inv_smul_smul, ← mul_smul] at b⟩⟩
    refine ⟨fun y it => ?_, fun M al ad y y' sp => ?_⟩
    · obtain ⟨x, rfl, -⟩ := c1 y it.choose_spec.1
      exact pointToModel_smul_of_intertwine e1 x ▸ ((hAlphaSpec _).2.2.2 p ⟨V, h⟩).1 ((q x).1 (((c2 x).2.2.2 p ⟨V, h⟩).2 it))
    obtain ⟨x, rfl, -⟩ := c1 y sp.choose_spec.1.1
    obtain ⟨x', rfl, -⟩ := c1 y' sp.choose_spec.2.1.1
    have n := (equivariantBasisChange_of_height k).2.1
    obtain ⟨A, l, n1, intervalProjection2, hLevelASpec⟩ := lv (hkBound5 D) is ⟨V, h⟩ hRelation3 (bounded_mul6 (bounded_mul6 a3 al) (pow_mem6 ad 2)) ((Dvd.intro _ rfl).mul_right _)
    obtain ⟨A', l', hLevelAuxCondition, -, hLevelAuxSpec⟩ := lv h₀ is' ⟨V, h⟩ hTargetCondition (n ▸ bounded_mul6 a3 al) (Dvd.intro _ rfl)
    obtain ⟨B, l'', hLevelBCondition, et', -⟩ := lv h₀ is' ⟨V, h⟩ hTargetCondition (n ▸ bounded_mul6 a3 (pow_mem6 ad 2)) (Dvd.intro _ rfl)
    obtain ⟨s, s', c⟩ := (hLevelASpec x x').1 sp
    rw [← pointToModel_smul_of_intertwine e1, ← pointToModel_smul_of_intertwine e1]
    refine (hLevelAuxSpec _ _).2 ⟨s, s', ?_⟩
    rw [← T.stabilizer_proj_eq_of_cond_indep, ← T.stabilizer_proj_eq_of_cond_indep]
    exact equiv_translate_of_transition (h2 T m m' V p g A B o.can.1 hRelation3 hTargetCondition n1.le hLevelBCondition.le intervalProjection2 et' (fun a r => hLevelAuxCondition.le (conj_mem_of_intertwine e1 k l l' a r))
      (by simpa only [inv_inv] using conj_mem_of_intertwine e2 k' l'' is.level2) q) (conj_mem_of_intertwine e1 k l l') c
  obtain ⟨N, a, b⟩ := large_primes_and_max t1 (large_primes_and_max t2 hMapPreserves)
  refine ⟨N, a, fun p hp n v => ?_⟩
  obtain ⟨hLevelCondition, b2, hMapCompat⟩ := b p hp n v.V v.lt
  exact ⟨fun M al => ⟨hLevelCondition v.lt M al, fun d ad α y y' k => (hMapCompat v.lt d α k).2 M al ad y y'⟩, fun d α y k => (hMapCompat v.lt d α k).1 y, b2 v.lt⟩

end PureShimura2.isBoundedMeasurable2
