/- Reading edition
Under a Galois transitivity hypothesis, shows elements fixed by all automorphisms over a
countable field lie in it, builds finite Galois extensions from finite quotients, and
proves generated fields are countable.
-/

import P.PureShimura.M.ModelValuationInterfaceStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.firstRadius
open Module
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (AlgNumbers)
open W (survives)

theorem eq_of_trace_bound (a2 : Siegel2.F.GaloisTransitivity) {E : Subfield ℂ} (cn : Countable E) {c : ℂ} (a : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) → σ c = c) : c ∈ E := by
  have al : IsAlgebraic E c := (a2 E cn).2.1 c ((Set.countable_singleton c).mono (by rintro _ ⟨σ, h, rfl⟩; exact a σ h))
  have k : ∀ b : Bool, IsAlgebraic E (cond b c 1) := fun b => by cases b; exacts [isAlgebraic_one, al]
  obtain ⟨d, σ, s1, -, ⟨L, fd, l1, hLCondition⟩, s2⟩ := (a2 E cn).2.2 Bool (fun b => cond b c 1) (fun z => one_ne_zero (congrFun z false))
    fun c₀ c => by rw [div_eq_mul_inv]; exact (k c).mul (k c₀).inv
  have hd : d ≤ 1 := Fin.subsingleton_iff_le_one.1 ⟨fun i i' => s2 i i' ⟨1, one_ne_zero, funext fun b => by
    cases b <;> simp [a _ (s1 _)]⟩⟩
  have m := hLCondition false true
  rw [IntermediateField.finrank_eq_one_iff.1 (le_antisymm (l1.trans hd) finrank_pos), IntermediateField.mem_bot] at m
  obtain ⟨y, hy⟩ := m
  rw [← hy.trans (div_one c)]
  exact y.2
theorem exists_root3 (a2 : Siegel2.F.GaloisTransitivity) {k : Subfield ℂ} (cn : Countable k) {H : Type} [Group H] [Finite H] (ρ : (ℂ ≃ₐ[k] ℂ) →* H) :
    ∃ E : IntermediateField k ℂ, FiniteDimensional k E ∧ IsGalois k E ∧ finrank k E ∣ Nat.card H ∧
      ∀ x, (∀ σ, ρ σ = 1 → σ x = x) → x ∈ E := by
  obtain ⟨E, hE⟩ : ∃ E : IntermediateField k ℂ, ∀ x, x ∈ E ↔ ∀ σ, ρ σ = 1 → σ x = x :=
    ⟨IntermediateField.fixedField ρ.ker, IntermediateField.mem_fixedField_iff _⟩
  have st : ∀ (σ : ℂ ≃ₐ[k] ℂ) (x : E), σ x ∈ E := fun σ x => (hE _).2 fun τ h =>
    (σ.apply_symm_apply _).symm.trans (congrArg σ ((hE _).1 x.2 (σ⁻¹ * τ * σ) (by rw [map_mul, map_mul, h, mul_one, map_inv, inv_mul_cancel])))
  let r₀ : (ℂ ≃ₐ[k] ℂ) →* (E →ₐ[k] E) := ⟨⟨fun σ => (σ.toAlgHom.comp E.val).codRestrict E.toSubalgebra (st σ), AlgHom.ext fun _ => rfl⟩,
    fun _ _ => AlgHom.ext fun _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : (ℂ ≃ₐ[k] ℂ) →* (E ≃ₐ[k] E), ∀ σ x, (r σ x : ℂ) = σ x :=
    ⟨(AlgEquiv.algHomUnitsEquiv k E).toMonoidHom.comp r₀.toHomUnits, fun _ _ => rfl⟩
  have hRangeCardDvd : Nat.card r.range ∣ Nat.card H := by
    rw [← Subgroup.index_ker]
    exact (Subgroup.index_dvd_of_le (H := ρ.ker) fun σ h => AlgEquiv.ext fun x => Subtype.ext ((hr σ x).trans ((hE _).1 x.2 σ h))).trans
      ((Subgroup.index_ker ρ).dvd.trans (Subgroup.card_subgroup_dvd_card _))
  have : Finite r.range := Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero Nat.card_pos.ne' hRangeCardDvd)
  have := Fintype.ofFinite r.range
  have b : IntermediateField.fixedField r.range = ⊥ := eq_bot_iff.2 fun x h => IntermediateField.mem_bot.2 ⟨⟨x, eq_of_trace_bound a2 cn fun σ s =>
    (hr (AlgEquiv.ofRingEquiv (f := σ) fun y => s y y.2) x).symm.trans (congrArg Subtype.val
      ((IntermediateField.mem_fixedField_iff _ _).1 h _ ⟨_, rfl⟩))⟩, rfl⟩
  have f : finrank (IntermediateField.fixedField r.range) E = Fintype.card r.range := FixedPoints.finrank_eq_card r.range E
  rw [b, IntermediateField.finrank_bot', ← Nat.card_eq_fintype_card] at f
  have fd : FiniteDimensional k E := Module.finite_of_finrank_pos (f ▸ Nat.card_pos)
  exact ⟨E, fd, IsGalois.of_fixedField_eq_bot k E (eq_bot_iff.2 fun x h => b.le fun g => h ⟨g, trivial⟩), f ▸ hRangeCardDvd, fun x => (hE x).2⟩
theorem algebraicNumbers_countable4 : (AlgNumbers : Set ℂ).Countable := (Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h
theorem countable_generated_field {κ : Type} [Finite κ] (x : κ → ℂ) : Countable (survives x) := by
  rw [survives, ← Subfield.closure_eq AlgNumbers, ← Subfield.closure_union]
  exact Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le (Cardinal.le_aleph0_iff_set_countable.2
    (algebraicNumbers_countable4.union (Set.countable_range _))) le_rfl))
theorem proportional_of_cross_mul_eq {κ : Type} {a b : κ → ℂ} (a0 : a ≠ 0) (hbNe3 : b ≠ 0) (h : ∀ i l, a i * b l = a l * b i) : NonzeroScalarProportional a b := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 a0
  have e : b = (b i / a i) • a := funext fun l => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n, mul_comm, h, mul_comm]
  exact ⟨_, fun z => hbNe3 (by rw [e, z, zero_smul]), e⟩
theorem units_finite_and_card_le (n : ℕ) {L : ℕ} [NeZero L] : Finite (SquareMatrix n (ZMod L))ˣ ∧ Nat.card (SquareMatrix n (ZMod L))ˣ ≤ L ^ n ^ 2 := by
  have : Finite (SquareMatrix n (ZMod L)) := inferInstanceAs (Finite (Fin n → Fin n → ZMod L))
  refine ⟨inferInstance, (Nat.card_le_card_of_injective _ Units.val_injective).trans_eq ?_⟩
  show Nat.card (Fin n → Fin n → ZMod L) = _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_mul, sq]

end PureShimura2.ModelValuationsAndHeights.firstRadius
