import AbcConjecture.NumberFields.AllDegrees.ScalarExtension

open AbcFoundations
open scoped ENNReal

namespace AbcNumberFields.DegreeFree

private theorem amplify_selection₂ {ι κ : Type} (n : Type) [DecidableEq n] (f : κ → ι) :
    amplify n (sel ℤ f) = sel ℤ (Prod.map f id : κ × n → ι × n) := by
  classical
  ext k i
  obtain ⟨k, j⟩ := k
  obtain ⟨i, j'⟩ := i
  by_cases hj : j = j' <;> by_cases hi : i = f k <;> simp [amplify, sel, Prod.ext_iff, hj, hi, eq_comm]

private theorem comap_amplify_inf {M : PP ℤ} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n]
    [DecidableEq n] (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) :
    X.comap (amplify n (sel ℤ Sum.inl)) ⊓ Y.comap (amplify n (sel ℤ Sum.inr)) =
      (X.oplus Y).map (sel ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [amplify_selection₂, amplify_selection₂]
  ext y
  simp only [PP.Sub.coe_inf, Submodule.mem_inf, PP.Sub.mem_comap_selection_iff, PP.Sub.mem_map_selection_iff, PP.Sub.mem_oplus]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨y ∘ (Equiv.sumProdDistrib ι κ n).symm, ⟨h1, h2⟩, funext fun p => by simp⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩

section Power
variable {T T' : Closed} {n : Type} [Fintype n] [DecidableEq n] (h : IsPower T T' n) (a : T.Act (GG Name))

private def powerApp (g : GG Name) {ι : Type} [Fintype ι] (S : T'.Sub ι) : T'.Sub ι :=
  (h.e ι).symm (a.app g (h.e ι S))

private theorem e_powerApp (g : GG Name) {ι : Type} [Fintype ι] (S : T'.Sub ι) :
    h.e ι (powerApp h a g S) = a.app g (h.e ι S) :=
  (h.e ι).apply_symm_apply _

private theorem e_oplus {ι κ : Type} [Fintype ι] [Fintype κ] (S : T'.Sub ι) (B : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.oplus B) = ((h.e ι S).oplus (h.e κ B)).map (sel ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [PP.Sub.oplus_eq, OrderIso.map_inf, h.comap, h.comap, comap_amplify_inf]

end Power

theorem powerAct : PowerAct := by
  intro T T' n _ _ _ h a
  have card : (Fintype.card n : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hC : ∀ {ι : Type} [Fintype ι] {S : T'.Sub ι}, S ∈ T'.C ι → h.e ι S ∈ T.C (ι × n) :=
    fun hS => (h.mem _).1 hS
  refine ⟨{
    app := powerApp h a
    mem := ?_, one := ?_, mul := ?_, rel := ?_, o := ?_, sup := ?_, map := ?_, inf_comap := ?_,
    oplus := ?_, pw := ?_ }, fun g ι _ S => e_powerApp h a g S⟩
  · intro g ι _ S hS
    exact (h.mem _).2 (by rw [e_powerApp]; exact a.mem g _ (hC hS))
  · intro ι _ S hS
    apply (h.e ι).injective
    rw [e_powerApp, a.one _ (hC hS)]
  · intro g k ι _ S hS
    apply (h.e ι).injective
    simp only [e_powerApp]
    exact a.mul g k _ (hC hS)
  · intro g ι _ S hS S' hS'
    have e := h.rel (powerApp h a g S) (powerApp h a g S')
    rw [e_powerApp, e_powerApp, a.rel g _ (hC hS) _ (hC hS'), ← h.rel S S'] at e
    exact (ENNReal.mul_right_inj card (ENNReal.natCast_ne_top _)).1 e
  · intro g ι _
    apply (h.e ι).injective
    rw [e_powerApp, h.o, a.o]
  · intro g ι _ S hS S' hS'
    apply (h.e ι).injective
    simp only [e_powerApp, OrderIso.map_sup]
    exact a.sup g _ (hC hS) _ (hC hS')
  · intro g ι κ _ _ t S hS
    apply (h.e κ).injective
    simp only [e_powerApp, h.map]
    exact a.map g _ _ (hC hS)
  · intro g ι κ _ _ t S hS B hB
    apply (h.e ι).injective
    simp only [e_powerApp, OrderIso.map_inf, h.comap]
    exact a.inf_comap g _ _ (hC hS) _ (hC hB)
  · intro g ι κ _ _ S hS B hB
    apply (h.e (ι ⊕ κ)).injective
    simp only [e_powerApp, e_oplus]
    rw [a.map g _ _ (T.oplus_mem'' _ (hC hS) _ (hC hB)), a.oplus g _ (hC hS) _ (hC hB)]
  · intro g t ι _ S hS
    apply (h.e ι).injective
    simp only [e_powerApp, h.pw]
    exact a.pw g t _ (hC hS)

end AbcNumberFields.DegreeFree
