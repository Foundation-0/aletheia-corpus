module

public import AbcConjecture.Foundations.Heights.Transfer.CharacteristicTwoBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights.CarryModel
open JetTheory

section Unif
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
theorem unif_equiv {E : NameSampleSpace → Γ} (h : Unif E) (e : Γ ≃ Δ) : Unif fun ω => e (E ω) := h.comp (balanced_equiv e)
theorem unif_unit {E : NameSampleSpace → Γ} (h : Unif E) : Unif fun ω (_ : Unit) => E ω :=
  unif_equiv h (Equiv.funUnique Unit Γ).symm
theorem unif_two {E : Fin 2 → NameSampleSpace → Γ} : (Unif fun ω α => E α ω) ↔ Unif (pair (E 0) (E 1)) := by
  refine ⟨fun h => unif_equiv h (finTwoArrowEquiv Γ), fun h => ?_⟩
  convert unif_equiv h (finTwoArrowEquiv Γ).symm using 1
  funext ω α
  fin_cases α <;> rfl
theorem unif_add [AddCommGroup Γ] {A B : NameSampleSpace → Γ} (h : Unif (pair A B)) : Unif (pair (fun ω => A ω + B ω) B) := by
  obtain ⟨hA, hB, hi⟩ := unif_pair_iff.1 h
  obtain ⟨h₁, h₂⟩ := hi.shear hA fun b => Equiv.addRight b
  exact unif_pair_iff.2 ⟨h₁, hB, h₂⟩
theorem prob_mem_le_card_div {E : NameSampleSpace → Γ} (h : Unif E) (A : Finset Γ) :
    pr (fun ω => E ω ∈ A) ≤ A.card / Fintype.card Γ := by
  have e : {ω | E ω ∈ A} = ⋃ c ∈ A, {ω | E ω = c} := by ext ω; simp
  have one : ∀ c, UniformNameMeasure.real {ω | E ω = c} = 1 / Fintype.card Γ := h.2
  rw [pr, e]
  refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
  simp [one, div_eq_mul_inv]
theorem H_le_log [AddCommGroup Γ] {Z : NameSampleSpace → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨E, hE, hi⟩ := exists_indep Γ h
  have hS : Unif fun ω => E ω + Z ω := (hi.shear hE fun z => Equiv.addRight z).1
  have h₁ : H (pair E Z) ≤ H (pair E fun ω => E ω + Z ω) := H_mono (hE.1.pair hS.1) fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_left_cancel (e₂.trans (congrArg (· + Z ω') e₁.symm)))
  have h₂ := H_pair_le hE.1 hS.1
  rw [hi.H, hE.H] at h₁
  rw [hE.H, hS.H] at h₂
  linarith
end Unif

theorem prob_nonneg₂ (A : NameSampleSpace → Prop) : 0 ≤ pr A := measureReal_nonneg
theorem prob_mono₂ {A A' : NameSampleSpace → Prop} (h : ∀ ω, A ω → A' ω) : pr A ≤ pr A' := measureReal_mono h

theorem H_carry {S : NameSampleSpace → ℕ} (h : Loc S) {q : ℕ} (hS : ∀ ω, S ω < 2 * q) :
    H S - H (fun ω => S ω % q) ≤ Real.log 2 := by
  have loc₁ : Loc fun ω => S ω % q := h.comp (· % q)
  have loc₂ : Loc fun ω => ((S ω / q : ℕ) : ZMod 2) := h.comp fun s => ((s / q : ℕ) : ZMod 2)
  have h₁ : H S ≤ H (pair (fun ω => S ω % q) fun ω => ((S ω / q : ℕ) : ZMod 2)) :=
    H_mono (loc₁.pair loc₂) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      have small : ∀ ω, S ω / q % 2 = S ω / q := fun ω =>
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hS ω))
      rw [ZMod.natCast_eq_natCast_iff', small, small] at e₂
      rw [← Nat.div_add_mod (S ω) q, ← Nat.div_add_mod (S ω') q, e₂, show S ω % q = S ω' % q from e₁]
  have h₂ := H_pair_le loc₁ loc₂
  have h₃ := H_le_log loc₂
  rw [ZMod.card, Nat.cast_ofNat] at h₃
  linarith

theorem fano_le {π ε a b : ℝ} (h0 : 0 ≤ π) (h : π ≤ ε) (hε : ε ≤ 1 / 2) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.binEntropy π + π * a ≤ Real.binEntropy ε + ε * b :=
  add_le_add (Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans h, by linarith⟩ h)
    (mul_le_mul h hab ha (h0.trans h))

theorem wv_lt_of_two_le {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : NameSampleSpace) : wv q l ω < q :=
  (ω (nm q l)).2.trans_eq (Nat.sub_add_cancel hq)
def valEquiv (N : ℕ) [NeZero N] : ZMod N ≃ Fin N where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun y := (y : ℕ)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv y := Fin.ext (ZMod.val_cast_of_lt y.2)
def wf {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : NameSampleSpace) : Fin q := ⟨wv q l ω, wv_lt_of_two_le hq l ω⟩
theorem unif_wf {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) : Unif (pair (wf hq l₁) (wf hq l₂)) := by
  have : NeZero q := ⟨by omega⟩
  have inj : Function.Injective ![l₁, l₂] := by
    intro a b e
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  have he : ∀ l ω, valEquiv q (coord q l ω) = wf hq l ω := fun l ω => Fin.ext (ZMod.val_cast_of_lt (wv_lt_of_two_le hq l ω))
  have := unif_equiv (unif_two.1 (unif_coord hq ⟨_, inj⟩)) ((valEquiv q).prodCongr (valEquiv q))
  simpa [he] using this

def keepEquiv {M q : ℕ} (h : M ≤ q) : Fin q × Fin M ≃ Fin M × Fin q where
  toFun x := if hx : x.1 < M then (⟨x.1, hx⟩, x.2.castLE h) else (x.2, x.1)
  invFun y := if hy : y.2 < M then (y.1.castLE h, ⟨y.2, hy⟩) else (y.2, y.1)
  left_inv x := by by_cases hx : (x.1 : ℕ) < M <;> simp [hx]
  right_inv y := by by_cases hy : (y.2 : ℕ) < M <;> simp [hy]

theorem exists_cut {Γ Δ : Type} [Fintype Δ] {M q : ℕ} (hM : 0 < M) (h : M ≤ q) {E : NameSampleSpace → Γ} {X : NameSampleSpace → Fin q}
    {Z : NameSampleSpace → Δ} (hu : Unif (pair X Z)) (hi : Indep E (pair X Z)) :
    ∃ Y : NameSampleSpace → Fin M, Unif (pair Y Z) ∧ Indep E (pair Y Z) ∧ pr (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨U, hU, hUi⟩ := exists_indep (Fin M) (hi.1.pair hu.1)
  have h₁ : Unif (pair U (pair X Z)) :=
    unif_pair_iff.2 ⟨hU, hu, hUi.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.snd e⟩
  let e : Fin M × Fin q × Δ ≃ (Fin M × Δ) × Fin q :=
    (Equiv.prodAssoc _ _ _).symm.trans (((Equiv.prodComm _ _).trans (keepEquiv h)).prodCongr (Equiv.refl Δ)) |>.trans
      ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans
        (Equiv.prodAssoc _ _ _).symm))
  refine ⟨fun ω => (keepEquiv h (X ω, U ω)).1, ?_, ?_, ?_⟩
  · exact (unif_pair_iff (E' := fun ω => (keepEquiv h (X ω, U ω)).2).1 (unif_equiv h₁ e)).1
  · refine (hUi.assoc hi).2.mono (fun _ _ e => e) fun ω ω' e => ?_
    simp only [pair, Prod.mk.injEq] at e ⊢
    exact ⟨by rw [e.1, e.2.1], e.2.2⟩
  · have hX := (unif_pair_iff.1 hu).1
    refine (prob_mono₂ fun ω hω => ?_).trans ((prob_mem_le_card_div hX (Finset.univ.filter fun x => M ≤ (x : ℕ))).trans ?_)
    · rw [Finset.mem_filter_univ]
      by_contra hx
      exact hω (by simp [keepEquiv, not_le.1 hx])
    · rw [Fintype.card_fin, ← Nat.card_Ico]
      gcongr
      exact Finset.card_le_card_of_injOn Fin.val (fun x hx => by simpa using hx) Fin.val_injective.injOn

theorem exists_model {Γ : Type} {N q l₁ l₂ : ℕ} [NeZero N] (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hN : N ≤ q) {E : NameSampleSpace → Γ}
    (hi : Indep E (pair (wv q l₁) (wv q l₂))) : ∃ Y : NameSampleSpace → ℕ, (∀ ω, Y ω < q) ∧ Unif (fun ω => (Y ω : ZMod N)) ∧
      Indep (fun ω => (Y ω : ZMod N)) (pair (fun ω => Y ω / N) (wv q l₂)) ∧ Indep E (pair Y (wv q l₂)) ∧
      pr (fun ω => wv q l₁ ω ≠ Y ω) ≤ N / q := by
  have hN0 := NeZero.pos N
  obtain ⟨Y, hu, hY, near⟩ := exists_cut (M := q / N * N) (Nat.mul_pos (Nat.div_pos hN hN0) hN0)
    (Nat.div_mul_le_self q N) (unif_wf hq hl) (hi.mono (fun _ _ e => e) fun ω ω' e => by
      simp only [pair, Prod.mk.injEq, wf, Fin.mk.injEq] at e ⊢
      exact e)
  let e : Fin (q / N * N) × Fin q ≃ ZMod N × Fin (q / N) × Fin q :=
    ((finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans
      ((valEquiv N).symm.prodCongr (Equiv.refl _)))).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  have res : ∀ ω, (valEquiv N).symm (Y ω).modNat = ((Y ω : ℕ) : ZMod N) := fun ω => ZMod.natCast_mod _ N
  obtain ⟨h₁, -, h₂⟩ := (unif_pair_iff (E := fun ω => (valEquiv N).symm (Y ω).modNat)
    (E' := pair (fun ω => (Y ω).divNat) (wf hq l₂))).1 (unif_equiv hu e)
  simp only [res] at h₁ h₂
  refine ⟨fun ω => Y ω, fun ω => (Y ω).2.trans_le (Nat.div_mul_le_self q N), h₁,
    h₂.mono (fun _ _ e => e) fun ω ω' e => ?_, hY.mono (fun _ _ e => e) fun ω ω' e => ?_, near.trans ?_⟩
  · simpa only [pair, Prod.mk.injEq, wf, Fin.ext_iff, Fin.coe_divNat] using e
  · simpa only [pair, Prod.mk.injEq, wf, Fin.ext_iff] using e
  · gcongr
    have := Nat.lt_div_mul_add (a := q) hN0
    omega

end AbcFoundations.Heights.CarryModel
