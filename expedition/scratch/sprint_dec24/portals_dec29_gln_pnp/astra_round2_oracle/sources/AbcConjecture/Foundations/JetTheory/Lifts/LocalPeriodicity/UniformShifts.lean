module

public import AbcConjecture.Foundations.JetTheory.Lifts.Variables

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.LocalPeriod
open HCone

variable {Γ Δ Θ : Type}

theorem prob_nonneg₃ (A : NameSampleSpace → Prop) : 0 ≤ pr A := measureReal_nonneg
theorem prob_mono₃ {A B : NameSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : pr A ≤ pr B := measureReal_mono h
theorem prob_congr₄ {A B : NameSampleSpace → Prop} (h : ∀ ω, A ω ↔ B ω) : pr A = pr B := congrArg pr (funext fun ω => propext (h ω))
theorem prob_eq_zero_of_forall_not₃ {A : NameSampleSpace → Prop} (h : ∀ ω, ¬A ω) : pr A = 0 := by
  rw [pr, show {ω | A ω} = ∅ from Set.eq_empty_of_forall_notMem h, measureReal_empty]
theorem prob_le_add {A B C : NameSampleSpace → Prop} {b c : ℝ} (hb : pr B ≤ b) (hc : pr C ≤ c) (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) :
    pr A ≤ b + c :=
  calc pr A ≤ pr fun ω => B ω ∨ C ω := prob_mono₃ fun ω hA => by_contra fun hn => h ω (hn ∘ .inl) (hn ∘ .inr) hA
    _ ≤ pr B + pr C := measureReal_union_le {ω | B ω} {ω | C ω}
    _ ≤ b + c := add_le_add hb hc
theorem prob_or_le₂ {B C : NameSampleSpace → Prop} {b c : ℝ} (hb : pr B ≤ b) (hc : pr C ≤ c) : pr (fun ω => B ω ∨ C ω) ≤ b + c :=
  prob_le_add hb hc fun _ hB hC => not_or.2 ⟨hB, hC⟩
theorem prob_ne_comm (Z Z' : NameSampleSpace → Γ) : pr (fun ω => Z ω ≠ Z' ω) = pr fun ω => Z' ω ≠ Z ω := prob_congr₄ fun _ => ne_comm

macro "fun_of" : tactic =>
  `(tactic| (intro ω ω' h; simp only [pair, sh, iv, rs, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))

theorem funOf_refl (Z : NameSampleSpace → Γ) : FunOf Z Z := fun _ _ h => h
theorem funOf_fst (Z : NameSampleSpace → Γ) (Z' : NameSampleSpace → Δ) : FunOf Z (pair Z Z') := fun _ _ h => congrArg Prod.fst h
theorem funOf_snd (Z : NameSampleSpace → Γ) (Z' : NameSampleSpace → Δ) : FunOf Z' (pair Z Z') := fun _ _ h => congrArg Prod.snd h
theorem funOf_trans {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} {Z'' : NameSampleSpace → Θ} (h : FunOf Z Z') (h' : FunOf Z' Z'') : FunOf Z Z'' :=
  fun ω ω' e => h ω ω' (h' ω ω' e)
theorem funOf_pair {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} {Z'' : NameSampleSpace → Θ} (h : FunOf Z Z'') (h' : FunOf Z' Z'') :
    FunOf (pair Z Z') Z'' := fun ω ω' e => Prod.ext (h ω ω' e) (h' ω ω' e)
theorem exists_comp [Nonempty Γ] {f : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ} (h : FunOf f Z) : ∃ κ : Δ → Γ, ∀ ω, f ω = κ (Z ω) :=
  ⟨Function.extend Z f fun _ => Classical.arbitrary Γ, fun ω => (Function.FactorsThrough.extend_apply
    (fun a b e => h a b e) _ ω).symm⟩
theorem funOf_intVal {q : ℕ} [NeZero q] (X : NameSampleSpace → ZMod q) : FunOf X (iv X) := fun _ _ h =>
  ZMod.val_injective q (Nat.cast_injective (R := ℤ) h)

theorem indep_left {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} {Y : NameSampleSpace → Θ} (h : Indep Z Z') (hY : FunOf Y Z) : Indep Y Z' :=
  h.mono hY (funOf_refl _)
theorem indep_right {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} {Y : NameSampleSpace → Θ} (h : Indep Z Z') (hY : FunOf Y Z') : Indep Z Y :=
  h.mono (funOf_refl _) hY
theorem indep_third {Z₁ : NameSampleSpace → Γ} {Z₂ : NameSampleSpace → Δ} {Z₃ : NameSampleSpace → Θ} (h : Indep Z₁ (pair Z₂ Z₃)) (h' : Indep Z₂ Z₃) :
    Indep Z₃ (pair Z₁ Z₂) := (h.assoc h').1.symm
theorem unif_pair [Fintype Γ] [Fintype Δ] {E : NameSampleSpace → Γ} {E' : NameSampleSpace → Δ} (h : Unif E) (h' : Unif E') (hi : Indep E E') :
    Unif (pair E E') := unif_pair_iff.2 ⟨h, h', hi⟩
theorem shift [Fintype Γ] [AddCommGroup Γ] {E f : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ} (hE : Unif E) (h : Indep E Z)
    (hf : FunOf f Z) : Unif (fun ω => E ω + f ω) ∧ Indep (fun ω => E ω + f ω) Z := by
  obtain ⟨κ, hκ⟩ := exists_comp hf
  simpa only [Equiv.coe_addRight, ← hκ] using h.shear hE fun z => Equiv.addRight (κ z)
theorem shift_sub [Fintype Γ] [AddCommGroup Γ] {E f : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ} (hE : Unif E) (h : Indep E Z)
    (hf : FunOf f Z) : Unif (fun ω => E ω - f ω) ∧ Indep (fun ω => E ω - f ω) Z := by
  simpa only [sub_eq_add_neg] using shift (f := fun ω => -f ω) hE h fun ω ω' e => congrArg Neg.neg (hf ω ω' e)
theorem shift_sh {q : ℕ} [NeZero q] {X : NameSampleSpace → ZMod q} {V : NameSampleSpace → ℤ} {Z : NameSampleSpace → Δ} (hX : Unif X) (h : Indep X Z)
    (hV : FunOf V Z) : Unif (sh X V) ∧ Indep (sh X V) Z :=
  shift hX h fun ω ω' e => congrArg Int.cast (hV ω ω' e)
theorem sameLaw_of_unif [Fintype Γ] {E E' : NameSampleSpace → Γ} (h : Unif E) (h' : Unif E') : SameLaw E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm
theorem condIndep_pair {A : NameSampleSpace → Γ} {B : NameSampleSpace → Δ} {E : NameSampleSpace → Θ} (h : Indep B A) (hE : FunOf E A) :
    CondIndep A (pair B E) E := by
  have lE := h.2.1.funOf hE
  refine ⟨h.2.1, h.1.pair lE, lE, fun c ⟨b, e'⟩ e => ?_⟩
  rcases eq_or_ne e' e with rfl | hne
  · have h₁ := (indep_right h (funOf_pair (funOf_refl A) hE)).2.2 b (c, e')
    have h₂ := (indep_right h hE).2.2 b e'
    simp only [pair, Prod.mk.injEq] at h₁ ⊢
    rw [prob_congr₄ (B := fun ω => B ω = b ∧ A ω = c ∧ E ω = e') (by tauto), h₁,
      prob_congr₄ (A := fun ω => (B ω = b ∧ E ω = e') ∧ E ω = e') (B := fun ω => B ω = b ∧ E ω = e') (by tauto), h₂]
    ring
  · simp only [pair, Prod.mk.injEq]
    rw [prob_eq_zero_of_forall_not₃ (A := fun ω => A ω = c ∧ (B ω = b ∧ E ω = e') ∧ E ω = e) fun ω h => hne (h.2.1.2.symm.trans h.2.2),
      prob_eq_zero_of_forall_not₃ (A := fun ω => (B ω = b ∧ E ω = e') ∧ E ω = e) fun ω h => hne (h.1.2.symm.trans h.2)]
    ring

theorem exists_hat_indep [Fintype Γ] {A : NameSampleSpace → Δ} {B : NameSampleSpace → Θ} {V E₀ : NameSampleSpace → Γ} (h : Indep A B) (hV : FunOf V A)
    (h₀ : Unif E₀) : ∃ E : NameSampleSpace → Γ, Unif E ∧ Indep (pair E A) B ∧
      pr (fun ω => E ω ≠ V ω) ≤ pr fun ω => E₀ ω ≠ V ω := by
  obtain ⟨I, hI⟩ := h.1.pair h.2.1
  have triv : Indep E₀ fun _ => () := ⟨h₀.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [pr]⟩
  obtain ⟨E, U, hU, hE, -, hpr, hf⟩ := hat_fresh (h.1.funOf hV) h₀ triv I
  have hT : Indep (CoordinateRestriction₂ U) (pair A B) :=
    indep_of_disjoint (I := U) (fun ω ω' e => funext fun n => e n n.2) hI hU.symm
  refine ⟨E, hE, indep_left (hT.assoc h).1 (funOf_pair (funOf_trans hf ?_) (funOf_snd _ _)), hpr⟩
  exact funOf_pair (funOf_pair (fun _ _ _ => rfl) (funOf_trans hV (funOf_snd _ _))) (funOf_fst _ _)

theorem cast_intVal {q : ℕ} [NeZero q] (X : NameSampleSpace → ZMod q) (ω : NameSampleSpace) : ((iv X ω : ℤ) : ZMod q) = X ω := by simp [iv]
theorem intValue_nonneg {q : ℕ} (X : NameSampleSpace → ZMod q) (ω : NameSampleSpace) : (0 : ℝ) ≤ (iv X ω : ℝ) := by simp [iv]
theorem intValue_le_modulus {q : ℕ} [NeZero q] (X : NameSampleSpace → ZMod q) (ω : NameSampleSpace) : (iv X ω : ℝ) ≤ q := by
  rw [iv, Int.cast_natCast]
  exact_mod_cast (ZMod.val_lt (X ω)).le
theorem abs_intVal_le {q : ℕ} [NeZero q] (X : NameSampleSpace → ZMod q) (ω : NameSampleSpace) : |(iv X ω : ℝ)| ≤ q := by
  rw [abs_of_nonneg (intValue_nonneg X ω)]
  exact intValue_le_modulus X ω

end AbcFoundations.JetTheory.LocalPeriod
