module

public import AbcConjecture.Foundations.Tiling.PatternTensors.Basic

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.PatternTensors
open Flat (V1)

variable {S M Q : Type} [Fintype S] [Fintype M] [Fintype Q] [DecidableEq Q] {μ : S → ℚ} {a : WeightedPlacedTensor}
  {φ : S → ∀ v, a.X v} (F : Flat) {G : ℝ}

theorem IsPatternTensor.ex_ext_le [Nonempty M] (ha : IsPatternTensor a μ φ) (lab : S → M) {U : Type} [Fintype U] [DecidableEq U]
    [Nonempty U] (y₀ : U → E2) (hk : ∀ u, KnowsAt a φ (y₀ u) lab) (q : Q → E2) (hG : 0 < G) :
    (ext a μ φ lab q).ex F G ≤
      a.ex F G * Real.exp ((V1 (Sum.elim y₀ q) - V1 y₀) * Real.log (Fintype.card M) / G) := by
  classical
  obtain ⟨u₀⟩ := ‹Nonempty U›
  let a₁ := ext a μ φ lab y₀
  have h₁ : IsPatternTensor a₁ μ (extensionPattern a μ φ lab y₀) := isPatternTensor_ext lab y₀
  have hle : a₁.ex F G ≤ a.ex F G := by
    refine (h₁.img ha ?_ fun s => (tot_ext lab y₀ s).le).ex_le F hG
    rintro (v | u)
    exacts [knowsAt_leg v, hk u]
  let T : Finset a₁.V := univ.map ⟨Sum.inr, Sum.inr_injective⟩
  let c : ∀ v, a₁.X v → M := Sum.rec (fun _ _ => Classical.arbitrary M) fun _ m => m
  have hT : ∀ v ∈ T, ∃ u, v = .inr u := fun v hv => by
    obtain ⟨u, -, rfl⟩ := mem_map.1 hv
    exact ⟨u, rfl⟩
  have hmem : ∀ u, (.inr u : a₁.V) ∈ T := fun u => mem_map.2 ⟨u, mem_univ u, rfl⟩
  have hknow : a₁.Knows T c := fun x hx u hu v hv => by
    obtain ⟨s, rfl⟩ := h₁.exists_eq hx
    obtain ⟨u, rfl⟩ := hT u hu
    obtain ⟨v, rfl⟩ := hT v hv
    rfl
  have hrange : Set.range (fun v : T => a₁.y v) = Set.range y₀ := by
    ext p
    refine ⟨?_, fun ⟨u, hu⟩ => ⟨⟨.inr u, hmem u⟩, hu⟩⟩
    rintro ⟨⟨v, hv⟩, rfl⟩
    obtain ⟨u, rfl⟩ := hT v hv
    exact ⟨u, rfl⟩
  have htell := WeightedPlacedTensor.ex_labelTransfer_le F a₁ T c hknow (hmem u₀) q hG
  rw [V1_congr_range _ y₀ hrange, V1_congr_range _ (Sum.elim y₀ q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hrange])] at htell
  have himg : (ext a μ φ lab q).Img (a₁.addLabelLegs (.inr u₀) (c (.inr u₀)) q) := by
    refine (isPatternTensor_ext lab q).img (h₁.isPatternTensor_addLabelLegs _ _ q) ?_ fun s =>
      ((tot_ext lab q s).trans ((tot_labelExtension_pattern _ _ q s).trans (tot_ext lab y₀ s)).symm).le
    rintro (v | p) s s' h
    exacts [h (.inl (.inl v)) rfl, h (.inr p) rfl]
  exact (himg.ex_le F hG).trans (htell.trans (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)))

section action
variable {Γ I : Type} [Group Γ] [MulAction Γ M]

omit [Fintype M] in
theorem exists_leg_action {X : Type} (f : I × M → X)
    (hf : ∀ (g : Γ) s s', f s = f s' → f (s.1, g • s.2) = f (s'.1, g • s'.2)) :
    ∃ ρ : Γ →* Equiv.Perm X, (∀ g s, ρ g (f s) = f (s.1, g • s.2)) ∧ ∀ g x, (∀ s, x ≠ f s) → ρ g x = x := by
  classical
  let act : Γ → X → X := fun g x => if h : ∃ s, x = f s then f (h.choose.1, g • h.choose.2) else x
  have h1 : ∀ g s, act g (f s) = f (s.1, g • s.2) := fun g s => by
    have h : ∃ s', f s = f s' := ⟨s, rfl⟩
    exact (dite_eq_left h).trans (hf g _ _ h.choose_spec.symm)
  have h0 : ∀ g x, (∀ s, x ≠ f s) → act g x = x := fun g x hx => dite_eq_right (not_exists.2 hx)
  let : MulAction Γ X :=
    { smul := act
      one_smul := fun x => by
        by_cases hx : ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := hx
          exact (h1 1 s).trans (by rw [one_smul])
        · exact h0 1 x (not_exists.1 hx)
      mul_smul := fun g g' x => by
        change act (g * g') x = act g (act g' x)
        by_cases hx : ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := hx
          rw [h1, h1, h1, mul_smul]
        · rw [h0 g' x (not_exists.1 hx), h0 g x (not_exists.1 hx), h0 _ x (not_exists.1 hx)] }
  exact ⟨MulAction.toPermHom Γ X, h1, h0⟩

theorem IsPatternTensor.le_ex_ext [MulAction.IsPretransitive Γ M] [Fintype I] {μ : I → ℚ} {φ : I × M → ∀ v, a.X v}
    (ha : IsPatternTensor a (fun s => μ s.1) φ)
    (hφ : ∀ v (g : Γ) s s', φ s v = φ s' v → φ (s.1, g • s.2) v = φ (s'.1, g • s'.2) v)
    (hw : ∀ v (g : Γ) s, a.wt v (φ (s.1, g • s.2) v) = a.wt v (φ s v)) (v₀ : a.V)
    (hk : KnowsAt a φ (a.y v₀) Prod.snd) (q : Q → E2) (hG : 0 < G) :
    a.ex F G * Real.exp ((V1 (Sum.elim a.y q) - V1 a.y) * Real.log (Fintype.card M) / G) ≤
      (ext a (fun s => μ s.1) φ Prod.snd q).ex F G := by
  classical
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · rw [ha.ex_eq_zero, zero_mul]
    exact WeightedPlacedTensor.ex_nonneg F G _
  let y₀ : Unit → E2 := fun _ => a.y v₀
  let a₁ := ext a (fun s => μ s.1) φ Prod.snd y₀
  let φ₁ := extensionPattern a (fun s => μ s.1) φ Prod.snd y₀
  have h₁ : IsPatternTensor a₁ (fun s => μ s.1) φ₁ := isPatternTensor_ext _ y₀
  have hle : a.ex F G ≤ a₁.ex F G :=
    (ha.img h₁ (fun v => (knowsAt_leg v).ext _ _) fun s => (tot_ext _ y₀ s).ge).ex_le F hG
  have hφ₁ : ∀ v (g : Γ) s s', φ₁ s v = φ₁ s' v → φ₁ (s.1, g • s.2) v = φ₁ (s'.1, g • s'.2) v := by
    rintro (v | u) g s s' h
    exacts [hφ v g s s' h, congrArg (g • · : M → M) h]
  choose ρ hρ hρ' using fun v => exists_leg_action (fun s => φ₁ s v) (hφ₁ v)
  have hT : ∀ g x, a₁.T (fun v => ρ v g (x v)) = a₁.T x := fun g x => by
    rw [h₁, h₁, ← ((Equiv.refl I).prodCongr (MulAction.toPerm g)).sum_comp]
    refine sum_congr rfl fun s _ => congrArg (fun p => @ite ℚ p (Classical.propDecidable p) (μ s.1) 0) (propext ?_)
    exact ⟨fun h => funext fun v => (ρ v g).injective ((congrFun h v).trans (hρ v g s).symm),
      fun h => funext fun v => h ▸ hρ v g s⟩
  have hwt : ∀ v g x, a₁.wt v (ρ v g x) = a₁.wt v x := fun v g x => by
    by_cases hx : ∃ s, x = φ₁ s v
    · obtain ⟨s, rfl⟩ := hx
      rw [hρ]
      rcases v with v | u
      exacts [hw v g s, rfl]
    · rw [hρ' v g x (not_exists.1 hx)]
  have hC := WeightedPlacedTensor.le_ex_labelTransfer F a₁ ρ hT hwt (.inr ()) (fun m : M => m) (fun g m => hρ (.inr ()) g (i₀, m)) q hG
  have hrange : Set.range a₁.y = Set.range a.y := by
    refine (Set.Sum.elim_range _ _).trans (Set.union_eq_left.2 ?_)
    rintro _ ⟨u, rfl⟩
    exact ⟨v₀, rfl⟩
  rw [V1_congr_range a₁.y a.y hrange, V1_congr_range (Sum.elim a₁.y q) (Sum.elim a.y q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hrange])] at hC
  have himg : (a₁.addLabelLegs (.inr ()) (fun m : M => m) q).Img (ext a (fun s => μ s.1) φ Prod.snd q) := by
    refine (h₁.isPatternTensor_addLabelLegs _ _ q).img (isPatternTensor_ext _ q) ?_ fun s =>
      (((tot_labelExtension_pattern _ _ q s).trans (tot_ext _ y₀ s)).trans (tot_ext _ q s).symm).le
    rintro ((v | u) | p)
    exacts [(knowsAt_leg v).ext _ _, hk.ext _ _, knowsAt_ext _ q p]
  exact (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)).trans (hC.trans (himg.ex_le F hG))

end action
end AbcFoundations.Tiling.PatternTensors
