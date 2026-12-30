module

public import AbcConjecture.Foundations.Tiling.Thickening.UniversalBound
public import AbcConjecture.Foundations.Tiling.Thickening.RegisterLabelChains

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace AbcFoundations.Tiling.Thickening
open Flat (V1)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}
  {A : Type} [Fintype A] [DecidableEq A] {k : A → E2} {q : A} {ϖ L : ℝ}

structure Boxed (k : A → E2) (q : A) (ϖ : ℝ) : Prop where
  box : ∀ a, -ϖ ≤ k a 0 ∧ k a 0 ≤ 0 ∧ 0 ≤ k a 1
  left : ∃ a, k a 0 = -ϖ
  right : k q 0 = 0

theorem Boxed.nonneg (h : Boxed k q ϖ) : 0 ≤ ϖ := by linarith [(h.box q).1, h.right]

private def hat (k : A → E2) (ϖ : ℝ) : A ⊕ Fin 2 → E2 := Sum.elim k ![!₂[-ϖ, 0], 0]

private theorem V1_hat (h : Boxed k q ϖ) : V1 (hat k ϖ) - V1 k = ϖ / 2 - LowerHalfIntrinsicVolume k := by
  have h1 := V1_corners k (a := -ϖ) (a' := 0) (d := 0) (by simpa using h.box) h.left ⟨q, h.right⟩
  have h0 : (!₂[0, 0] : E2) = 0 := by ext i; fin_cases i <;> rfl
  rw [neg_zero, h0] at h1
  rw [hat, h1, ← Vup_add_Vlow_eq_V1]
  ring

private def place (ξ : E → ℝ) (L : ℝ) (k : A → E2) (ϖ : ℝ) (p : (Bool ⊕ E) × (A ⊕ Fin 2)) : E2 :=
  chainPlace ξ L p.1 + hat k ϖ p.2

private def tile (q : A) : Bool ⊕ E → (Bool ⊕ E) × (A ⊕ Fin 2)
  | .inl true => (.inl true, .inl q)
  | v => (v, .inr 1)

private theorem tile_fst (v : Bool ⊕ E) : (tile q v).1 = v := by rcases v with (_ | _) | e <;> rfl

private theorem place_tile (h : Boxed k q ϖ) (v : Bool ⊕ E) :
    place ξ L k ϖ (tile q v) = chainPlace ξ (L + k q 1) v := by
  rcases v with (_ | _) | e
  · exact add_zero _
  · ext i
    fin_cases i <;> simp [place, tile, hat, chainPlace, h.right]
  · exact add_zero _

private theorem place_corner : place ξ L k ϖ (.inl false, .inr 0) = !₂[-ϖ, 0] := zero_add _

private theorem setoidValue_stage_le_val_thicken_add (h : ChainTile T ξ Y Γ ρ) (G : Flat) (hk : Boxed k q ϖ) :
    setoidFamilyValue G (entry T) (place ξ L k ϖ) (stage (leg T) {.inl true}ᶜ (leg T (.inl false))) ≤
      G.val (at' (thicken T A) fun p => chainPlace ξ L p.1 + k p.2) + (ϖ / 2 - LowerHalfIntrinsicVolume k) * legLog T (.inl false) := by
  let := suppAction h
  have := nonempty_supp h.ne
  have : Nonempty A := ⟨q⟩
  have chain := stage_le (Γ := Γ) G (entry T) (chainPlace ξ L) (hat k ϖ) (B := {.inl true}ᶜ) (invar_leg h)
    (fun v _ => trans_leg h v) (Sum.elim (fun _ => -1) ξ) (u := .inl false) ?_ (by simp)
  · have start : setoidFamilyValue G (entry T) (place ξ L k ϖ) (stage (leg T) {.inl true}ᶜ ⊤) ≤
        setoidFamilyValue G (entry T) (fun p : (Bool ⊕ E) × A => chainPlace ξ L p.1 + k p.2) fun p => leg T p.1 := by
      refine setoidValue_le_of_forall_top_or_le G _ ?_
      rintro ⟨v, a | c⟩
      exacts [.inr ⟨(v, a), rfl, le_rfl⟩, .inl (by simp [stage])]
    rw [val_thicken_eq_setoidValue, ← V1_hat hk, legLog_eq_bits]
    exact chain.trans (add_le_add_left start _)
  · rintro ((_ | _) | e) hv ((_ | _) | e') hv' hle
    any_goals exact absurd (mem_singleton_self _) (mem_compl.1 hv)
    any_goals exact absurd (mem_singleton_self _) (mem_compl.1 hv')
    exacts [le_rfl, leg_o_le h e', absurd ((h.range e).1.trans hle) (by norm_num), leg_chain h hle]

private theorem vol_corner (hξ : ∀ e, 0 ≤ ξ e) (hk : Boxed k q ϖ) (hL : 0 ≤ L) :
    ϖ / 2 ≤ vol (place ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (tile q)) -
      vol (place ξ L k ϖ) (univ.image (tile q)) := by
  have hH : 0 ≤ L + k q 1 := add_nonneg hL (hk.box q).2.2
  have edge := edge_rule (chainPlace ξ (L + k q 1)) (u := .inl false) (v := .inl true) rfl rfl
    (by rintro ((_ | _) | e) <;> simp [chainPlace, hH, hξ]) !₂[-ϖ, 0] (by simp [hH, hk.nonneg])
  have h1 : vol (place ξ L k ϖ) (univ.image (tile q)) ≤ V1 (chainPlace ξ (L + k q 1)) := vol_le_V1 fun p hp => by
    obtain ⟨v, -, rfl⟩ := mem_image.1 hp
    exact subset_convexHull ℝ _ ⟨v, (place_tile hk v).symm⟩
  have h2 : V1 (fun o : Option (Bool ⊕ E) => o.elim !₂[-ϖ, 0] (chainPlace ξ (L + k q 1))) ≤
      vol (place ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (tile q)) := V1_le_vol fun o => by
    rcases o with _ | v
    exacts [⟨_, by simp, place_corner⟩, ⟨tile q v, by simp, place_tile hk v⟩]
  have h3 : L + k q 1 ≤ √((L + k q 1) ^ 2 + (-ϖ) ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [V1_right_triangle hH, abs_neg, abs_of_nonneg hk.nonneg] at edge
  linarith

private theorem vol_top (hξ : ∀ e, 0 ≤ ξ e ∧ ξ e ≤ Y) (hY : 0 ≤ Y) (hk : Boxed k q ϖ) (hL : 0 < L) :
    Vup k - k q 1 - V1 k * (Y / L) ^ 2 - V1 k * (ϖ / L) ≤
      vol (place ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
          ({(.inl false, .inr 0)} ∪ univ.image (tile q))) -
        vol (place ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (tile q)) := by
  have : Nonempty A := ⟨q⟩
  have hLH : L ≤ L + k q 1 := le_add_of_nonneg_right (hk.box q).2.2
  let base : Bool ⊕ E → E2 := Function.update (chainPlace ξ (L + k q 1)) (.inl true) !₂[-ϖ, 0]
  have hϖ := hk.nonneg
  have hξ' : ∀ e, -ϖ ≤ ξ e := fun e => (neg_nonpos.2 hϖ).trans (hξ e).1
  have top := top_rule base (fun a => k a + -k q) (δ := V1 k) (hL.trans_le hLH) hϖ hY
    (by rintro ((_ | _) | e) <;> simp [base, chainPlace, hϖ, hY, hξ, hξ', (neg_nonpos.2 hϖ).trans hY])
    ⟨q, add_neg_cancel _⟩ fun a => ⟨by simpa [hk.right] using (hk.box a).2.1, by
      rw [← sub_eq_add_neg, ← dist_eq_norm, V1_eq_halfPerimeter]
      exact dist_le_halfPerimeter (Set.finite_range k).isBounded ⟨a, rfl⟩ ⟨q, rfl⟩⟩
  have h1 : vol (place ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (tile q)) ≤
      V1 fun o : Option (Bool ⊕ E) => o.elim !₂[0, L + k q 1] base := vol_le_V1 fun p hp => by
    refine subset_convexHull ℝ _ ?_
    rcases mem_union.1 hp with hp | hp
    · exact ⟨some (.inl true), by rw [mem_singleton.1 hp, place_corner]; simp [base]⟩
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
      rw [place_tile hk]
      by_cases hv : v = .inl true
      exacts [⟨none, by rw [hv]; rfl⟩, ⟨some v, Function.update_of_ne hv ..⟩]
  have h2 : V1 (Sum.elim base fun a => !₂[0, L + k q 1] + (k a + -k q)) ≤
      vol (place ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
        ({(.inl false, .inr 0)} ∪ univ.image (tile q))) := V1_le_vol fun i => by
    rcases i with v | a
    · by_cases hv : v = .inl true
      · exact ⟨(.inl false, .inr 0), by simp, by rw [place_corner, hv]; simp [base]⟩
      · exact ⟨tile q v, by simp, (place_tile hk v).trans (Function.update_of_ne hv ..).symm⟩
    · refine ⟨(.inl true, .inl a), by simp, ?_⟩
      ext i
      fin_cases i <;> simp [place, hat, chainPlace, hk.right]
      ring
  have hV := V1_nonneg k
  have hH := hL.trans_le hLH
  have e1 : V1 k * (Y / (L + k q 1)) ^ 2 ≤ V1 k * (Y / L) ^ 2 := by gcongr
  have e2 : V1 k * (ϖ / (L + k q 1)) ≤ V1 k * (ϖ / L) := by gcongr
  rw [Vup_translate, PiLp.neg_apply] at top
  linarith

private theorem le_setoidValue_stage_corners (h : ChainTile T ξ Y Γ ρ) (G : Flat) (hk : Boxed k q ϖ) (hL : 0 < L) :
    G.val (at' T (chainPlace ξ (L + k q 1))) + ϖ / 2 * legLog T (.inl false) +
        (Vup k - k q 1 - V1 k * (Y / L) ^ 2 - V1 k * (ϖ / L)) * legLog T (.inl true) ≤
      setoidFamilyValue G (entry T) (place ξ L k ϖ) (stage (leg T) {.inl true}ᶜ (leg T (.inl false))) := by
  let := suppAction h
  let S : Finset ((Bool ⊕ E) × (A ⊕ Fin 2)) := univ.image (tile q)
  have hS : ∀ v, tile q v ∈ S := fun v => mem_image_of_mem _ (mem_univ v)
  let κ : (Bool ⊕ E) × (A ⊕ Fin 2) → Setoid (Supp T) := fun p => if p ∈ S then leg T p.1 else ⊤
  have hκ : ∀ v, κ (tile q v) = leg T v := fun v => (ite_eq_left (hS v)).trans (by rw [tile_fst])
  have hinv : ∀ p, Invar Γ (κ p) := fun p => by
    simp only [κ]
    split_ifs
    exacts [invar_leg h _, invar_top]
  have hsep : ∀ x x', (∀ p, κ p x x') → x = x' := fun x x' hx => eq_of_leg fun v => hκ v ▸ hx (tile q v)
  have start : setoidFamilyValue G (entry T) (chainPlace ξ (L + k q 1)) (leg T) ≤ setoidFamilyValue G (entry T) (place ξ L k ϖ) κ :=
    setoidValue_le_of_forall_top_or_le G _ fun v => .inr ⟨tile q v, place_tile hk v, (hκ v).le⟩
  have corner := add_mul_bits_le_setoidValue_learn G (place ξ L k ϖ) (entry_smul h) (entry_ne_zero h.ne) hinv hsep
    (invar_leg h (.inl false)) (trans_leg h _) (S := S) (fun p hp => ite_eq_right hp) (hS _) (hκ _).le
    {(.inl false, .inr 0)}
  set κ' := learn κ {(.inl false, .inr 0)} (leg T (.inl false))
  have top := add_mul_bits_le_setoidValue_learn G (place ξ L k ϖ) (κ := κ') (entry_smul h) (entry_ne_zero h.ne)
    (Invar.learn hinv (invar_leg h _) _) (fun x x' hx => hsep x x' fun p => learn_le κ _ _ p (hx p))
    (invar_leg h (.inl true)) (trans_leg h _) (S := {(.inl false, .inr 0)} ∪ S)
    (fun p hp => by
      rw [mem_union, not_or] at hp
      exact (learn_of_notMem κ _ hp.1).trans (ite_eq_right hp.2))
    (mem_union_right _ (hS _)) ((learn_le ..).trans (hκ _).le) (univ.image fun a => (.inl true, .inl a))
  have drop := setoidValue_antitone G (entry T) (place ξ L k ϖ) (κ := stage (leg T) {.inl true}ᶜ (leg T (.inl false)))
    (κ' := learn κ' (univ.image fun a => (.inl true, .inl a)) (leg T (.inl true))) fun p => by
      refine le_learn (le_learn ?_ fun hp => ?_) fun hp => ?_
      · by_cases hp : p ∈ S
        · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
          rw [hκ]
          rcases v with (_ | _) | e <;> simp [stage, tile, leg_o_le h]
        · exact le_top.trans (ite_eq_right hp).ge
      · simp [mem_singleton.1 hp, stage]
      · obtain ⟨a, -, rfl⟩ := mem_image.1 hp
        exact le_rfl
  rw [← legLog_eq_bits] at corner top
  rw [val_eq_setoidValue_entry_leg]
  linarith [mul_le_mul_of_nonneg_right (vol_corner (fun e => (h.range e).1) hk hL.le) (legLog_nonneg T (.inl false)),
    mul_le_mul_of_nonneg_right (vol_top h.range h.Y_nonneg hk hL) (legLog_nonneg T (.inl true))]

theorem le_thicken (h : ChainTile T ξ Y Γ ρ) (G : Flat) (hk : Boxed k q ϖ) (hL : 0 < L) :
    G.val (at' T (chainPlace ξ (L + k q 1))) + LowerHalfIntrinsicVolume k * legLog T (.inl false) +
        (Vup k - k q 1 - V1 k * (Y / L) ^ 2 - V1 k * (ϖ / L)) * legLog T (.inl true) ≤
      G.val (at' (thicken T A) fun p => chainPlace ξ L p.1 + k p.2) := by
  linarith [setoidValue_stage_le_val_thicken_add (L := L) h G hk, le_setoidValue_stage_corners h G hk hL]

end AbcFoundations.Tiling.Thickening
