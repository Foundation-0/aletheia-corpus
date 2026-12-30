module

public import AbcConjecture.Foundations.Tiling.NodeObjects.List

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.NodeObjects
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable {P₀ J : Type} [Fintype J]

def old (p₀ : P₀) (y : V → P₀ ⊕ J) (v : V) : P₀ := (y v).elim id fun _ => p₀

theorem old_eq_of_eq_inl (p₀ : P₀) {y : V → P₀ ⊕ J} {v : V} {p : P₀} (h : y v = .inl p) : old p₀ y v = p := by
  rw [old, h]; rfl

open Classical in
theorem evalNew_eq_kernelMap (y : V → P₀ ⊕ J) (φ : J → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    evalNew y φ S = kernelImage (fun x x' => (∏ v, if (y v).isLeft → x' v = x v then 1 else 0) * ∏ j, φ j x') S := by
  funext x
  refine sum_congr rfl fun x' _ => ?_
  simp only [prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_mul, one_mul, zero_mul]

theorem img_evalNew (p₀ : P₀) {y : V → P₀ ⊕ J} {φ : J → (∀ v, X v) → ℚ} (hφ : LocalAtNew y φ)
    (S : (∀ v, X v) → ℚ) :
    Img (Fam.ofTen B (evalNew y φ S)) (Sum.inl ∘ old p₀ y) (Fam.ofTen B S) y := by
  classical
  rw [evalNew_eq_kernelMap]
  refine Img.of_fmap (T := Fam.ofTen B S) (Loc.mul (Loc.prod _ fun v _ => LocAt.loc (p := y v) ?_)
    (Loc.prod _ fun j _ => LocAt.loc (p := .inr j) fun _ _ b b' _ hb => hφ j b b' hb))
  intro a a' b b' ha hb
  refine ite_iff (imp_congr_right fun hv => ?_)
  obtain ⟨p, hp⟩ := Sum.isLeft_iff.1 hv
  rw [hb v rfl, ha v (by rw [Function.comp, old_eq_of_eq_inl p₀ hp, hp])]

theorem exists_kernelMap_eq_kernelMap_evalNew (p₀ : P₀) {y' : V' → P₀} {y : V → P₀ ⊕ J} {K : (∀ v, X' v) → (∀ v, X v) → ℚ}
    (hK : Loc (Sum.inl ∘ y') y K) (a₀ : ∀ v, X' v) (x₀ : ∀ v, X v) :
    ∃ φ K', LocalAtNew y φ ∧ Loc y' (old p₀ y) K' ∧ ∀ S, kernelImage K S = kernelImage K' (evalNew y φ S) := by
  classical
  obtain ⟨s, k, hs, hk, hK⟩ := hK.exists_superset (univ.image Sum.inr)
  have hr : s.toRight = univ := eq_univ_of_forall fun j => mem_toRight.2 (hs (mem_image_of_mem _ (mem_univ j)))
  refine ⟨fun j => k (.inr j) a₀, fun a b => (∏ p ∈ s.toLeft, k (.inl p) a b) *
    ∏ v, if ¬(y v).isLeft → b v = x₀ v then 1 else 0, fun j x x' h => hk _ _ _ _ _ (fun _ _ => rfl) h,
    Loc.mul (Loc.prod _ fun p _ => LocAt.loc (p := p) fun a a' b b' ha hb => ?_)
      (Loc.prod _ fun v _ => LocAt.loc (p := old p₀ y v) fun _ _ b b' _ hb => by simp only [hb v rfl]),
    fun S => funext fun a => ?_⟩
  · exact hk _ _ _ _ _ (fun v hv => ha v (Sum.inl_injective hv)) fun v hv => hb v (old_eq_of_eq_inl p₀ hv)
  simp only [kernelImage, evalNew, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (fun v => if (y v).isLeft then x v else x₀ v) (fun b _ hb => ?_) (by simp)]
  · rw [ite_eq_left fun v hv => (ite_eq_left hv).symm, prod_eq_one (s := univ) fun v _ =>
      ite_eq_left fun hv => ite_eq_right hv, mul_one, hK s subset_rfl,
      prod_sum_eq_prod_toLeft_mul_prod_toRight, hr, mul_assoc]
    congr 1
    · exact prod_congr rfl fun p _ => hk _ _ _ _ _ (fun _ _ => rfl) fun v hv => by simp [hv]
    · congr 1
      exact prod_congr rfl fun j _ => hk _ _ _ _ _ (fun v hv => absurd hv Sum.inl_ne_inr) fun _ _ => rfl
  · obtain ⟨v, hv⟩ := Function.ne_iff.1 hb
    by_cases h : (y v).isLeft
    · rw [ite_eq_right fun H => hv (by rw [ite_eq_left h, H v h]), mul_zero]
    · rw [prod_eq_zero (mem_univ v) (ite_eq_right fun H => hv (by rw [ite_eq_right h, H h])), mul_zero, zero_mul]

theorem img_normal (F : PFun P₀) (p₀ : P₀) {R : (∀ v, X' v) → ℚ} {y' : V' → P₀} {T : Fam B Z W V X}
    {y : V → P₀ ⊕ J} (h : Img (Fam.ofTen B R) (Sum.inl ∘ y') T y) (h0 : R ≠ 0) :
    ∃ u θ φ, LocalAtNew y φ ∧ evalNew y φ (T.close u θ) ≠ 0 ∧
      F.val (at' R y') ≤ F.val (at' (evalNew y φ (T.close u θ)) (old p₀ y)) := by
  obtain ⟨-, -, x₀, -⟩ := fam_ne_zero.1 (h.ne_zero (ofTen_ne_zero.2 h0))
  obtain ⟨a₀, -⟩ := Function.ne_iff.1 h0
  obtain ⟨f, κ, c, K, hK, h⟩ := h.resolve_left (ofTen_ne_zero.2 h0)
  obtain ⟨φ, K', hφ, hK', H⟩ := exists_kernelMap_eq_kernelMap_evalNew p₀ hK a₀ x₀
  rw [stepBy_unit] at h
  have hR : R = _ := (congrFun (congrFun h default) default).trans (H _)
  refine ⟨_, _, φ, hφ, fun hz => h0 ?_, (congrArg (fun R => F.val (at' R y')) hR).trans_le (val_kernelMap_le_of_local F hK' _)⟩
  rw [hR]
  exact (congrArg (kernelImage K') hz).trans (kernelImage_zero _)

theorem evalNew_tens {yU : V' → P₀} {y : V → P₀ ⊕ J} {φ : J → (∀ p, legs X' X p) → ℚ}
    (hφ : LocalAtNew (Sum.elim (Sum.inl ∘ yU) y) φ) (a₀ : ∀ v, X' v) (U : (∀ v, X' v) → ℚ) (S : (∀ v, X v) → ℚ) :
    evalNew (Sum.elim (Sum.inl ∘ yU) y) φ (tens U S) = tens U (evalNew y (fun j x => φ j (glue a₀ x)) S) := by
  classical
  funext x
  simp only [evalNew, tens, sum_legs, mul_sum]
  rw [sum_eq_single (fun v => x (.inl v)) (fun a _ ha => sum_eq_zero fun b _ => ?_) (by simp)]
  · refine sum_congr rfl fun b _ => ?_
    have e : ∀ j, φ j (glue (fun v => x (.inl v)) b) = φ j (glue a₀ b) := fun j => hφ j _ _ fun v hv => by
      rcases v with v | v
      exacts [absurd hv Sum.inl_ne_inr, rfl]
    simp only [e, glue_inl, glue_inr, Sum.forall, implies_true, true_and, Sum.elim_inr, mul_ite, mul_zero]
    rw [mul_left_comm]
  · exact ite_eq_right fun h => ha (funext fun v => h (.inl v) rfl)

theorem val_tens_eq_add (F : PFun P) {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (y : V → P)
    (y' : V' → P) : F.val (at' (tens S T) (Sum.elim y y')) = F.val (at' S y) + F.val (at' T y') :=
  F.sumElim (W := legs X X') S T hS hT (fun _ => .refl _) (fun _ => .refl _) (Sum.elim y y')

theorem img_split (F : PFun P₀) (p₀ : P₀) {E : Type} {Y : E → Type} [Fintype E] [DecidableEq E]
    [∀ v, Fintype (Y v)] {R : (∀ v, Y v) → ℚ} {yR : E → P₀} {U : (∀ v, X' v) → ℚ} {yU : V' → P₀}
    {T : Fam B Z W V X} {y : V → P₀ ⊕ J}
    (h : Img (Fam.ofTen B R) (Sum.inl ∘ yR) (familyTensor (Fam.ofTen B U) T) (Sum.elim (Sum.inl ∘ yU) y)) (h0 : R ≠ 0) :
    ∃ R' : (∀ v, X v) → ℚ, R' ≠ 0 ∧ Img (Fam.ofTen B R') (Sum.inl ∘ old p₀ y) T y ∧
      F.val (at' R yR) ≤ F.val (at' U yU) + F.val (at' R' (old p₀ y)) := by
  have h' : Img (familyTensor (Fam.ofTen B U) T) (Sum.elim (Sum.inl ∘ yU) y)
      (fun z w => tens U (T z w) : Fam B Z W _ _) (Sum.elim (Sum.inl ∘ yU) y) :=
    Img.reads (Equiv.punitProd Z) Prod.snd (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl
  obtain ⟨u, θ, φ, hφ, hne, hle⟩ := img_normal F p₀ (h.trans h') h0
  have hc : Fam.close (fun z w => tens U (T z w) : Fam B Z W _ _) u θ = tens U (T.close u θ) := by
    funext x
    simp only [Fam.close, tens, mul_sum, mul_left_comm]
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hne
  rw [hc, evalNew_tens hφ fun v => x₀ (.inl v)] at hne hle
  have hU : U ≠ 0 := fun hz => hne (by funext x; simp [tens, hz])
  have hR' : evalNew y (fun j x => φ j (glue (fun v => x₀ (.inl v)) x)) (T.close u θ) ≠ 0 :=
    fun hz => hne (by funext x; simp [tens, hz])
  refine ⟨_, hR', (img_evalNew p₀ (fun j x x' H => hφ j _ _ fun v hv => ?_) _).trans (Img.close u θ), ?_⟩
  · rcases v with v | v
    exacts [rfl, H v hv]
  · rw [← val_tens_eq_add F hU hR']
    refine hle.trans_eq (congrArg (fun y => F.val (at' _ y)) (funext fun v => ?_))
    rcases v with v | v <;> rfl

end AbcFoundations.Tiling.NodeObjects
