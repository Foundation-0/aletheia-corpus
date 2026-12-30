module

public import AbcConjecture.Foundations.Tiling.NodeObjects.SubadditiveCone
public import AbcConjecture.Foundations.Tiling.NodeObjects.NormalForm

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.NodeObjects
set_option linter.unusedSectionVars false
variable {B P₀ J : Type} [Fintype B] [DecidableEq B] [Fintype J] {G : ℝ}

def emb (B J : Type) (R : Placed P₀) : Obj (P₀ ⊕ J) B := ⟨Unit, Unit, R.V, R.X, Fam.ofTen B R.T, Sum.inl ∘ R.y⟩

structure Bounds (F : PFun P₀) (𝒲 : Set (Obj (P₀ ⊕ J) B × ℝ)) : Prop where
  one : ∃ w ∈ 𝒲, w.1.T ≠ 0 ∧ w.2 ≤ 0
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, ∃ w'' ∈ 𝒲, (w.1 * w'.1).IsImageOf w''.1 ∧ w''.2 ≤ w.2 + w'.2
  bound : ∀ w ∈ 𝒲, ∀ R : Placed P₀, R.T ≠ 0 → (emb B J R).IsImageOf w.1 → F.val R ≤ w.2

def vals (F : PFun P₀) (G : ℝ) (𝒲 : Set (Obj (P₀ ⊕ J) B × ℝ)) (U : Obj (P₀ ⊕ J) B) : Set ℝ :=
  {r | ∃ R : Placed P₀, ∃ w ∈ 𝒲, R.T ≠ 0 ∧ (emb B J R).IsImageOf (U * w.1) ∧
    r = Real.exp (F.val R / G) * Real.exp (-w.2 / G)}

def start (F : PFun P₀) (G : ℝ) (𝒲 : Set (Obj (P₀ ⊕ J) B × ℝ)) (U : Obj (P₀ ⊕ J) B) : ℝ := sSup (vals F G 𝒲 U)

theorem fam_unit {V : Type} {X : V → Type} (T : Fam B Unit Unit V X) : T = Fam.ofTen B (T default default) :=
  funext fun z => funext fun w => by rw [Subsingleton.elim z default, Subsingleton.elim w default]; rfl

theorem familyTensor_sum_left {Z W V Z' W' V' ι : Type} {X : V → Type} {X' : V' → Type} (s : Finset ι)
    (T : ι → Fam B Z W V X) (U : Fam B Z' W' V' X') : familyTensor (∑ i ∈ s, T i) U = ∑ i ∈ s, familyTensor (T i) U := by
  funext z w x; simp only [familyTensor, tens, Finset.sum_apply, sum_mul]

theorem familyTensor_add_left {Z W V Z' W' V' : Type} {X : V → Type} {X' : V' → Type} (S T : Fam B Z W V X)
    (U : Fam B Z' W' V' X') : familyTensor (S + T) U = familyTensor S U + familyTensor T U := by
  funext z w x; simp only [familyTensor, tens, Pi.add_apply, add_mul]

variable {F : PFun P₀} {𝒲 : Set (Obj (P₀ ⊕ J) B × ℝ)} (p₀ : P₀) (hG0 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G) (h𝒲 : Bounds F 𝒲)

theorem start_nonneg (U : Obj (P₀ ⊕ J) B) : 0 ≤ start F G 𝒲 U :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, h⟩ => h ▸ by positivity

theorem start_le {U : Obj (P₀ ⊕ J) B} {a : ℝ} (ha : 0 ≤ a) (h : ∀ R : Placed P₀, ∀ w ∈ 𝒲, R.T ≠ 0 →
    (emb B J R).IsImageOf (U * w.1) → Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ a) : start F G 𝒲 U ≤ a :=
  Real.sSup_le (fun _ ⟨R, w, hw, h0, H, e⟩ => e ▸ h R w hw h0 H) ha

include p₀ hG0 hG h𝒲

theorem bddAbove_vals (U : Obj (P₀ ⊕ J) B) : BddAbove (vals F G 𝒲 U) := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine ⟨Real.exp (Real.log U.size), ?_⟩
  rintro _ ⟨R, w, hw, h0, H, rfl⟩
  have H' : Img (Fam.ofTen B R.T) (Sum.inl ∘ R.y) (familyTensor U.T w.1.T) (Sum.elim U.y w.1.y) := H
  rw [sum_entry U.T, familyTensor_sum_left] at H'
  obtain ⟨S, hS, H'⟩ := H'.sum_split
  have hR : R.T = ∑ i, S i default default :=
    (congrFun (congrFun hS default) default).trans (by simp only [Finset.sum_apply])
  have key := F.sum_le (fun i => S i default default) R.y (s := w.2) (fun i hi => h𝒲.bound w hw
    (at' (S i default default) R.y) hi (Obj.IsImageOf.trans (T := U.re (entry i _) * w.1) (by
      have := H' i
      rwa [fam_unit (S i)] at this) (((U.entry_le_one i _).mul_right _).trans w.1.one_mul_le))) (hR ▸ h0)
  rw [← hR] at key
  rw [← Real.exp_add, Real.exp_le_exp, ← add_div, div_le_iff₀ hG0]
  have := mul_le_mul_of_nonneg_right (hG _ R.y) (Real.log_natCast_nonneg U.size)
  have e : F.val R ≤ w.2 + F.g R.y * Real.log U.size := key
  linarith

theorem le_start {U : Obj (P₀ ⊕ J) B} (R : Placed P₀) {w} (hw : w ∈ 𝒲) (h0 : R.T ≠ 0) (H : (emb B J R).IsImageOf (U * w.1)) :
    Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ start F G 𝒲 U :=
  le_csSup (bddAbove_vals p₀ hG0 hG h𝒲 U) ⟨R, w, hw, h0, H, rfl⟩

theorem mono_start : Mono (start F G 𝒲) where
  nonneg := start_nonneg
  mono S T h := start_le (start_nonneg T) fun R w hw h0 H => le_start p₀ hG0 hG h𝒲 R hw h0 (H.trans (h.mul_right _))
  add S T T' := by
    refine start_le (add_nonneg (start_nonneg _) (start_nonneg _)) fun R w hw h0 H => ?_
    have H' : Img (Fam.ofTen B R.T) (Sum.inl ∘ R.y) (familyTensor (T + T') w.1.T) (Sum.elim S.y w.1.y) := H
    rw [familyTensor_add_left] at H'
    obtain ⟨R₁, R₂, hR, H₁, H₂⟩ := H'.add_split
    rw [fam_unit R₁] at H₁
    rw [fam_unit R₂] at H₂
    have hR' : R.T = R₁ default default + R₂ default default := congrFun (congrFun hR default) default
    have b₁ := fun h => le_start p₀ hG0 hG h𝒲 (U := S.re T) (at' (R₁ default default) R.y) hw h H₁
    have b₂ := fun h => le_start p₀ hG0 hG h𝒲 (U := S.re T') (at' (R₂ default default) R.y) hw h H₂
    have e : F.val R = F.val (at' (R₁ default default + R₂ default default) R.y) :=
      congrArg (fun T => F.val (at' T R.y)) hR'
    rw [e]
    by_cases h₁ : R₁ default default = 0
    · rw [h₁, zero_add] at hR' ⊢
      exact le_add_of_nonneg_of_le (start_nonneg _) (b₂ (hR' ▸ h0))
    by_cases h₂ : R₂ default default = 0
    · rw [h₂, add_zero]
      exact le_add_of_le_of_nonneg (b₁ h₁) (start_nonneg _)
    have := mul_le_mul_of_nonneg_right (F.exp_add_le _ _ R.y (hG _ _) hG0 h₁ h₂) (Real.exp_pos (-w.2 / G)).le
    linarith [b₁ h₁, b₂ h₂]

theorem start_one : start F G 𝒲 1 = 1 := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine le_antisymm (start_le zero_le_one fun R w hw h0 H => ?_) ?_
  · rw [← Real.exp_add, Real.exp_le_one_iff, ← add_div]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [h𝒲.bound w hw R h0 (H.trans w.1.one_mul_le)]) hG0.le
  · obtain ⟨w, hw, h0, hs⟩ := h𝒲.one
    have H := (Obj.one_le h0).trans w.1.le_one_mul
    refine le_trans ?_ (le_start p₀ hG0 hG h𝒲 (at' (X := fun _ => Unit) (fun _ => 1) Empty.elim) hw
      (fun h => one_ne_zero (congrFun h default)) (Img.trans
        (Img.reads (.refl _) id (g := id) (fun v => v.elim) fun _ _ _ => rfl) H))
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (div_nonneg (F.nonneg _) hG0.le))
      (Real.one_le_exp (div_nonneg (neg_nonneg.2 hs) hG0.le))

theorem start_emb_le (A : Placed P₀) (U : Obj (P₀ ⊕ J) B) :
    start F G 𝒲 (emb B J A * U) ≤ Real.exp (F.val A / G) * start F G 𝒲 U := by
  refine start_le (mul_nonneg (Real.exp_pos _).le (start_nonneg _)) fun R w hw h0 H => ?_
  obtain ⟨R', h0', H', hle⟩ := img_split F p₀ (H.trans (Obj.le_assoc ..)) h0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_start p₀ hG0 hG h𝒲 (at' R' _) hw h0' H') (Real.exp_pos _).le)
  rw [← mul_assoc, ← Real.exp_add (F.val A / G), ← add_div]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hle hG0.le)) (Real.exp_pos _).le

theorem le_start_emb (A : Placed P₀) (hA : A.T ≠ 0) (U : Obj (P₀ ⊕ J) B) :
    Real.exp (F.val A / G) * start F G 𝒲 U ≤ start F G 𝒲 (emb B J A * U) := by
  rw [← le_div_iff₀' (Real.exp_pos _)]
  refine start_le (div_nonneg (start_nonneg _) (Real.exp_pos _).le) fun R w hw h0 H => ?_
  have H' : (emb B J (at' (tens A.T R.T) (Sum.elim A.y R.y))).IsImageOf (emb B J A * emb B J R) :=
    Img.reads (Equiv.prodPUnit _).symm (fun _ => ((), ())) (g := id) (fun v _ _ h => h v (by cases v <;> rfl))
      fun _ _ _ => rfl
  have := le_start p₀ hG0 hG h𝒲 _ hw (tens_ne_zero hA h0) (H'.trans ((H.mul_left _).trans (Obj.le_assoc' ..)))
  rwa [val_tens_eq_add F hA h0, add_div, Real.exp_add, mul_assoc, ← le_div_iff₀' (Real.exp_pos _)] at this

theorem start_bound {w} (hw : w ∈ 𝒲) (U : Obj (P₀ ⊕ J) B) :
    start F G 𝒲 (w.1 * U) ≤ Real.exp (w.2 / G) * start F G 𝒲 U := by
  refine start_le (mul_nonneg (Real.exp_pos _).le (start_nonneg _)) fun R w' hw' h0 H => ?_
  obtain ⟨w'', hw'', H', hs⟩ := h𝒲.mul w hw w' hw'
  have := le_start p₀ hG0 hG h𝒲 R hw'' h0
    (H.trans ((Obj.le_assoc ..).trans ((Obj.le_swap ..).trans (H'.mul_left U))))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le)
  rw [mul_left_comm, ← Real.exp_add (w.2 / G), ← add_div]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) hG0.le))
    (Real.exp_pos _).le

theorem exists_ext : ∃ ψ : NodeObjectPoint (P₀ ⊕ J) B G, ψ.Extends F id Sum.inl ∧ ∀ w ∈ 𝒲, w.1.T ≠ 0 →
    ψ.val w.1.T w.1.y ≤ w.2 := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  have hm := mono_start p₀ hG0 hG h𝒲
  have h1 : ∀ U, start F G 𝒲 (1 * U) = start F G 𝒲 U := fun U => hm.congr U.one_mul_le U.le_one_mul
  let R : Set (ℝ × Obj (P₀ ⊕ J) B × ℝ × Obj (P₀ ⊕ J) B) := {r |
    (∃ A : Placed P₀, r = (1, emb B J A, Real.exp (F.val A / G), 1)) ∨
    (∃ A : Placed P₀, A.T ≠ 0 ∧ r = (Real.exp (F.val A / G), 1, 1, emb B J A)) ∨
    ∃ w ∈ 𝒲, r = (1, w.1, Real.exp (w.2 / G), 1)}
  obtain ⟨g, ⟨hg, hR⟩, g1, gm⟩ := (cone_mono.cut R).mult (f := start F G 𝒲) ⟨hm, by
    rintro _ (⟨A, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨w, hw, rfl⟩) U <;> simp only [one_mul, h1]
    exacts [start_emb_le p₀ hG0 hG h𝒲 A U, le_start_emb p₀ hG0 hG h𝒲 A hA U, start_bound p₀ hG0 hG h𝒲 hw U]⟩
    (start_one p₀ hG0 hG h𝒲)
  obtain ⟨ψ, hψ⟩ := exists_nfun hG0 hg g1 gm
  refine ⟨ψ, fun T y => ?_, fun w hw h0 => ?_⟩
  · by_cases h0 : T = 0
    · rw [h0, ofTen_zero, ψ.zero, F.zero]
    have a := hR _ (.inl ⟨at' T y, rfl⟩) 1
    have b := hR _ (.inr (.inl ⟨at' T y, h0, rfl⟩)) 1
    simp only [gm, g1, one_mul, mul_one] at a b
    refine (hψ (emb B J (at' T y)) (ofTen_ne_zero.2 h0)).trans ?_
    rw [le_antisymm a b, Real.log_exp, mul_div_cancel₀ _ hG0.ne']
    rfl
  · have a := hR _ (.inr (.inr ⟨w, hw, rfl⟩)) 1
    simp only [gm, g1, one_mul, mul_one] at a
    have hp : 0 < g w.1 := zero_lt_one.trans_le (g1 ▸ Mono.mono hg _ _ (Obj.one_le h0))
    rw [hψ _ h0, ← le_div_iff₀' hG0, Real.log_le_iff_le_exp hp]
    exact a

end AbcFoundations.Tiling.NodeObjects
