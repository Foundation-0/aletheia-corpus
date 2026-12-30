module

public import AbcConjecture.Foundations.Tiling.NodeObjects.Basic
public import AbcConjecture.Preliminaries.Tensor.SpectralPoints.ConeDuality

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.NodeObjects

structure Obj (P B : Type) : Type 1 where
  Z : Type
  W : Type
  V : Type
  X : V → Type
  [finZ : Fintype Z]
  [finW : Fintype W]
  [finV : Fintype V]
  [decV : DecidableEq V]
  [finX : ∀ v, Fintype (X v)]
  T : Fam B Z W V X
  y : V → P

attribute [instance] Obj.finZ Obj.finW Obj.finV Obj.decV Obj.finX

set_option linter.unusedSectionVars false
variable {B P : Type} [Fintype B] [DecidableEq B]

theorem familyTensor_add {Z W V Z' W' V' : Type} {X : V → Type} {X' : V' → Type} (U : Fam B Z' W' V' X')
    (S T : Fam B Z W V X) : familyTensor U (S + T) = familyTensor U S + familyTensor U T := by
  funext z w x; simp only [familyTensor, tens, Pi.add_apply, mul_add]

theorem img_scal_scal [Nonempty P] (c : ℚ) {c' : ℚ} (h : c' ≠ 0) (y : Empty → P) : Img (scal B c) y (scal B c') y :=
  Img.of_labelEquiv_kernel (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (K := fun _ _ => c / c')
    (LocAt.loc (p := Classical.arbitrary P) fun _ _ _ _ _ _ => rfl) fun _ _ _ => by
      simp [scal, Fam.ofTen, kernelImage, h]

namespace Obj

instance instMul : Mul (Obj P B) :=
  ⟨fun S T => ⟨S.Z × T.Z, S.W × T.W, S.V ⊕ T.V, legs S.X T.X, familyTensor S.T T.T, Sum.elim S.y T.y⟩⟩

instance instOne : One (Obj P B) := ⟨⟨Unit, Unit, Empty, fun _ => Unit, scal B 1, Empty.elim⟩⟩

abbrev re (S : Obj P B) (T : Fam B S.Z S.W S.V S.X) : Obj P B := ⟨S.Z, S.W, S.V, S.X, T, S.y⟩

def IsImageOf (S T : Obj P B) : Prop := Img S.T S.y T.T T.y

def size (S : Obj P B) : ℕ := Fintype.card ((B → S.Z) × (B → S.W) × ∀ v, S.X v)

variable {S T U : Obj P B}

theorem IsImageOf.trans (h : S.IsImageOf T) (h' : T.IsImageOf U) : S.IsImageOf U := Img.trans h h'
theorem IsImageOf.mul_left (h : S.IsImageOf T) (U : Obj P B) : (U * S).IsImageOf (U * T) := Img.familyTensor_left h
theorem le_comm (S T : Obj P B) : (S * T).IsImageOf (T * S) := Img.familyTensor_comm
theorem IsImageOf.mul_right (h : S.IsImageOf T) (U : Obj P B) : (S * U).IsImageOf (T * U) := Img.familyTensor_right h

theorem le_assoc (S T U : Obj P B) : (S * T * U).IsImageOf (S * (T * U)) :=
  Img.reads (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
    (g := fun a => glue (fun v => a (.inl (.inl v))) (glue (fun v => a (.inl (.inr v))) fun v => a (.inr v)))
    (fun v a a' H => by
      rcases v with v | v | v
      exacts [H (.inl (.inl v)) rfl, H (.inl (.inr v)) rfl, H (.inr v) rfl])
    fun _ _ _ => mul_assoc ..

theorem le_assoc' (S T U : Obj P B) : (S * (T * U)).IsImageOf (S * T * U) :=
  (le_comm ..).trans <| ((le_comm T U).mul_right S).trans <| (le_assoc U T S).trans <|
    (le_comm ..).trans ((le_comm T S).mul_right U)

theorem le_swap (S T U : Obj P B) : (S * (T * U)).IsImageOf (T * (S * U)) :=
  (le_assoc' ..).trans (((le_comm S T).mul_right U).trans (le_assoc ..))

theorem mul_one_le (S : Obj P B) : (S * 1).IsImageOf S :=
  Img.reads (Equiv.prodPUnit _) Prod.fst (g := fun a v => a (.inl v)) (fun v _ _ H => H (.inl v) rfl)
    fun _ _ _ => mul_one _

theorem le_mul_one (S : Obj P B) : S.IsImageOf (S * 1) :=
  Img.reads (Equiv.prodPUnit _).symm (fun w => (w, ())) (g := fun a => glue a fun _ => ())
    (fun v a a' H => by rcases v with v | v; exacts [H v rfl, rfl]) fun _ _ _ => (mul_one _).symm

theorem one_mul_le (S : Obj P B) : (1 * S).IsImageOf S := (le_comm ..).trans (mul_one_le S)
theorem le_one_mul (S : Obj P B) : S.IsImageOf (1 * S) := (le_mul_one S).trans (le_comm ..)

theorem entry_le_one [Nonempty P] (S : Obj P B) (i c) : (S.re (entry i c)).IsImageOf 1 :=
  (img_entry_scal i c S.y Empty.elim).trans (img_scal_scal c one_ne_zero _)

theorem one_le [Nonempty P] (h : S.T ≠ 0) : IsImageOf 1 S :=
  let ⟨z, w, x, h⟩ := fam_ne_zero.1 h
  (img_scal_scal 1 h _).trans (img_scal_entry S.T S.y Empty.elim z w x)

end Obj

structure Mono (f : Obj P B → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ f S
  mono : ∀ S T, S.IsImageOf T → f S ≤ f T
  add : ∀ (S : Obj P B) (T T' : Fam B S.Z S.W S.V S.X), f (S.re (T + T')) ≤ f (S.re T) + f (S.re T')

theorem Mono.congr {f : Obj P B → ℝ} (h : Mono f) {S T : Obj P B} (h1 : S.IsImageOf T) (h2 : T.IsImageOf S) : f S = f T :=
  le_antisymm (h.mono _ _ h1) (h.mono _ _ h2)

theorem Mono.le_size [Nonempty P] {f : Obj P B → ℝ} (h : Mono f) (S : Obj P B) : f S ≤ (S.size + 1) * f 1 := by
  classical
  have key : ∀ t : Finset ((B → S.Z) × (B → S.W) × ∀ v, S.X v),
      f (S.re (∑ i ∈ t, entry i (S.T i.1 i.2.1 i.2.2))) ≤ (t.card + 1) * f 1 := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using h.mono (S.re 0) 1 Img.zero
    | insert i t hi ih =>
      rw [sum_insert hi, card_insert_of_notMem hi]
      have := h.mono _ _ (S.entry_le_one i (S.T i.1 i.2.1 i.2.2))
      refine (h.add ..).trans ?_
      push_cast; linarith
  have := key univ
  rwa [← sum_entry] at this

theorem cone_mono [Nonempty P] : SpectralPoints.Cone (fun S : Obj P B => (S.size + 1 : ℝ)) {f | Mono f} where
  closed := by
    have : {f : Obj P B → ℝ | Mono f} = (⋂ S, {f | 0 ≤ f S}) ∩ ((⋂ S, ⋂ T, ⋂ _ : Obj.IsImageOf S T, {f | f S ≤ f T}) ∩
        ⋂ S : Obj P B, ⋂ T, ⋂ T', {f | f (S.re (T + T')) ≤ f (S.re T) + f (S.re T')}) := by
      ext f
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
    rw [this]
    exact (isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)).inter <|
      (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)).inter <|
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
  add f hf g hg := ⟨fun S => add_nonneg (hf.1 S) (hg.1 S), fun S T h => add_le_add (hf.2 S T h) (hg.2 S T h),
    fun S T T' => by have := hf.3 S T T'; have := hg.3 S T T'; simp only [Pi.add_apply]; linarith⟩
  smul f hf a ha := ⟨fun S => mul_nonneg ha (hf.1 S), fun S T h => mul_le_mul_of_nonneg_left (hf.2 S T h) ha,
    fun S T T' => (mul_le_mul_of_nonneg_left (hf.3 S T T') ha).trans_eq (mul_add ..)⟩
  tr f hf U := ⟨fun S => hf.1 _, fun S T h => hf.2 _ _ (h.mul_left U), fun S T T' => by
    have := hf.3 (U * S) (familyTensor U.T T) (familyTensor U.T T')
    rwa [← familyTensor_add] at this⟩
  comm f hf S T U := Mono.congr hf (Obj.le_swap ..) (Obj.le_swap ..)
  one f hf S := Mono.congr hf S.mul_one_le S.le_mul_one
  bd f hf U := ⟨hf.1 U, Mono.le_size hf U⟩

theorem exists_nfun [Nonempty P] {G : ℝ} (hG : 0 < G) {g : Obj P B → ℝ} (h : Mono g) (h1 : g 1 = 1)
    (hm : ∀ S U, g (S * U) = g S * g U) :
    ∃ ψ : NodeObjectPoint P B G, ∀ S : Obj P B, S.T ≠ 0 → ψ.val S.T S.y = G * Real.log (g S) := by
  classical
  have pos : ∀ S : Obj P B, S.T ≠ 0 → 0 < g S := fun S hS =>
    zero_lt_one.trans_le (h1 ▸ h.mono _ _ (Obj.one_le hS))
  have img : ∀ S T : Obj P B, S.IsImageOf T → S.T ≠ 0 →
      (if S.T = 0 then 0 else G * Real.log (g S)) ≤ if T.T = 0 then 0 else G * Real.log (g T) := fun S T H hS => by
    rw [ite_eq_right hS, ite_eq_right (Img.ne_zero H hS)]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (pos S hS) (h.mono _ _ H)) hG.le
  refine ⟨⟨fun T y => if T = 0 then 0 else G * Real.log (g ⟨_, _, _, _, T, y⟩), fun y => ite_eq_left rfl,
    fun y H hS => img ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, y⟩ (Img.of_res H) hS,
    fun y H hS => img ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, y⟩ (Img.of_step H) hS, ?_, ?_, ?_, ?_⟩,
    fun S hS => ite_eq_right hS⟩
  · intro Z W Z' W' V X X' _ _ _ _ _ _ _ _ S T y hS hT
    rw [ite_eq_right hS, ite_eq_right hT, ite_eq_right (kronecker_ne_zero_of_ne_zero hS hT), ← mul_add,
      ← Real.log_mul (pos _ hS).ne' (pos _ hT).ne', ← hm]
    exact congrArg (fun a => G * Real.log a) (h.congr (img_product_familyTensor S T y) (img_familyTensor_product S T y))
  · intro Z W V V' X _ _ _ _ _ _ _ f T y hT
    exact le_antisymm (img ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, _⟩ (img_push f T y) ((img_of_push f T y).ne_zero hT))
      (img ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, y⟩ (img_of_push f T y) hT)
  · intro V X _ _ _ T y hy
    split_ifs with hT
    · rfl
    obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := by
      rcases isEmpty_or_nonempty V with _ | ⟨⟨v⟩⟩
      exacts [⟨Classical.arbitrary P, fun v => isEmptyElim v⟩, ⟨y v, fun u => hy u v⟩]
    have : Obj.IsImageOf ⟨_, _, _, _, Fam.ofTen B T, y⟩ 1 :=
      Img.of_labelEquiv_kernel (T := scal B 1) (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (K := fun a _ => T a)
        (LocAt.loc (p := p) fun a a' _ _ H _ => congrArg T (funext fun v => H v (hp v))) fun _ _ _ => by
          simp [scal, Fam.ofTen, kernelImage]
    rw [h.congr this (Obj.one_le hT), h1, Real.log_one, mul_zero]
  · intro Z W V X _ _ _ _ _ S T y hS hT hST
    have e : ∀ U : Fam B Z W V X, U ≠ 0 → Real.exp ((if U = 0 then 0 else G * Real.log (g ⟨_, _, _, _, U, y⟩)) / G) =
        g ⟨_, _, _, _, U, y⟩ := fun U hU => by
      rw [ite_eq_right hU, mul_div_cancel_left₀ _ hG.ne', Real.exp_log (pos _ hU)]
    rw [e _ hS, e _ hT, e _ hST]
    exact h.add ⟨_, _, _, _, S, y⟩ S T

end AbcFoundations.Tiling.NodeObjects
