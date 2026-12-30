module

public import AbcConjecture.Foundations.Tiling.FormalSums.Maps

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.FormalSums
open Flat (V1)

structure Hid : Type 1 where
  L : Type
  X : L → Type
  [finL : Fintype L]
  [decL : DecidableEq L]
  [finX : ∀ l, Fintype (X l)]
  d : L → E2
  wt : ∀ l, X l → ℝ
  blank : ∀ l, X l
  wt_blank : ∀ l, wt l (blank l) = 0

attribute [instance] Hid.finL Hid.decL Hid.finX

inductive Leg (L : Type) : Type
  | o | z | t
  | hid (l : L)
  deriving DecidableEq

namespace Leg
variable {L : Type}

def equiv (L : Type) : Option (Option (Option L)) ≃ Leg L where
  toFun | none => o | some none => z | some (some none) => t | some (some (some l)) => hid l
  invFun | o => none | z => some none | t => some (some none) | hid l => some (some (some l))
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl

instance instFintype [Fintype L] : Fintype (Leg L) := Fintype.ofEquiv _ (equiv L)

@[to_additive]
theorem prod_eq [Fintype L] {M : Type} [CommMonoid M] (f : Leg L → M) :
    ∏ v, f v = f o * f z * f t * ∏ l, f (hid l) := by
  rw [← (equiv L).prod_comp]
  simp only [Fintype.prod_option, mul_assoc]
  rfl

@[reducible] def fam (O Z K : Type) (X : L → Type) : Leg L → Type := Leg.rec O Z K X

def tuple {O Z K : Type} {X : L → Type} (a : O) (b : Z) (k : K) (x : ∀ l, X l) : ∀ v, fam O Z K X v :=
  Leg.rec a b k x

def letters (O Z K : Type) (X : L → Type) : O × Z × K × (∀ l, X l) ≃ ∀ v, fam O Z K X v where
  toFun p := tuple p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun x := (x o, x z, x t, fun l => x (hid l))
  left_inv _ := rfl
  right_inv x := by funext v; cases v <;> rfl

theorem exists_tuple {O Z K : Type} {X : L → Type} (x : ∀ v, fam O Z K X v) : ∃ a b k y, x = tuple a b k y :=
  ⟨_, _, _, _, ((letters O Z K X).right_inv x).symm⟩

end Leg

def Hid.place (H : Hid) (h s : ℝ) : Leg H.L → E2 := Leg.rec 0 !₂[0, h] !₂[0, s] H.d

structure Sm (H : Hid) (K : Type) : Type 1 where
  O : Type
  Z : Type
  [finO : Fintype O]
  [finZ : Fintype Z]
  T : O → Z → K → (∀ l, H.X l) → ℚ
  w : O → ℝ

attribute [instance] Sm.finO Sm.finZ

namespace Sm
variable {H : Hid} {K : Type} [Fintype K]

@[reducible] def toWeightedTensor (A : Sm H K) (h s : ℝ) : WeightedPlacedTensor where
  V := Leg H.L
  X := Leg.fam A.O A.Z K H.X
  finX := Leg.rec A.finO A.finZ inferInstance H.finX
  T x := A.T (x .o) (x .z) (x .t) fun l => x (.hid l)
  y := H.place h s
  wt := Leg.rec A.w (fun _ => 0) (fun _ => 0) H.wt
  w0 := 0

variable {A B C : Sm H K} {h s G : ℝ}

theorem tot_tuple (A : Sm H K) (h s : ℝ) (a b k x) :
    (A.toWeightedTensor h s).tot (Leg.tuple a b k x) = A.w a + ∑ l, H.wt l (x l) := by
  have : (A.toWeightedTensor h s).tot (Leg.tuple a b k x) = A.w a + 0 + 0 + ∑ l, H.wt l (x l) + 0 :=
    congrArg (· + (0 : ℝ)) (Leg.sum_eq _)
  simpa using this

theorem tot_blank (A : Sm H K) (h s : ℝ) (a b k) : (A.toWeightedTensor h s).tot (Leg.tuple a b k H.blank) = A.w a := by
  simp [tot_tuple, H.wt_blank]

def Res (A B : Sm H K) : Prop :=
  ∃ (P : A.O → B.O → ℚ) (Q : A.Z → B.Z → ℚ),
    (∀ a b k x, A.T a b k x = ∑ a', ∑ b', P a a' * Q b b' * B.T a' b' k x) ∧ ∀ a a', P a a' ≠ 0 → A.w a ≤ B.w a'

theorem Res.img (hr : A.Res B) (h s : ℝ) : (A.toWeightedTensor h s).Img (B.toWeightedTensor h s) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  let M : Leg H.L → (∀ v, (A.toWeightedTensor h s).X v) → (∀ v, (B.toWeightedTensor h s).X v) → ℚ := fun v x x' =>
    Leg.rec (P (x .o) (x' .o)) (Q (x .z) (x' .z)) (if x' .t = x .t then 1 else 0)
      (fun l => if x' (.hid l) = x (.hid l) then 1 else 0) v
  have key : ∀ a b k x a' b' k' x', ∏ v, M v (Leg.tuple a b k x) (Leg.tuple a' b' k' x') =
      if k' = k ∧ x' = x then P a a' * Q b b' else 0 := fun a b k x a' b' k' x' => by
    rw [Leg.prod_eq]
    change P a a' * Q b b' * (if k' = k then 1 else 0) * ∏ l, (if x' l = x l then (1 : ℚ) else 0) = _
    rw [prod_ite_zero]
    by_cases hk : k' = k <;> simp [hk, funext_iff]
  refine WeightedPlacedTensor.Step.img (step_of_places (H.place h s) M ?_ ?_ ?_)
  · rintro (_ | _ | _ | l) x₁ x₂ x₁' x₂' e e'
    · simp only [M, e .o rfl, e' .o rfl]
    · simp only [M, e .z rfl, e' .z rfl]
    · simp only [M, e .t rfl, e' .t rfl]
    · simp only [M, e (.hid l) rfl, e' (.hid l) rfl]
  · intro x
    obtain ⟨a, b, k, x, rfl⟩ := Leg.exists_tuple x
    refine (hT a b k x).trans (Eq.trans ?_ (@Equiv.sum_comp _ _ _ _ (_) _ (Leg.letters B.O B.Z K H.X) _))
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun a' _ => sum_congr rfl fun b' _ => ?_
    change _ = ∑ k', ∑ x', (∏ v, M v (Leg.tuple a b k x) (Leg.tuple a' b' k' x')) * B.T a' b' k' x'
    simp [key, ite_and]
  · intro x x' _ h1
    obtain ⟨a, b, k, x, rfl⟩ := Leg.exists_tuple x
    obtain ⟨a', b', k', x', rfl⟩ := Leg.exists_tuple x'
    rw [key] at h1
    obtain ⟨⟨rfl, rfl⟩, h2⟩ := ite_ne_right_iff.1 h1
    rw [tot_tuple, tot_tuple]
    exact add_le_add_left (hw _ _ (left_ne_zero_of_mul h2)) _

omit [Fintype K] in
theorem Res.of_maps (f : A.O → B.O) (g : A.Z → B.Z) (hT : ∀ a b, A.T a b = B.T (f a) (g b))
    (hw : ∀ a, A.w a ≤ B.w (f a)) : A.Res B := by
  classical
  refine ⟨fun a a' => if a' = f a then 1 else 0, fun b b' => if b' = g b then 1 else 0, fun a b k x => ?_,
    fun a a' h => ?_⟩
  · simp [hT, ite_mul]
  · rw [(ite_ne_right_iff.1 h).1]
    exact hw a

@[reducible] def add (A B : Sm H K) : Sm H K where
  O := A.O ⊕ B.O
  Z := A.Z ⊕ B.Z
  T | .inl a, .inl b => A.T a b
    | .inr a, .inr b => B.T a b
    | _, _ => 0
  w := Sum.elim A.w B.w

@[inherit_doc] scoped infixr:65 " ⊞ " => Sm.add

omit [Fintype K] in
theorem Res.add_right (hr : A.Res B) (C : Sm H K) : (A ⊞ C).Res (B ⊞ C) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  refine ⟨Sum.elim (fun a => Sum.elim (P a) 0) fun c => Sum.elim 0 fun c' => if c' = c then 1 else 0,
    Sum.elim (fun b => Sum.elim (Q b) 0) fun c => Sum.elim 0 fun c' => if c' = c then 1 else 0, ?_, ?_⟩
  · intro a b k x
    simp only [Fintype.sum_sum_type]
    rcases a with a | a <;> rcases b with b | b <;> simp [hT]
  · rintro (a | a) (a' | a') h
    · exact hw a a' h
    · exact absurd rfl h
    · exact absurd rfl h
    · rw [(ite_ne_right_iff.1 h).1]
      exact le_rfl

omit [Fintype K] in
theorem res_comm (A B : Sm H K) : (A ⊞ B).Res (B ⊞ A) :=
  .of_maps Sum.swap Sum.swap (by rintro (_ | _) (_ | _) <;> rfl) (by rintro (_ | _) <;> exact le_rfl)

omit [Fintype K] in
theorem res_assoc (A B C : Sm H K) : ((A ⊞ B) ⊞ C).Res (A ⊞ B ⊞ C) :=
  .of_maps (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _) (by rintro ((_ | _) | _) ((_ | _) | _) <;> rfl)
    (by rintro ((_ | _) | _) <;> exact le_rfl)

omit [Fintype K] in
theorem res_assoc' (A B C : Sm H K) : (A ⊞ B ⊞ C).Res ((A ⊞ B) ⊞ C) :=
  .of_maps (Equiv.sumAssoc _ _ _).symm (Equiv.sumAssoc _ _ _).symm (by rintro (_ | _ | _) (_ | _ | _) <;> rfl)
    (by rintro (_ | _ | _) <;> exact le_rfl)

omit [Fintype K] in
theorem res_left (A B : Sm H K) : A.Res (A ⊞ B) := .of_maps .inl .inl (fun _ _ => rfl) fun _ => le_rfl

end Sm
end AbcFoundations.Tiling.FormalSums
