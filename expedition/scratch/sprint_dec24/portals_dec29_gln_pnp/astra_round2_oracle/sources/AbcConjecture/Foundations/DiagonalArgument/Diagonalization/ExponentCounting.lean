module

public import AbcConjecture.Foundations.DiagonalArgument.Nets.Size
import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.ExponentCounting.GroupedLookup
import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.ExponentCounting.CountingNet

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

@[reducible] def Val.signedMonomialMenu (r b D : ℕ) : Val := ⟨b + 2, Fin r, Fin.val, fun _ v =>
  (if v 0 = 0 then 0 else if v 1 = 0 then 1 else -1, (nv (fun k : Fin b => v k.succ.succ) : ℤ) - D)⟩

theorem compile {V : Val} {T s α r b D : ℕ} {ι I : Type} {Φ : I → (Bits T → ι → F) → WeightRing} (hV : V.IsBoundedValues D 0 r)
    (h1 : card V.Tb * 2 ^ V.a ≤ 2 ^ b) (h2 : 2 * D < 2 ^ b) (h : @HasAdviceCoverNet V _ _ _ s α Φ) :
    @HasAdviceCoverNet (Val.signedMonomialMenu r b D) _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ := by
  have reads : (Val.signedMonomialMenu r b D).Reads V ((Val.signedMonomialMenu (r + 1) b D).φ (0 : Fin (r + 1))) (monoCode b D) :=
    ⟨fun t => ⟨(⟨V.var t, (hV t).2.1⟩ : Fin r), Function.Embedding.refl _, rfl, fun _ => rfl⟩,
      fun t v => monoCode_read h2 ((hV t).2.2 v)⟩
  exact HasAdviceCoverNet.compile_of_reads reads h1 (Fintype.card_fin _) h

private lemma weight_factor_eq_zero_or_signed_monomial {r b D : ℕ} (h4 : D ≤ 2 ^ b) (f : @Fac (Val.signedMonomialMenu (r + 1) b D)) :
    ∃ (j : Fin (r + 1)) (sg : (Fin 3 ⊕ Fin (b + 2) → F) → SignType) (nb : (Fin 3 ⊕ Fin (b + 2) → F) → Fin (b + 1) → F),
      IsTableFreeNet 1 (fun x => (sg x : WeightRing)) ∧
      (∀ k, IsTableFreeNet 1 fun x : (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit → F => ind (x (.inr ()) = nb (fun t => x (.inl t)) k)) ∧
      (∀ x, nv (nb x) ≤ 2 ^ b) ∧ ∀ x, @Fac.ev (Val.signedMonomialMenu (r + 1) b D) f x =
        AddMonoidAlgebra.single (Finsupp.single (j : ℕ) ((nv (nb x) : ℤ) - D)) (sg x : ℤ) := by
  let _ := Val.nil
  let R := Fin 3 ⊕ Fin (b + 2)
  have hD : nv (vn (b + 1) D) = D := nv_vn_of_lt_two_pow (by have := Nat.two_pow_pos b; omega)
  rcases f with s | ⟨j, γ, l⟩
  · refine ⟨0, fun x => s fun t => x (.inl t), fun _ => vn (b + 1) D, ?_,
      fun k => isPlainNet_one_ind (ι := R ⊕ Unit) (Lit.var (.inr ())) (Lit.const 0) (Lit.const 0)
        fun o _ _ => o = vn (b + 1) D k, fun _ => hD.trans_le h4, fun x => ?_⟩
    · refine plainNet_congr (IsPlainNet.val (Lit.var (.inl 0)) (Lit.var (.inl 1)) (Lit.var (.inl 2))
        fun p q o => (s ![p, q, o] : WeightRing)) fun x => ?_
      exact congrArg (fun v => (s v : WeightRing)) (funext fun t => by fin_cases t <;> rfl)
    · simp only [Fac.ev, Sum.elim_inl, hD, sub_self, Finsupp.single_zero]
      generalize s _ = σ
      cases σ
      exacts [by simp, by simp [AddMonoidAlgebra.single_neg, AddMonoidAlgebra.one_def], rfl]
  · let sg : F → F → F → SignType := fun g p q =>
      if γ g = 1 then (if l 0 p = 0 then 0 else if l 1 q = 0 then 1 else -1) else 1
    let num : (R → F) → Fin b → F := fun x k => l k.succ.succ (x (.inr k.succ.succ))
    refine ⟨j, fun x => sg (x (.inl 0)) (x (.inr 0)) (x (.inr 1)),
      fun x k => if γ (x (.inl 0)) = 1 then pad (b + 1) (num x) k else vn (b + 1) D k,
      IsPlainNet.val (Lit.var _) (Lit.var _) (Lit.var _) fun g p q => (sg g p q : WeightRing),
      fun k => isPlainNet_one_ind (ι := R ⊕ Unit) (Lit.var (.inr ())) (Lit.var (.inl (.inl 0)))
        (literal_pad₂ (a := fun x => num fun t => x (.inl t)) (fun i => (Lit.var _).map (l i.succ.succ)) k)
        fun o g p => o = if γ g = 1 then p else vn (b + 1) D k, fun x => ?_, fun x => ?_⟩
    · by_cases hg : γ (x (.inl 0)) = 1 <;> simp only [hg, ite_true, ite_false]
      exacts [(nv_pad_eq b.le_succ _).trans_le (nv_lt_two_pow _).le, hD.trans_le h4]
    · by_cases hg : γ (x (.inl 0)) = 1 <;> simp only [Fac.ev, Sum.elim_inr, sg, hg, ite_true, ite_false]
      · rw [show (fun k => pad (b + 1) (num x) k) = pad (b + 1) (num x) from rfl, nv_pad_eq b.le_succ]; rfl
      · rw [show (fun k => vn (b + 1) D k) = vn (b + 1) D from rfl, hD, sub_self, Finsupp.single_zero]; rfl

theorem counter {T s α r b D w h₀ : ℕ} {H : ℕ → ℕ} {ι I : Type} {Φ : I → (Bits T → ι → F) → WeightRing} (hr : 1 ≤ r)
    (h0 : H 0 = h₀ * 2 ^ T + 1) (h1 : H (r - 1) = H 0) (h2 : ∀ j, H j < 2 ^ w) (h3 : (s + 1) * 2 ^ (b + T) + D < 2 ^ w)
    (h4 : D ≤ 2 ^ b) (h : @HasAdviceCoverNet (Val.signedMonomialMenu r b D) _ _ _ s α Φ) :
    ∃ Ψ : I → (Bits T → ι → F) → ℤ, @HasAdviceCoverNet Val.nil _ _ _
      (10 ^ 5 * (s * (b + 1) + r * (T + r + 1) * (w + r + 1) + h₀)) (α + T) (fun i x => (Ψ i x : WeightRing)) ∧
      ∀ i x, (Ψ i x : ℚ) = 2 ^ H 0 * kept H r (xp (Finsupp.single 0 (H 0)) * Φ i x) := by
  let _ := Val.nil
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  choose j sg nb c1 c2 c3 c4 using weight_factor_eq_zero_or_signed_monomial (r := r) h4
  have hw : 0 < w := Nat.pos_of_ne_zero fun e => by have := h2 0; rw [e, h0] at this; omega
  have hm : 2 ^ T * (s * 2 ^ b) < 2 ^ w := by
    refine lt_of_le_of_lt ?_ h3
    rw [pow_add]; nlinarith [Nat.zero_le (2 ^ b * 2 ^ T)]
  obtain ⟨Ψ, k1, k2⟩ := ExponentCounting₂.counter_of (r := r) (V := Val.signedMonomialMenu (r + 1) b D) h1 h0 hw hm h4 ⟨j, sg, nb, c1, c2, c3⟩ c4 h
  refine ⟨Ψ, k1.mono ?_ le_rfl fun _ _ => rfl, k2⟩
  have a1 : s * (b + 1 + 1) ≤ 3 * (s * (b + 1)) := by
    rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have a2 : (r + 1) * (T + r + 5) * (w + 1) ≤ 3 * ((r + 1) * (T + (r + 1) + 1) * (w + (r + 1) + 1)) := by
    rw [← mul_assoc, mul_left_comm]
    gcongr <;> omega
  omega

end
end AbcFoundations.Diagonal
