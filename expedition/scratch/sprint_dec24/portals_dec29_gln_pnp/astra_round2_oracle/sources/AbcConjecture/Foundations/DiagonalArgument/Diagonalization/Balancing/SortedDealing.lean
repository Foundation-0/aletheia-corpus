module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Balancing.FunctionsOnGoodInputs
import AbcConjecture.Foundations.DiagonalArgument.Boxes.StableSort

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.nil

lemma deal_even (A C : Type) [Fintype A] [Fintype C] : ∃ f : A × C → ℕ, f.Injective ∧
    ∀ (v : A × C → ℕ) (M : ℕ), (∀ p, v p ≤ M) → (∀ p q, f p < f q → v p ≤ v q) →
      ∀ c, card C * ∑ a, v (a, c) ≤ ∑ p, v p + card C * M := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  refine ⟨fun p => finProdFinEquiv (e p.1, Fintype.equivFin C p.2), fun p q h => by
    simpa [Prod.ext_iff] using Fin.ext h, fun v M a b c => ?_⟩
  rw [Fintype.sum_prod_type_right, ← smul_eq_mul, ← smul_eq_mul, ← card_univ, ← sum_const, ← sum_const,
    ← sum_add_distrib]
  refine sum_le_sum fun c' _ => ?_
  rw [← e.symm.sum_comp, ← e.symm.sum_comp fun a => v (a, c')]
  have b := fun i j (h : i < j) => b (e.symm i, c) (e.symm j, c') (by
    have := Nat.mul_le_mul_left (card C) h
    have := (Fintype.equivFin C c).2
    simp [Nat.mul_succ] at *; omega)
  cases n with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    linarith [sum_le_sum fun (i : Fin n) (_ : i ∈ univ) => b i.castSucc i.succ i.castSucc_lt_succ,
      a (e.symm (.last n), c), (v (e.symm 0, c')).zero_le]

lemma Fn.sort {I Kv : Type} [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv] {h τ : ℕ}
    (ky : Fin h → Kv) (hn : 2 * card I ≤ 2 ^ τ) : ∃ σ : (I × Kv → F) → Equiv.Perm I,
    (∀ (x : I × Kv → F) (p q : I), p < q → nv (fun b => x (σ x p, ky b)) ≤ nv fun b => x (σ x q, ky b)) ∧
    Fn (3000 * (card I * (card Kv + 3 * τ + h + 4) * (τ + 1) ^ 2)) fun x (p : I × Kv) => x (σ x p.1, p.2) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I e
  obtain ⟨L, r, h1, h2, h3⟩ := stableSort_of_pairCheck (τ := τ) ky (show n + 1 ≤ _ by omega)
  let ρ : Bool × Fin (n + 1) × Kv ⊕ Fin (n + 1) × Fin τ → (I × Kv ⊕ I × Kv) ⊕ Fin (n + 1) × Fin τ :=
    Sum.map (fun p => cond p.1 (.inr (o p.2.1, p.2.2)) (.inl (o p.2.1, p.2.2))) id
  let σ := fun x : I × Kv → F => o.toEquiv.permCongr (Tuple.sort fun q => nv fun b => x (o q, ky b))
  refine ⟨σ, fun x p q l => Tuple.monotone_sort (fun q => nv fun b => x (o q, ky b)) (o.symm.strictMono l).le, ?_⟩
  have hp := isPlainNet_pairCheckIndicator (J := Bool × Fin (n + 1)) (Kt := Fin τ) (Kv := Kv) (N := 2 * card I) (k := τ)
    (b := card Kv + 3 * τ + h + 4) (by simp [e]) hn (by simp; omega)
  refine plainNet_congr (isPlainNet_mono (isPlainNet_sum ((plainNet_rename h2 ρ).mul (hp.comp fun i => (h1 i).ren ρ))) ?_) fun z => ?_
  · have := Nat.le_mul_of_pos_right (card I * (card Kv + 3 * τ + h + 4)) (pow_pos τ.succ_pos 2)
    simp only [Fintype.card_prod, Fintype.card_fin, e] at this ⊢
    nlinarith [Nat.zero_le (n * card Kv), Nat.zero_le (n * τ), Nat.zero_le (n * h)]
  refine (ind_congr ?_).trans ((h3 fun y => z (cond y.1 (.inr (o y.2.1, y.2.2)) (.inl (o y.2.1, y.2.2)))).trans
    (sum_congr rfl fun a _ => ?_))
  · rw [funext_iff, Prod.forall]
    exact o.surjective.forall.trans (by simp [σ])
  · congr <;> ext (_ | _) <;> rfl

lemma Fn.balanced {A C I Rc Sl : Type} [Fintype A] [Fintype C] [Fintype I] [Fintype Rc] [Fintype Sl] {N q τ : ℕ}
    (sw : A × C ≃ I) (ac : Sl ↪ Rc) (h1 : card I * card Rc ≤ N) (h2 : 2 * N ≤ 2 ^ τ) (h3 : 5 * τ + 10 ^ 4 ≤ q) :
    ∃ σ : (I × Rc → F) → Equiv.Perm I, (∀ (x : I × Rc → F) (c : C),
      card C * ∑ a : A, wt (fun s => x (σ x (sw (a, c)), ac s)) ≤
        ∑ p : I, wt (fun s => x (p, ac s)) + card C * card Sl) ∧
      Fn (N * q ^ 20) fun x (p : I × Rc) => x (σ x p.1, p.2) := by
  rcases isEmpty_or_nonempty (I × Rc) with hE | hE
  · refine ⟨fun _ => 1, fun x c => ?_, plainNet_congr plainNet_one fun x => ind_pos (Subsingleton.elim ..)⟩
    rw [sum_eq_zero fun a _ => by
      rw [wt, card_eq_zero, filter_eq_empty_iff]; exact fun s => hE.elim (sw (a, c), ac s)]
    simp
  have : Nonempty I := hE.map Prod.fst
  have : Nonempty Rc := hE.map Prod.snd
  have hI : card I ≤ N := (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans h1
  have hS := Fintype.card_le_of_embedding ac
  have hR : card Rc ≤ N := (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans h1
  have hIS : card I * card Sl ≤ N := (Nat.mul_le_mul_left _ hS).trans h1
  have hpos : 0 < card I := Fintype.card_pos
  obtain ⟨f, f1, f2⟩ := deal_even A C
  obtain ⟨σ, s1, s2⟩ := @Fn.sort I (Rc ⊕ Fin τ) _ (.lift' _ (f1.comp sw.symm.injective)) _ _ _ τ τ .inr (by omega)
  have kv : ∀ a : Sl → F, nv (vn τ (wt a)) = wt a := fun a => nv_vn_of_lt_two_pow ((card_le_univ _).trans_lt (by omega))
  let rd := fun (x : I × Rc → F) (p : I × (Rc ⊕ Fin τ)) =>
    Sum.elim (fun k => x (p.1, k)) (vn τ (wt fun s => x (p.1, ac s))) p.2
  have hτ : 1 ≤ τ := Nat.pos_of_ne_zero fun o => by rw [o] at h2; omega
  have g1 : Fn (card I * (card Rc + 300 * (card Sl + 1) * (τ + 1))) rd := by
    refine plainNet_congr (isPlainNet_forall fun p : I => plainNet_and
      (isPlainNet_eq (fun k => .var (.inr (p, .inl k))) fun k => .var (.inl (p, k)))
      (pc_total (a := fun (x : _ ⊕ _ → F) s => pad τ fun _ : Fin 1 => x (.inl (p, ac s)))
        (fun _ => literal_pad₂ fun _ => .var _) fun t => .var (.inr (p, .inr t)))) fun x => ind_congr ?_
    have : ∀ a : Sl → F, ∑ s, nv (pad τ fun _ : Fin 1 => a s) = wt a := fun a => by
      rw [wt, card_filter]
      exact sum_congr rfl fun s _ => by rw [nv_pad_eq hτ]; rcases f01 (a s) with e | e <;> rw [e] <;> rfl
    simp only [this, funext_iff, Prod.forall, Sum.forall, rd, Sum.elim_inl, Sum.elim_inr]
    exact forall_congr' fun p => and_congr_right fun _ =>
      ⟨fun h => (congrArg nv (funext h)).trans (kv _), fun h => congrFun (eq_vn_of_nv_eq h)⟩
  refine ⟨fun x => σ (rd x), fun x c => ?_, ((g1.comp s2).comp (Fn.bits fun p : I × Rc =>
    Fn.fn_junta (fun _ : Unit => (p.1, .inl p.2)) fun x => x ())).le ?_ fun _ => rfl⟩
  · refine (f2 (fun p => wt fun s => x (σ (rd x) (sw p), ac s)) _ (fun p => card_le_univ _)
      (fun p q o => ?_) c).trans_eq ?_
    · rw [← kv, ← kv fun s => x (σ _ (sw q), ac s)]
      exact s1 (rd x) (sw p) (sw q) (by change f (sw.symm (sw p)) < f (sw.symm (sw q)); simpa using o)
    · exact congrArg (· + _) ((sw.trans (σ _)).sum_comp fun p => wt fun s => x (p, ac s))
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have a1 : card I * (card Rc + τ) ≤ N * q := by nlinarith [Nat.mul_le_mul hI (show τ + 1 ≤ q by omega)]
  have a2 : card I * (card Rc + 300 * (card Sl + 1) * (τ + 1)) ≤ N * q ^ 2 := by
    have : (601 * (τ + 1)) ≤ q ^ 2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left N this, Nat.mul_le_mul_right τ hIS, Nat.mul_le_mul_right τ hI]
  have a3 : card I * (card Rc + τ + 3 * τ + τ + 4) ≤ N * q := by
    nlinarith [Nat.mul_le_mul hI (show 5 * τ + 5 ≤ q by omega)]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  calc _ ≤ N * q + (N * q + (N * q ^ 2 + 3000 * (N * q * q ^ 2)) + N * (16 * 2 ^ 1)) := by gcongr; omega
    _ ≤ _ := by have : N * q ≤ N * q ^ 1 := by simp
                nb

end
end AbcFoundations.Diagonal
