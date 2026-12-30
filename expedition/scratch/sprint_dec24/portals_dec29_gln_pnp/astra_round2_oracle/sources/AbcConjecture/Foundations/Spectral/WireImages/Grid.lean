module

public import AbcConjecture.Foundations.Spectral.WireImages.WireSystems
public import AbcConjecture.Foundations.Spectral.ArrayDefs

@[expose] public section

open Finset

namespace AbcFoundations

namespace SpectralArray

variable {g : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

theorem array_smul (c : Site g → ℚ) (B : Site g → (Leg → Q) → ℚ) :
    arr (fun s => c s • B s) = (∏ s, c s) • arr B := by
  funext x
  simp [arr, prod_mul_distrib, mul_sum]

theorem array_sum_pi {ι : Site g → Type} [∀ s, Fintype (ι s)] (B : ∀ s, ι s → (Leg → Q) → ℚ) (x : End g → Q) :
    arr (fun s z => ∑ i, B s i z) x = ∑ i : ∀ s, ι s, arr (fun s => B s (i s)) x := by
  simp only [arr, prod_univ_sum, Fintype.piFinset_univ]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

def jointTable (a : Site g → Leg → Q → ℤ) (x : End g → Q) (j : Joint g) : ℤ :=
  ∑ t : Q, if ∀ p, port p = j → t = x p then ∏ s, ∏ l, if arm s l = j then a s l t else 1 else 0

theorem array_rankOne (a : Site g → Leg → Q → ℤ) (x : End g → Q) :
    arr (fun s z => ∏ l, (a s l (z l) : ℚ)) x = ∏ j, (jointTable a x j : ℚ) := by
  simp only [← Int.cast_prod, jointTable, prod_univ_sum, Fintype.piFinset_univ, arr, Int.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [prod_ite_zero, mem_univ, true_imp_iff, Int.cast_ite, Int.cast_zero]
  refine if_congr ⟨fun h j p hp => hp ▸ h p, fun h p => h _ p rfl⟩ (congrArg _ ?_) rfl
  rw [prod_comm (s := (univ : Finset (Joint g)))]
  refine prod_congr rfl fun s _ => ?_
  rw [prod_comm (s := (univ : Finset (Joint g)))]
  simp

theorem jointTable_congr {a a' : Site g → Leg → Q → ℤ} {x x' : End g → Q} {j : Joint g}
    (ha : ∀ s l, arm s l = j → a s l = a' s l) (hx : ∀ p, port p = j → x p = x' p) :
    jointTable a x j = jointTable a' x' j := by
  refine sum_congr rfl fun t _ => if_congr (forall₂_congr fun p hp => by rw [hx p hp]) ?_ rfl
  exact prod_congr rfl fun s _ => prod_congr rfl fun l _ => ite_congr rfl (fun h => by rw [ha s l h]) fun _ => rfl

noncomputable def wireLettersEquiv {E : Type} (sz : Site g → E → ℕ) :
    (∀ w : Site g × E ⊕ End g, Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) ≃
      (∀ s i, Fin (sz s i)) × (End g → Q) where
  toFun y := (fun s i => y (.inl (s, i)), fun p => (Fintype.equivFin Q).symm (y (.inr p)))
  invFun y w := match w with
    | .inl w => y.1 w.1 w.2
    | .inr p => Fintype.equivFin Q (y.2 p)
  left_inv y := by
    funext w
    rcases w with w | p
    · rfl
    · exact Equiv.apply_symm_apply _ _
  right_inv y := Prod.ext rfl (funext fun _ => Equiv.symm_apply_apply _ _)

theorem array_intRestriction_wireSystem {Λ E : Type} [Nonempty Q] [Fintype Λ] [DecidableEq Λ] [Fintype E] [DecidableEq E]
    (en : E → Bool → Leg) (R : Site g → (Leg → Q) → ℚ) (sz : Site g → E → ℕ) (hsz : ∀ s i, 0 < sz s i)
    (hR : ∀ s, IsIntegerRestriction (R s) (wireSystem en fun i => Fin (sz s i))) (π : Joint g → Λ) (hm : End g → Λ) :
    IsIntegerRestriction (push hm (arr R))
      (wireSystem (E := Site g × E ⊕ End g)
        (Sum.elim (fun w b => π (arm w.1 (en w.2 b))) fun e b => cond b (hm e) (π (port e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  choose a ha hR using fun s => (hR s).exists_tables
  have : ∀ w : Site g × E ⊕ End g, Nonempty (Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
    rintro (w | p)
    exacts [⟨⟨0, hsz _ _⟩⟩, ⟨⟨0, Fintype.card_pos⟩⟩]
  refine IsIntegerRestriction.of_factors (F := Joint g ⊕ End g) (Sum.elim π hm)
    (fun f x y => f.elim (jointTable (fun s l t => a s l t ((wireLettersEquiv (Q := Q) sz y).1 s)) (wireLettersEquiv sz y).2)
      fun p => if (wireLettersEquiv sz y).2 p = x p then 1 else 0) ?_ fun z => ?_
  · rintro (j | p) x y y' hy
    · refine jointTable_congr (fun s l hl => funext fun t => ha s l t _ _ fun i b hi => ?_) fun p hp => ?_
      · exact hy (.inl (s, i)) b (by simp [hi, hl])
      · exact congrArg (Fintype.equivFin Q).symm (hy (.inr p) false (by simp [hp]))
    · exact if_congr (Eq.congr_left (congrArg (Fintype.equivFin Q).symm (hy (.inr p) true rfl))) rfl rfl
  · rw [← (wireLettersEquiv (Q := Q) sz).symm.sum_comp, Fintype.sum_prod_type, push, funext fun s => funext (hR s),
      array_sum_pi]
    refine sum_congr rfl fun y _ => ?_
    simp only [Equiv.apply_symm_apply, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, ← array_rankOne]
    rw [Fintype.sum_eq_single fun p => z (hm p) p]
    · simp
    · intro w hw
      obtain ⟨p, hp⟩ := Function.ne_iff.1 hw
      exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ p) (by simp [hp]))

end SpectralArray

end AbcFoundations
