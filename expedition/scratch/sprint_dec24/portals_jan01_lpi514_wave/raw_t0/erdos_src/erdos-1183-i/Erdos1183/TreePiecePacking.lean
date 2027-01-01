import Erdos1183.TreePieces

/-! A deterministic packing alternative. If every clean set of
attainable ranks admits at most M ideals, then more than (4M)^k
ideals supply k pairwise disjoint dirty sets. -/

namespace Erdos1183.Tree.Pieces
open Finset
open scoped Classical BigOperators
noncomputable section

variable {α : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {A X Y I : Finset α} {S T U : Finset ℕ} {wt : α → ℕ} {a c n k M : ℕ}
    {bad : Finset ℕ → Prop}

def Packed (bad : Finset ℕ → Prop) (S : Finset ℕ) (k : ℕ) :=
  ∃ f : Fin k → Finset ℕ, (∀ i, f i ⊆ S ∧ bad (f i)) ∧
    ∀ i j, i ≠ j → Disjoint (f i) (f j)

theorem Packed.nil (bad : Finset ℕ → Prop) (S : Finset ℕ) : Packed bad S 0 :=
  ⟨fun _ => ∅,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem Packed.mono (h : Packed bad S k) (hs : S ⊆ T) : Packed bad T k := by
  obtain ⟨f,hf,hd⟩ := h
  exact ⟨f,fun i => ⟨(hf i).1.trans hs,(hf i).2⟩,hd⟩

theorem Packed.cons (h : Packed bad T k) (ht : T ⊆ S)
    (hu : U ⊆ S) (hb : bad U) (hd : Disjoint U T) : Packed bad S (k+1) := by
  obtain ⟨f,hf,hh⟩ := h
  let g : Fin (k+1) → Finset ℕ := Fin.cons U f
  have hg : g 0 = U := Fin.cons_zero ..
  have hs (i : Fin k) : g i.succ = f i := Fin.cons_succ ..
  refine ⟨g,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => rw [hg];exact ⟨hu,hb⟩
    | succ i => rw [hs]; exact ⟨(hf i).1.trans ht,(hf i).2⟩
  intro i j hn
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (hn rfl).elim
  · rename_i j
    rw [hg,hs]
    exact hd.mono_right (hf j).1
  · rename_i i
    rw [hs,hg]
    exact (hd.mono_right (hf i).1).symm
  · rename_i i j
    rw [hs,hs]
    exact hh i j (fun he => hn (congrArg Fin.succ he))

def Control (bad : Finset ℕ → Prop) (wt : α → ℕ) (S : Finset ℕ) (M : ℕ) :=
  ∀ A a, ranks wt a A ⊆ S → ¬bad (ranks wt a A) → (traces A).card ≤ M

theorem initial_piece (h : Control bad wt S M) (hm : 0 < M)
    (hs : ranks wt a A ⊆ S) (hb : bad (ranks wt a A)) :
    ∃ X ∈ traces A, bad (ranks wt a X) ∧ (traces X).card ≤ 2*M := by
  let E := (traces A).filter fun X => bad (ranks wt a X)
  have he : E.Nonempty := ⟨A,mem_filter.mpr ⟨trace_full _,hb⟩⟩
  obtain ⟨X,hx,hmin⟩ := exists_min_image E Finset.card he
  obtain ⟨hy,hz⟩ := mem_filter.mp hx
  refine ⟨X,hy,hz,?_⟩
  rcases X.eq_empty_or_nonempty with rfl|hh
  · rw [Node.traces_nil,card_singleton]
    omega
  obtain ⟨z,hz',hj⟩ := peel hh
  have hi := initial hy hj
  apply (one X z).trans
  apply Nat.mul_le_mul_left
  refine h _ _ ((before hi).trans hs) ?_
  intro hp
  exact (card_erase_lt_of_mem hz').not_ge (hmin _ (mem_filter.mpr ⟨hi,hp⟩))

theorem packed (h : Control bad wt S M) (hm : 0 < M) (hw : ∀ x, 0 < wt x)
    (hs : ranks wt a A ⊆ S) (hb : (4*M)^k < (traces A).card) :
    Packed bad (ranks wt a A) k := by
  induction k generalizing A a with
  | zero => exact Packed.nil _ _
  | succ k ih =>
    have hx : bad (ranks wt a A) := by
      by_contra he
      apply hb.not_ge
      exact (h _ _ hs he).trans ((by omega : M ≤ 4*M).trans
        (Nat.le_self_pow (Nat.succ_ne_zero _) _))
    obtain ⟨X,hX,hbad,hsmall⟩ := initial_piece h hm hs hx
    have hbig : 2 * (4*M)^k < (traces (A \ X)).card := by
      by_contra! hy
      apply hb.not_ge
      refine (divide (mem_traces.mp hX).1).trans ((Nat.mul_le_mul hsmall hy).trans ?_)
      rw [pow_succ]
      exact le_of_eq (by ring)
    have hy : (A \ X).Nonempty := by
      by_contra! he
      rw [he,Node.traces_nil,card_singleton] at hbig
      have : 0 < (4*M)^k := by positivity
      omega
    obtain ⟨z,hz,ht⟩ := advance hy
    let b := a+weight wt X
    let c := b+weight wt {z}
    let Y := (A \ X) \ {z}
    have hr : ranks wt c Y ⊆ ranks wt a A := (after ht).trans (after hX)
    have hk : (4*M)^k < (traces Y).card := by
      unfold Y
      rw [sdiff_singleton_eq_erase]
      have := one (A \ X) z
      omega
    have hc : a+weight wt X < c := by
      have : 0 < weight wt {z} := by simpa only [weight,sum_singleton] using hw z
      exact Nat.lt_add_of_pos_right this
    exact (ih (hr.trans hs) hk).cons hr (before hX) hbad (apart hc)

end
end Erdos1183.Tree.Pieces

