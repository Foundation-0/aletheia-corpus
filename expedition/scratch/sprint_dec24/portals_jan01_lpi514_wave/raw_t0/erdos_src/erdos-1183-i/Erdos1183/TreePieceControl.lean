import Erdos1183.TreePiecePacking

/-! A clean restriction may be much shorter than the original
window. The same polynomial score bound holds with the original n
throughout. -/

namespace Erdos1183.Tree.Pieces
open Finset Terminal Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {α : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {A : Finset α} {S : Finset ℕ} {wt : α → ℕ} {a x n k B : ℕ}
    {F : Profile B} {e₀ : ℕ → ℕ} {bad : Finset ℕ → Prop}

theorem span (h : ranks wt a A ⊆ interval x n) : weight wt A+1 ≤ n := by
  have h₀ : a ∈ interval x n :=
    h (mem_image.mpr ⟨∅,trace_empty _,by simp [weight]⟩)
  have h₁ : a+weight wt A ∈ interval x n := h (mem_image.mpr ⟨A,trace_full _,rfl⟩)
  obtain ⟨u,hu,he⟩ := mem_image.mp h₀
  obtain ⟨v,hv,hf⟩ := mem_image.mp h₁
  have := mem_range.mp hv
  change x+u = a at he
  change x+v = a+weight wt A at hf
  omega

theorem slice (hw : ∀ i, 0 < wt i) (hlen : weight wt univ+1 ≤ n)
    (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S) (ht : F.Native e₀ n S) :
    (ideals α).card ≤ n^(1024*B+1) := by
  obtain ⟨g,hg,_⟩ := ht
  have hh : ∀ I, ¬HighFamily wt (2*g.L+1) I := by
    rintro I ⟨e,_,X,hx,hsize⟩
    have := g.full_scale.width_le g.tests hw hs X hx.flat.anti
    omega
  have hl (t : ℕ) : (lowTime (HighFamily wt (2*g.L+1)) t).card ≤ n^(1024*B) := by
    have hb := g.full_scale.low_time_bits (k := 0) g.tests g.free hw hs t
    have hp : 2^Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    refine hb.trans ((Dyadic.two_mono (all_bits g.pos g.bound hg.loss)).trans ?_)
    rw [hg.ratio,Nat.mul_comm (1024*B),pow_mul]
    exact Nat.pow_le_pow_left hp _
  have hu : ideals α ⊆ (range n).biUnion (lowTime (HighFamily wt (2*g.L+1))) := by
    intro I hi
    have hc := (card_le_univ I).trans ((card_univ).ge.trans (weight_card hw _))
    exact mem_biUnion.mpr ⟨I.card,mem_range.mpr (by omega),
      mem_filter.mpr ⟨hi,rfl,hh _⟩⟩
  refine (card_le_card hu).trans ((union_cost _ _ (fun t _ => hl t)).trans ?_)
  rw [card_range,pow_succ']

theorem native (hw : ∀ i, 0 < wt i) (hs : S ⊆ interval x n)
    (ht : ∀ Y ⊆ S, ¬bad Y → F.Native e₀ n Y) : Control bad wt S (n^(1024*B+1)) := by
  intro A a ha hy
  rw [card_traces_ideals]
  refine slice (a := a) (fun i => hw i.val) ?_ ?_ (ht _ ha hy)
  · rw [extend_weight_full]
    exact span (ha.trans hs)
  intro I hi
  exact mem_image.mpr ⟨extend I,extend_ideal hi,by rw [extend_weight]⟩

theorem extract (hw : ∀ i, 0 < wt i) (hn : 0 < n) (hs : S ⊆ interval x n)
    (ht : ∀ Y ⊆ S, ¬bad Y → F.Native e₀ n Y)
    (hr : ∀ I, IsIdeal I → a+weight wt I ∈ S)
    (hh : (4*n^(1024*B+1))^k < (ideals α).card) : Packed bad S k := by
  have hz : ranks wt a univ ⊆ S := by
    intro z hu
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hu
    rw [trace_univ] at hi
    exact hr _ (mem_ideals.mp hi)
  rw [← trace_univ] at hh
  exact (packed (native hw hs ht) (by positivity) hw hz hh).mono hz

end
end Erdos1183.Tree.Pieces


