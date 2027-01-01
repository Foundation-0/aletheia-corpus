import Erdos1183.TerminalGainSquare

/-! Uniform separation of all physical coincidences within one sheet. -/

namespace Erdos1183.Terminal.Conic
open Finset Angle
open scoped Classical

variable {γ ι : Type*} [Fintype ι] {s N k : ℕ} {M : ℤ} {key : ℤ → γ}
variable {G : Sheet} {a b e : Line} {Q : Form}

structure Firm (G : Sheet) (key : ℤ → γ) (s : ℕ) (Q : Form) : Prop where
  level : ConstantOn (G.Match s key) Q
  charged : ∀ e, G.Match s key e → G.site e.1 ≠ G.site e.2 → Q.charge e ≠ 0

theorem firm (H : Broad s N M) (U : Frame ι M key)
    (ha : G.Match s key a) (hb : G.Match s key b) (hab : area a b ≠ 0) :
    ∃ Q, Firm G key s Q := by
  let J := Icc (-(s:ℤ)) s
  let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter
    fun p => G.Match s key p ∧ G.site p.1 ≠ G.site p.2
  have hm {x : Point} (hx : Bounded s x) : x ∈ J ×ˢ J :=
    mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp hx.1),mem_Icc.mpr (abs_le.mp hx.2)⟩
  have he : ∀ e ∈ E, ∃ Q, ConstantOn (G.Match s key) Q ∧ Q.charge e ≠ 0 := by
    intro e he
    obtain ⟨h,h'⟩ := (mem_filter.mp he).2
    exact separate_edge H U ha hb hab h h'
  obtain ⟨Q,hq,ht⟩ := together he
  exact ⟨Q,hq,fun e he hn => ht e (mem_filter.mpr
    ⟨mem_product.mpr ⟨hm he.1,hm he.2.1⟩,he,hn⟩)⟩

theorem Firm.nonzero (h : Firm G key s Q) (he : G.Match s key e)
    (hn : G.site e.1 ≠ G.site e.2) (h₁ : e.1.1 = e.2.1) : Q.C ≠ 0 := by
  intro hz
  exact h.charged e he hn (by simp [Form.charge,direction,Form.pure,h₁,hz])

variable {z x d i j : ℕ}

theorem Firm.price (h : Firm (grid z x d) key s Q) (hc : Q.C ≠ 0)
    (hk : 0 < k) (hi : i ≤ s) (hj : j ≤ s)
    (hu : 4*budgetArc s k <
      (symbols key z x d s i ∩ symbols key z x d s j).card) :
    Q.price i = Q.price j := by
  let I := symbols key z x d s i ∩ symbols key z x d s j
  obtain ⟨u,hu',_⟩ := visible_symbol (key := key) (a := z) (x := x) (d := d)
    (I := I) hi le_rfl inter_subset_left
  obtain ⟨v,hv',_⟩ := visible_symbol (key := key) (a := z) (x := x) (d := d)
    (I := I) hj le_rfl inter_subset_right
  exact Form.price_eq hc hk hu hu'.times hv'.times
    (fun i hi => h.level _ (hu'.matches hv' i hi))

end Erdos1183.Terminal.Conic
