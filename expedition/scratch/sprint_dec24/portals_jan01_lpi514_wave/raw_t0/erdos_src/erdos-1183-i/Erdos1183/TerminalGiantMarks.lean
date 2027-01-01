import Erdos1183.TerminalGiantArea
import Erdos1183.TerminalGiantLit

/-! An angular exception supplies actual first coordinates. Their
multiplicity is controlled by the observation lemma, and their
area by the tickets constructed from the same two ordered rows. -/

namespace Erdos1183.Terminal.Giant
open Finset Run
open scoped Classical
noncomputable section

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Angle.Frame ι M key} {i : ι}
variable {d n t l j z c E W : ℕ} {p q : RunRow}

def marks (U : Angle.Frame ι M key) (p q : RunRow) (d n t l : ℕ) (i : ι) :=
  (Angle.long U p q d n t l i).image fun j => Angle.point p j t

theorem card_marks : (marks U p q d n t l i).card = (Angle.long U p q d n t l i).card := by
  apply card_image_of_injective
  intro x y he
  simp only [Angle.point] at he
  omega

theorem nominated (ho : ((t,l),i) ∈ Angle.nominees U p q c d) :
    c ≤ t ∧ t ≤ p.gaps ∧ c ≤ l ∧ l ≤ q.gaps ∧
      3*M^2*(d:ℤ) < |(Angle.columns p q 0 t l).offset| := by
  obtain ⟨hm,ht,hl,h⟩ := mem_filter.mp ho
  obtain ⟨ht',hl'⟩ := mem_product.mp (mem_product.mp hm).1
  exact ⟨ht,Nat.le_of_lt_succ (mem_range.mp ht'),hl,Nat.le_of_lt_succ (mem_range.mp hl'),h⟩

theorem forward (ho : ((t,l),i) ∈ Angle.nominees U p q c d)
    (he : (E:ℤ) ≤ 3*M^2*(d:ℤ))
    (ha : Close W E (Angle.point p 0 t) (Angle.point q 0 l)) :
    3*M^2*(d:ℤ) < (Angle.columns p q 0 t l).offset := by
  have h := (nominated ho).2.2.2.2
  change 3*M^2*(d:ℤ) < |(Angle.point q 0 l:ℤ) - Angle.point p 0 t| at h
  change 3*M^2*(d:ℤ) < (Angle.point q 0 l:ℤ) - Angle.point p 0 t
  have := ha.2
  rw [lt_abs] at h
  omega

theorem Signal.gap {w : ℕ} (hs : Signal U d i z w) (he : (E:ℤ) ≤ 3*M^2*(d:ℤ)) :
    z+E < w := by
  have h : 3*M^2*(d:ℤ) < (w:ℤ)-z := hs.2.2.2
  omega

variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {J : Tree.Extension α} {wt : α → ℕ} {cw : β → ℕ} {σ : Scope}
variable {a s u v r m : ℕ} {ok : ℕ → Prop}

def offset (J : Tree.Extension α) (wt : α → ℕ) (cw : β → ℕ) (u v a : ℕ) :=
  a + weight (combined wt cw) (anchor J β u v)

abbrev Rows (wt : α → ℕ) (cw : β → ℕ) (u v : ℕ) (ok : ℕ → Prop) (r m T : ℕ) :=
  Pair (inducedWeight (combined wt cw) (largeBlock α β u v)) ok r m T

theorem Pair.tickets (P : Rows wt cw u v ok r m σ.T) (hb : Suitable σ wt β)
    (hs : Band J wt σ.H σ.M s u v)
    (hl : σ.L ≤ weight wt (light J u v))
    (hw : ∀ x, 0 < wt x)
    (hg : ∀ e, ok e → Legal (combined wt cw) σ.T σ.h σ.p e)
    (he : (σ.E:ℤ) ≤ 3*M^2*(d:ℤ))
    (ho : ((t,l),i) ∈ Angle.nominees U (P.p.display (offset J wt cw u v a))
      (P.q.display (offset J wt cw u v a)) (2*σ.h) d)
    (hz : z ∈ marks U (P.p.display (offset J wt cw u v a))
      (P.q.display (offset J wt cw u v a)) d (weight wt (light J u v)) t l i) :
    Lit σ J wt cw a σ.H s z ∧
      ∃ e : Ticket σ J wt cw, e.first a = z ∧ Signal U d i z (e.second a) := by
  obtain ⟨ht,ht',hl',hl'',-⟩ := nominated ho
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  have hj' : j ≤ weight wt (light J u v) :=
    Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)
  have hp := clock_patch (β := β) J hs.ordered hs.bound
  have hc := constant_clock (cw := cw) hs.toStable σ.light
  have hf := persistent (β := β) hs.ordered le_rfl hs.bound
  constructor
  · refine ⟨u,v,hs,hl,interval_observed hp hc hf P.p (hg _ P.left) ht ht' ?_ ?_ ?_⟩
    · rintro (x|x) hx
      · exact hw x
      · exact (notMem_empty _ (inr_mem_disjSum.mp hx)).elim
    · rintro (x|x) hx
      · exact light_tiny hs.toStable _ (inl_mem_disjSum.mp hx)
      · exact (notMem_empty _ (inr_mem_disjSum.mp hx)).elim
    · rwa [lift_weight]
  obtain ⟨I,R,ha,hz,hw'⟩ := P.aligned hp hc hf hg ht ht' hl' hl'' a j
  obtain ⟨I₀,R₀,ha₀,hz₀,hw₀⟩ := P.aligned hp hc hf hg ht ht' hl' hl'' a 0
  have hsig := signal_of_long ht' hl'' hj (forward ho he (ha₀.close hb.clock hz₀ hw₀))
  have hcap := hj'.trans (hs.toStable.light_weight σ.width).le
  obtain ⟨e,hf',hh⟩ := Ticket.create hb hs.toStable ha hcap hz hw' (hsig.gap he)
  exact ⟨e,hf',hh.symm ▸ hsig⟩

end
end Erdos1183.Terminal.Giant
