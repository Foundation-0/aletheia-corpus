import Foundations.CopyShift

/-! Copy a shift using two compatible embeddings. The source of the
new shift need not be the host. Its target is closed in M and all
of its subsets of the moved support belong to the new host. -/
namespace UniversalDet.Foundations.Copy
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
namespace Shift
variable (h : Shift Q R D I J j) (w : Compatible Q R P S I σ τ)
include h w

theorem frame (s : ModelsZF S) {π : Lift.Point P (τ I) (τ J) → Z}
    (b : Lift.Values P (τ I) S (τ J) k Y π)
    (c : ∀ A ∈ ambient Q I, k (σ A) = τ (j A)) :
    Frame Q D Y I J j (b.shift ∘ σ) τ := by
  have e : b.shift (σ I) = τ J := by rw [w.agree _ h.small,b.support]
  refine ⟨h.source.1,h.target.1,b.model.1,h.lo,h.support,h.cod.level,h.elem,
    compose w.src b.elementary,?_,?_,?_⟩
  · intro a i
    change τ a ∈ b.shift (σ I)
    rw [e]
    exact (w.host.mem (h.host.1.trans _ h.hi i) h.hi).mp i
  · intro a i b l
    have x := h.host.1.trans _ h.hi i
    have y := h.host.1.trans _ h.hi l
    exact w.host.ordered h.host.1.trans s.trans x y (h.host.1.ordered x y)
  intro a i A u
  have z := (w.src.mem (mem_inter.mp u).2 (show ambient Q I ∈ Q from h.source.1.power _ h.lo)).mp u
  rw [power w.src h.source.1 b.source.1 h.lo,w.agree _ h.small] at z
  change a ∈ j A ↔ τ a ∈ b.shift (σ A)
  rw [b.agree z,c _ u]
  exact w.host.mem (h.host.1.trans _ h.hi i) (mem_inter.mp (h.act.maps u)).2

theorem rebuild (m : ModelsZFC M) (p : ModelsZFC P) (s : ModelsZFC S)
    (x : Q ∈ M) (t : D ∈ M) (g : graphOn Q j ∈ M)
    (a : P ∈ M) (b : S ∈ M) (u : graphOn Q σ ∈ M) (v : graphOn R τ ∈ M)
    (l : Lift.Closed M P) (r : Lift.Closed M S) :
    ∃ Y ∈ M, ModelsZFC Y ∧ Lift.Closed M Y ∧ ambient Y (τ J) ⊆ ambient S (τ J) ∧
      ∃ ρ, graphOn D ρ ∈ M ∧ Elementary (fun _ => False) D Y ρ ∧
        ρ J = τ J ∧ ∀ z ∈ J, ρ z = τ z := by
  obtain ⟨k,d,i,c⟩ := h.scale p s.1 w
  have j' := w.host.maps h.hi
  have cl := ((rich w.host h.host.1 s.1.trans h.hi).mp h.cod).compose j' s.1 r
  obtain ⟨Y,y,f⟩ := Lift.build m d a (m.1.trans _ b j') (m.1.trans _ b i) l cl
  have z := h.frame w s.1 f.values c
  have gc := graph_comp m.1 x a f.target w.src f.values.elementary u f.shift_mem
  have jm := m.1.trans _ t h.bound
  have gv := m.1.restrictGraph v jm (fun _ o => h.host.1.trans _ h.hi o)
  obtain ⟨ρ,q,e,fix,co⟩ := z.copy m.1 x jm t f.target g gc gv h.gen
  refine ⟨_,f.target,f.values.model,f.closed l cl,f.values.trace_power,_,q,e,?_,fix⟩
  have eq : ρ (j I) = f.values.shift (σ I) := co _ h.lo
  rwa [h.support,w.agree _ h.small,f.values.support] at eq

end Shift
end
end UniversalDet.Foundations.Copy
