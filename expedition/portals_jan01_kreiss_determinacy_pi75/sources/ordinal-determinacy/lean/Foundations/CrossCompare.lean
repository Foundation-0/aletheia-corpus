import Foundations.Hereditary

/-! A common-domain lower approximation at the larger height comes
from a reflected hereditary representative of the least generic value. -/
namespace UniversalDet.Foundations.Cross
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Preserve Iteration
variable {M S : Z} {κ δ η ζ : Ord} {w : ReflectionMap M κ η ζ}

def Supported.up (p : Supported M κ) (le : κ ≤ δ) : Supported M δ :=
  ⟨p.Y,p.hy,p.ord,p.ne,p.view le (fun _ h => h : p.Y ⊆ p.Y),p.vis⟩

namespace ReflectionMap
variable {p r : Supported M δ} {q t : Supported M κ}

theorem Reads.tests (h : w.Reads q p) (hit : w.Hit S) (s : Bool) :
    Tests s M q.f S ↔ Tests s M p.f S := by
  obtain ⟨Y,_,ey,eq,F,_,ef,ex,l⟩ := h
  obtain ⟨a,ha,e⟩ := hit
  have u := l.tests ha s
  rw [ex,ef,ey,e] at u
  unfold Tests preimage
  simpa only [eq] using u

theorem Reads.compare (h : w.Reads q p) (k : w.Reads t r)
    (v : Level M δ) (le : κ ≤ δ) (s : Bool) :
    (∀ i, compares s (v.evaluate le q i) (v.evaluate le t i)) ↔
      ∀ i, compares s (v.evaluate le_rfl p i) (v.evaluate le_rfl r i) := by
  obtain ⟨A,ha,ea,eq,F,_,ef,ex,l⟩ := h
  obtain ⟨B,hb,eb,et,G,_,eg,eu,n⟩ := k
  have z : ∃ Z' ∈ rankIn M η, w.j Z' ∈ M ∧ (w.j Z').IsOrdinal ∧
      (w.j Z').Nonempty ∧ p.Y ⊆ w.j Z' ∧ r.Y ⊆ w.j Z' := by
    rcases Arena.compare p.ord r.ord with b|b|b
    · refine ⟨_,hb,?_⟩
      rw [eb]
      exact ⟨r.hy,r.ord,r.ne,fun _ a => r.ord.isTransitive _ b a,fun _ a => a⟩
    · refine ⟨_,hb,?_⟩
      rw [eb]
      exact ⟨r.hy,r.ord,r.ne,fun _ a => b ▸ a,fun _ a => a⟩
    refine ⟨_,ha,?_⟩
    rw [ea]
    exact ⟨p.hy,p.ord,p.ne,fun _ a => a,fun _ a => p.ord.isTransitive _ b a⟩
  obtain ⟨Y,hy,ym,o,ne,pb,rb⟩ := z
  have a := l.wide hy (by rwa [ea])
  have b := n.wide hy (by rwa [eb])
  have c := a.compares b s
  rw [ex,eu,ef,eg] at c
  rw [← v.cmp le q t ym o ne (by rwa [eq]) (by rwa [et]) s,
      ← v.cmp le_rfl p r ym o ne pb rb s]
  exact c

end ReflectionMap

namespace Level
open ReflectionMap
variable (v : Level M δ)

theorem cap (h : AllHereditary v.t) (p : Supported M δ) :
    ∃ g : Supported M δ, Hereditary v.t g ∧
      (∀ i, v.evaluate le_rfl g i ≤ v.evaluate le_rfl p i) ∧
      ¬ ∀ i, v.evaluate le_rfl g i < v.evaluate le_rfl p i := by
  let b := GHCode.board v.t v.m v.cnt v.lim p.hy p.ord p.ne
  obtain ⟨i,l⟩ := b.minimum p.f
  obtain ⟨g,_,r,u⟩ := h _ (b.score_old p.vis i)
  let a := GHCode.board v.t v.m v.cnt v.lim g.hy g.ord g.ne
  have c := (a.rep_iff g.vis).mpr r
  exact ⟨g,u,fun k => (c k).le.trans (l k),fun z => (not_lt_of_ge (c i).ge) (z i)⟩

theorem reflection (le : κ ≤ δ) (sc : SupercompactIn M κ) (unb : UnboundedSupercompacts M)
    (h : AllHereditary v.t) : ScoreOrder.Approximates (v.evaluate le) := by
  intro p
  obtain ⟨g,her,weak,strict⟩ := v.cap h (p.up le)
  have m := v.m.1
  obtain ⟨η,ζ,w,lt,fix,hit⟩ := make m sc unb p.f.small
    (m.ordered (code_in m p) (code_in m g))
  obtain ⟨hp,hg⟩ := w.split hit
  have r : w.Reads p (p.up le) := w.self p hp lt fix
  obtain ⟨q,l,c⟩ := w.shrink v le g hg her
  exact ⟨q,c,(l.compare r v le false).mpr weak,fun k => strict ((l.compare r v le true).mp k)⟩

end Level
end
end UniversalDet.Foundations.Cross
