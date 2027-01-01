import UniversalDet.Tagged
import UniversalDet.Approximation
import UniversalDet.IterationSupport

/-!
The induction in §6 works directly on any X belonging to the stage.
In the induction hypotheses the approximation worlds are indexed by
strictly earlier indices. No restoration at the current stage occurs.
-/
namespace UniversalDet
noncomputable section
open ZFSet Order

/-- An initial segment of the descending construction. The order of the
quantifiers allows the earlier restorations to be chosen separately. -/
structure Segment (K : Z) (D : Ord → Z) (d : Ord → Ord) (a : Ord) : Prop where
  start : D 0 = K
  descend : ∀ ⦃b c : Ord⦄, b ≤ c → c ≤ a → D c ⊆ D b
  model : ∀ b ≤ a, ModelsZF (D b)
  limit : ∀ b ≤ a, IsSuccLimit b → ∀ x : Z, x ∈ D b ↔ ∀ c < b, x ∈ D c
  earlier : ∀ t < a, (∀ β < d t, rankIn (D (t+1)) β ∈ D (t+1)) ∧
    ∃ W : Z, D t ⊆ W ∧ Approx.Property W (D (t+1)) (d t)

namespace Segment
variable {K : Z} {D : Ord → Z} {d : Ord → Ord} {a κ η ζ : Ord}
    {E : Z → Prop} {j : Z → Z} (s : Segment K D d a)
include s

theorem subset {b : Ord} (hb : b ≤ a) : D b ⊆ K := by
  rw [← s.start]
  exact s.descend (bot_le) hb

theorem successorGraph (e : Tagged K D E κ η ζ j)
    {t : Ord} (ht : t < a) (lt : t+1 < κ) (hd : d t < κ)
    {X : Z} (hX : X ∈ D (t+1)) (hη : X.rank < η)
    (prev : graphOn X j ∈ D t) : graphOn X j ∈ D (t+1) := by
  have ha : t+1 ≤ a := Order.succ_le_iff.mpr ht
  have sub := s.subset ha
  have m := s.model _ ha
  obtain ⟨cuts,W,hw,approx⟩ := s.earlier t ht
  apply approx _ (hw prev)
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_graphOn.mp hp
    have xj := m.trans _ hX hx
    have xe := rankIn_iff.mpr ⟨sub xj, (rank_lt_of_mem hx).trans hη⟩
    exact m.ordered xj ((e.fixed_stage lt xe).mp xj)
  · rintro σ hσ ⟨β,hβ,f,hf,onto⟩
    have hb := cuts β hβ
    let v := Approx.projection (D (t+1)) (rankIn (D (t+1)) β) X f
    have hv : v ∈ D (t+1) := Approx.projection_internal m hb hX hf
    have inc : v ⊆ prod (rankIn (D (t+1)) β) X := by
      unfold v Approx.projection filterPairs
      exact ZFSet.sep_subset
    have bound := (rank_mono inc).trans_lt
      (Iteration.rank_prod_lt e.lim ((rankIn_le _ β).trans_lt
        (hβ.trans (hd.trans e.src))) hη)
    have vsrc : v ∈ rankIn K η := rankIn_iff.mpr ⟨sub hv,bound⟩
    have small : ∀ i ∈ rankIn (D (t+1)) β, j i = i := by
      intro i hi
      have parts := rankIn_iff.mp hi
      exact e.fixed (sub parts.1) (parts.2.trans (hβ.trans hd))
    rw [Approx.read_eq m e.source e.target e.elem small hσ onto vsrc]
    exact Approx.read_internal m hσ hb hv ((e.fixed_stage lt vsrc).mp hv)

/-- The tagged graph belongs internally to any fixed stage in the initial
segment. The theorem also covers a limit equal to the critical point. -/
theorem graph (e : Tagged K D E κ η ζ j)
    (coded : graphOn (rankIn K η) j ∈ K)
    (closed : ∀ t < a, d t < κ)
    {b : Ord} (hb : b ≤ a) (hbκ : b ≤ κ)
    (step : ∀ t < b, t+1 < κ)
    {X : Z} (hx : X ∈ D b) (hr : X.rank < η) :
    graphOn X j ∈ D b := by
  induction b using Ordinal.limitRecOn with
  | zero =>
    rw [s.start] at hx ⊢
    apply e.model.restrictGraph coded hx
    exact fun _ h => rankIn_iff.mpr ⟨e.model.trans _ hx h,(rank_lt_of_mem h).trans hr⟩
  | add_one t ih =>
    have lt : t < t+1 := Order.lt_succ t
    have ta := lt.trans_le hb
    exact s.successorGraph e ta (step t lt) (closed _ ta) hx hr
      (ih ta.le (lt.trans_le hbκ).le (fun i hi => step i (hi.trans lt))
        (s.descend lt.le hb hx))
  | limit t lim ih =>
    rw [s.limit t hb lim] at hx ⊢
    intro i hi
    exact ih i hi (hi.le.trans hb) (hi.le.trans hbκ)
      (fun k hk => step k (hk.trans hi)) (hx i hi)

theorem diagonalGraph (e : Tagged K D E κ η ζ j) (lim : IsSuccLimit κ)
    (coded : graphOn (rankIn K η) j ∈ K)
    (closed : ∀ t < κ, d t < κ) (ha : κ ≤ a)
    {X : Z} (hx : X ∈ D κ) (hr : X.rank < η) :
    graphOn X j ∈ D κ := by
  have initial : Segment K D d κ :=
    ⟨s.start, fun _ _ i h => s.descend i (h.trans ha),
      fun b h => s.model b (h.trans ha),
      fun b h => s.limit b (h.trans ha), fun t h => s.earlier t (h.trans_le ha)⟩
  exact initial.graph e coded closed le_rfl le_rfl (fun _ h => lim.succ_lt h) hx hr

theorem moving (e : Tagged K D E κ η ζ j) (ha : (j κ.toZFSet).rank ≤ a)
    {X : Z} (hx : X ∈ D κ) (hr : X.rank < η) : j X ∈ D (κ+1) := by
  have jump := e.src.trans e.moves
  have h := rankIn_iff.mpr ⟨s.subset (jump.le.trans ha) hx,hr⟩
  exact s.descend (Order.succ_le_iff.mpr jump) ha ((e.stage e.src h).mp hx)
end Segment
end
end UniversalDet
