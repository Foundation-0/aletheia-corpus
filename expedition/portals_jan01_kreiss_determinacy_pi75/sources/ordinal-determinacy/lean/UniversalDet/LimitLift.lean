import UniversalDet.LimitCuts

/-!
# The ground supply for a lift at stage a

All lifted stage parameters here are in the ground. An actual lift
through a generic still requires the separate forcing argument.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Order
variable {Ω : Cardinal.{0}} {D : Ord → Z} {a κ η ζ i : Ord} {q : Z → Z}
    {A : ℕ → Ord → Z} {P : Z → Prop} {F R : Ord → Ord} {φ : Rule}

structure GroundMap (Ω : Cardinal.{0}) (D : Ord → Z) (a : Ord)
    (A : ℕ → Ord → Z) (F : Ord → Ord) (P : Z → Prop)
    (κ i η ζ : Ord) (q : Z → Z) : Prop where
  source : Good Ω D a A F κ
  cut : Good Ω D a A F i
  upper : η < Ω.ord
  bound : ζ < Ω.ord
  critical : κ < i
  padded : i < η
  jump : η < up q κ
  moved : Good Ω D a A F (up q κ)
  target : Good Ω D a A F (up q i)
  tagged : ∃ R, Tagged (vonNeumann Ω.ord) D (tag Ω D a A F P R) κ η ζ q
  predicate : ∀ x ∈ rankIn (D a) i, P x ↔ P (q x)
  stage : q (rankIn (D a) i) = rankIn (D a) (up q i)
  elementary : Elementary (fun _ => False) (rankIn (D a) i) (rankIn (D a) (up q i)) q
  poset : q (A 0 i) = A 0 (up q i)
  relation : q (A 1 i) = A 1 (up q i)
  code : ∀ X ∈ D a, X.rank < η → graphOn X q ∈ D a

theorem Chosen.maps (s : Chosen Ω D a A F P κ)
    (ready : Ready Ω D a) (b : Build D φ a) (start : D 0 = vonNeumann Ω.ord)
    (pre : Prefix Ω A (Iteration.Direct (D a)))
    (ranks : ∀ t < Ω.ord, A 2 t = rankIn (D a) t)
    (hi : Good Ω D a A F i) (lt : κ < i)
    {u : Ord} (hu : u < Ω.ord) :
    ∃ η > u, ∃ ζ, ∃ q : Z → Z, GroundMap Ω D a A F P κ i η ζ q := by
  obtain ⟨sk,R,h⟩ := s
  have p := pre.carrier i hi.upper
  have r := pre.order i hi.upper
  obtain ⟨η,high,hη,ζ,hζ,q,e,coded⟩ := h.2.2.2 _
    (max_lt (max_lt hu hi.upper) (max_lt (mem_vonNeumann.mp p) (mem_vonNeumann.mp r)))
  obtain ⟨a₁,a₂⟩ := max_lt_iff.mp high
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp a₁
  obtain ⟨hp,hr⟩ := max_lt_iff.mp a₂
  obtain ⟨he,el⟩ := tagged_stage e hη ranks h₂
  refine ⟨η,h₁,ζ,q,sk,hi,hη,hζ,lt,h₂,e.moves,(preserve_good e e.src).mp sk,
    (preserve_good e h₂).mp hi,⟨R,e⟩,?_,he,el,
    indexed_image e 0 h₂ (rankIn_iff.mpr ⟨p,hp⟩),
    indexed_image e 1 h₂ (rankIn_iff.mpr ⟨r,hr⟩),?_⟩
  · intro x hx
    apply preserve_pred e
    rw [full_cut hη]
    exact mem_vonNeumann.mpr ((rankIn_iff.mp hx).2.trans h₂)
  · intro X hx hrank
    have seg := ready.segment b
    rw [start] at seg
    exact seg.graph e coded sk.prior le_rfl sk.above.le
      (fun _ l => (succ_le_iff.mpr l).trans_lt sk.above) hx hrank

theorem GroundMap.rank_graph (l : GroundMap Ω D a A F P κ i η ζ q)
    (m : Stage Ω (D a)) : graphOn (rankIn (D a) i) q ∈ D a :=
  l.code _ (m.model.rank_mem (m.ords _ l.cut.upper)) ((rankIn_le _ _).trans_lt l.padded)

theorem GroundMap.fixed (l : GroundMap Ω D a A F P κ i η ζ q)
    {x : Z} (hx : x.rank < κ) : q x = x := by
  obtain ⟨_,e⟩ := l.tagged
  exact e.fixed (mem_vonNeumann.mpr (hx.trans l.source.upper)) hx

theorem GroundMap.past (l : GroundMap Ω D a A F P κ i η ζ q) : MovesPast q κ i := by
  obtain ⟨_,e⟩ := l.tagged
  refine ⟨e.jump.1,?_⟩
  rw [tagged_ord e e.src,Ordinal.toZFSet_mem_toZFSet_iff]
  exact l.padded.trans l.jump

end
end UniversalDet.Limit
