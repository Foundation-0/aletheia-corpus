import UniversalDet.LimitPullPred

/-!
# Descent of individual tagged elementary embeddings

The ambient graph and the restriction of the tag predicate to E 0 are
named separately. The graph belongs to E 0. The predicate need not.
-/
namespace UniversalDet.Limit.Collapse
noncomputable section
open ZFSet

variable {M N T B : Z} {π q : Z → Z} {P : Z → Prop} {θ Θ κ η ζ : Ord}
    {E D : Ord → Z} {d g : Ord → Ord}
    (c : Collapse M N π θ Θ D E d g T)
include c

theorem expanded_rank (hη : η < θ) (hb : B ∈ M)
    (code : π B = (E 0).sep (tagSet E P))
    {n : ℕ} (p : Form (Fin n)) (v : Fin n → Z)
    (hv : InModel (rankIn (D 0) η) v) :
    p.sat (rankIn (D 0) η) (tagSet D (P ∘ π)) v ↔
      p.sat (rankIn (E 0) (up π η)) (tagSet E P) (π ∘ v) := by
  rw [← c.level hη]
  apply c.expanded (c.level_mem hη) hb _ _ p v hv
  · intro x hx
    have h := (rankIn_iff.mp hx).1
    rw [c.elem.mem (c.belongs h) hb,code,mem_sep,and_iff_right (c.ground.maps h),c.tag P h]
  · rw [c.level hη]
    intro x hx
    rw [code,mem_sep,and_iff_right (rankIn_iff.mp hx).1]

theorem tagged (hk : κ < θ) (hη : η < θ) (hζ : ζ < θ)
    (e : Tagged (E 0) E P (up π κ) (up π η) (up π ζ) q)
    (hg : Named M π (graphOn (rankIn (E 0) (up π η)) q))
    (inside : graphOn (rankIn (E 0) (up π η)) q ∈ E 0)
    (hp : Named M π ((E 0).sep (tagSet E P))) :
    ∃ j : Z → Z, Tagged (D 0) D (P ∘ π) κ η ζ j ∧ graphOn (rankIn (D 0) η) j ∈ D 0 := by
  obtain ⟨G,hG,eq⟩ := hg
  obtain ⟨B,hB,code⟩ := hp
  obtain ⟨j,rfl,comm⟩ := c.pull_graph (q := q) (c.level_mem hη) hG
    (by rw [c.level hη]; exact eq)
  have source := (c.lt (c.mem hk) (c.mem hη)).mpr e.src
  have big : Ordinal.omega0 < κ := by
    have he : up π Ordinal.omega0 = Ordinal.omega0 :=
      Ordinal.toZFSet_injective ((c.ord c.omega).symm.trans c.fix)
    exact (c.lt c.omega (c.mem hk)).mpr (he.trans_lt e.big)
  have ord {i : Ord} (hi : i < η) : i.toZFSet ∈ rankIn (D 0) η :=
    rankIn_iff.mpr ⟨(c.ords c.limit.pos _).mp (hi.trans hη),
      (Ordinal.rank_toZFSet _).trans_lt hi⟩
  have maps (x : Z) (hx : x ∈ rankIn (D 0) η) : j x ∈ rankIn (D 0) ζ := by
    obtain ⟨hm,h⟩ := comm x hx
    apply (c.level_iff hζ hm).mpr
    rw [h]
    exact e.elem.maps ((c.level_iff hη (c.left _ (c.level_mem hη) hx)).mp hx)
  refine ⟨j,⟨c.zf c.limit.pos,fun _ h => (c.ords c.limit.pos _).mp (h.trans hη),
    (c.lim (c.mem hη)).mpr e.lim,big,source,⟨?_,?_⟩,⟨maps,?_⟩⟩,?_⟩
  · intro i hi
    obtain ⟨hm,h⟩ := comm _ (ord (hi.trans source))
    have hi' := c.mem (hi.trans hk)
    apply c.inj hm hi'
    rw [h,c.ord hi',e.jump.1 _ ((c.lt hi' (c.mem hk)).mp hi)]
  · obtain ⟨hm,h⟩ := comm _ (ord source)
    apply (c.elem.mem (c.mem hη) hm).mpr
    rw [h,c.ord (c.mem hk),c.ord (c.mem hη)]
    exact e.jump.2
  · intro n p v hv
    have hv' : InModel (rankIn (E 0) (up π η)) (π ∘ v) :=
      fun i => (c.level_iff hη (c.left _ (c.level_mem hη) (hv i))).mp (hv i)
    have hj : InModel (rankIn (D 0) ζ) (j ∘ v) := fun i => maps _ (hv i)
    have he : π ∘ (j ∘ v) = q ∘ (π ∘ v) := funext fun i => (comm _ (hv i)).2
    rw [c.expanded_rank hη hB code p v hv,c.expanded_rank hζ hB code p _ hj,he]
    exact e.elem.2 n p _ hv'
  · apply (c.ground_mem hG).mpr
    rwa [eq]

end
end UniversalDet.Limit.Collapse
