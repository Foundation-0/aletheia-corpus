import Continuum.ShiftAction
import Continuum.LiftedLink

/- Strengthen the read-only lifting calculation at a reflecting cut.
   Keep the full graph before restricting to an arbitrary lower rank. -/
namespace CanonicalContinuum.Flat.Shift
noncomputable section
open CanonicalContinuum.Reuse
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Limit
local notation "Ord" => UniversalDet.Ord
open UniversalDet.Iteration.Frame
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E G W V : Z} {C : Coding D T}
    {b c δ η : Ord} {q : P} {j : Z → Z} {φ : P → P} {F : UniformForcing}

theorem whole (A : T.Presentation) (d : ModelsZF D)
    (a : Alphabet C) (worlds : Bundle C) (edge : Boundary c) (hδ : δ < b) (hbc : b < c) (hc : c < T.endPt)
    (top : ∀ i < T.endPt, T.read q i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (mon : ∀ s t, T.proj b s ≤ T.proj b t → φ s ≤ φ t)
    (jump : ∀ s, T.proj c (φ s) = T.proj δ s)
    (link : ∀ s, C.code (φ s) = j (C.code (T.proj b s)))
    (low : a.earlier b ⊆ rankIn D b)
    (col : ∀ g, ∀ hg : g ∈ T.worlds,
      Column (worlds.atCut c hc g hg).row.W (worlds.atCut c hc g hg).row.κ (a.earlier b))
    (exterior : ModelsZF E) (sub : D ⊆ E)
    (hom : RelativeHomogeneous D C.poset a.relation (a.earlier c))
    (real : ∀ H, GenericOver a E H → Alphabet.fromWorld (C := C) H ∈ T.worlds)
    (g : GenericOver a E G)
    (w : ModelsZF W) (wd : D ⊆ W) (wg : G ∈ W)
    (src : ModelsZF (rankIn D b))
    (emb : Elementary (fun _ => False) (rankIn D b) (rankIn D T.endPt) j)
    (graph : graphOn (rankIn D b) j ∈ D)
    (smaller : CutSemantics F D (G ∩ a.earlier b) W b)
    (larger : ∀ H, GenericOver a E H → ∃ U, PrefixExtension D H U ∧ CutSemantics F D H U T.endPt)
    (actual : PrefixExtension D G V) (stable : rankIn V T.endPt = rankIn W T.endPt) :
    ∃ l : Z → Z, graphOn (rankIn W b) l ∈ W ∧
      Elementary (fun _ => False) (rankIn W b) (rankIn W T.endPt) l ∧
      ∀ α : Ord, α.toZFSet ∈ rankIn D b → l α.toZFSet = j α.toZFSet := by
  have hb := hbc.trans hc
  have hbd := d.trans _ a.height (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb)
  have hlow := a.earlier_mem d hb
  have hgraph := d.restrictGraph graph hlow low
  have bound : (a.earlier b).rank ≤ b := by
    apply subset_vonNeumann.mp
    exact fun _ h => (mem_inter.mp (low h)).2
  obtain ⟨R,hR,perm,gen,_,hits⟩ := automorphic_master A d a worlds edge hδ.le hbc hc
    top tail mon jump hgraph link (bound.trans_lt hbc) col exterior sub hom real g
  obtain ⟨U,u,good⟩ := larger _ gen
  have same := perm.same_extension C.known hR (fun _ h => g.cond _ h)
    actual.evaluates u.evaluates actual.model u.model actual.ground u.ground
    actual.generic u.generic
  subst U
  obtain ⟨names,truth⟩ := good
  rw [stable] at names truth
  have data : LiftData F (rankIn D b) (rankIn D T.endPt) (rankIn W b)
      (rankIn W T.endPt) (G ∩ a.earlier b) (pull C.poset R G) j :=
    ⟨emb,fun _ h => low (mem_inter.mp h).2,hits,smaller.truth,truth,smaller.names,names⟩
  have ne : (G ∩ a.earlier b).Nonempty := by
    obtain ⟨s,hs⟩ := g.nonempty
    obtain ⟨p,rfl⟩ := C.range _ (g.cond s hs)
    exact ⟨_,mem_inter.mpr ⟨g.upward _ hs _ (a.contains (T.proj b p))
      ((a.relates_code _ _).mpr (A.proj_le hb.le p)),
      (a.earlier_iff hb _).mpr (proj_proj A le_rfl hb.le p)⟩⟩
  obtain ⟨l,h,e,v⟩ := data.internal w src.trans (rankIn_trans d.trans _)
    (rankIn_trans w.trans _) (rankIn_trans w.trans _) (wd (d.rank_mem hbd))
    (wd (d.rank_mem a.height)) (w.rank_mem (wd hbd)) (w.rank_mem (wd a.height))
    (wd graph) (w.intersection wg (wd hlow)) (pull_mem w (wd C.known) (wd hR) wg)
  exact ⟨l,h,e,data.ordinals src (rankIn_trans d.trans _) ne v⟩

end
end CanonicalContinuum.Flat.Shift

