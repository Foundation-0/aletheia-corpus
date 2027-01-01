import Continuum.ShiftBounds
import UniversalDet.IterationRule

/- Adapted from UniversalDet.IterationAutomorphism and IterationTransport. Row sizes are compared only from block boundaries. -/
namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Search.Code UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet 
local notation "Ord" => UniversalDet.Ord

variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E G W : Z} {C : Coding D T}
    {b c δ : Ord} {q m : P} {j : Z → Z} {φ : P → P}

theorem automorphic_master (A : T.Presentation) (d : ModelsZF D)
    (a : Alphabet C) (worlds : Bundle C) (edge : Boundary c) (hδ : δ ≤ b) (hbc : b < c) (hc : c < T.endPt)
    (top : ∀ i < T.endPt, T.read q i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (mon : ∀ s t, T.proj b s ≤ T.proj b t → φ s ≤ φ t)
    (jump : ∀ s, T.proj c (φ s) = T.proj δ s)
    (hgraph : graphOn (a.earlier b) j ∈ D)
    (link : ∀ s, C.code (φ s) = j (C.code (T.proj b s)))
    (small : (a.earlier b).rank < c)
    (col : ∀ g, ∀ hg : g ∈ T.worlds,
      Column (worlds.atCut c hc g hg).row.W (worlds.atCut c hc g hg).row.κ (a.earlier b))
    (exterior : ModelsZF E) (sub : D ⊆ E)
    (hom : RelativeHomogeneous D C.poset a.relation (a.earlier c))
    (real : ∀ H, GenericOver a E H → Alphabet.fromWorld (C := C) H ∈ T.worlds)
    (g : GenericOver a E G) :
    ∃ R ∈ D, Permutes C.poset a.relation (a.earlier c) R ∧
      GenericOver a E (pull C.poset R G) ∧
      (∀ x ∈ a.earlier c, x ∈ pull C.poset R G ↔ x ∈ G) ∧
      (∀ x ∈ G ∩ a.earlier b, j x ∈ pull C.poset R G) := by
  have hb := hbc.trans hc
  obtain ⟨r,eq,master⟩ := master_condition C A d a worlds edge hδ hbc hc top tail mon jump
    (a.masterTable A d hb hgraph link small) (a.earlier_range hb) col
  obtain ⟨R,hR,perm,gen,hr,fix⟩ := move_generic d exterior sub (a.groundOrder d)
    (a.earlier_mem d hc) hom (a.contains r) (a.trivial_compatible A hc top eq) g
  refine ⟨R,hR,perm,gen,fix,?_⟩
  intro x hx
  obtain ⟨hxg,hx'⟩ := mem_inter.mp hx
  obtain ⟨s,rfl⟩ := a.earlier_range hb x hx'
  rw [← link s]
  exact master _ (real _ gen) hr s ((fix _ (a.earlier_sub A tail hbc.le hc hx')).mpr hxg)


variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E G W V : Z} {C : Coding D T}
    {b c δ η : Ord} {q : P} {j : Z → Z} {φ : P → P} {F : UniformForcing}

/-- Each embedding of the two good ground ranks satisfying the tag
and restriction identities supplies the exact witness for η required
by ExtendibleIn in W. No assertion about an iteration at a later
diagonal stage is used. -/
theorem transport_witness (A : T.Presentation) (d : ModelsZF D)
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
    (src : ModelsZF (rankIn D b)) (liftSrc : ModelsZF (rankIn W b))
    (emb : Elementary (fun _ => False) (rankIn D b) (rankIn D T.endPt) j)
    (graph : graphOn (rankIn D b) j ∈ D) (moves : MovesPast j δ η)
    (hei : η.toZFSet ∈ rankIn W b)
    (smaller : CutSemantics F D (G ∩ a.earlier b) W b)
    (larger : ∀ H, GenericOver a E H → ∃ U, PrefixExtension D H U ∧ CutSemantics F D H U T.endPt)
    (actual : PrefixExtension D G V) (stable : rankIn V T.endPt = rankIn W T.endPt) :
    ∃ (ζ : Ord) (l : Z → Z), ζ.toZFSet ∈ W ∧ graphOn (rankIn W η) l ∈ W ∧
      Elementary (fun _ => False) (rankIn W η) (rankIn W ζ) l ∧ MovesPast l δ η := by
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
  have hk := rankIn_iff.mpr ⟨d.trans _ hbd (Ordinal.toZFSet_mem_toZFSet_iff.mpr hδ),
    (Ordinal.rank_toZFSet δ).trans_lt hδ⟩
  exact data.witness w liftSrc src (rankIn_trans d.trans _) (wd (d.rank_mem hbd))
    (wd (d.rank_mem a.height)) (wd hbd) (wd a.height) (w.intersection wg (wd hlow))
    (pull_mem w (wd C.known) (wd hR) wg) ne (wd graph) hk hei moves

end
end CanonicalContinuum.Flat.Shift
