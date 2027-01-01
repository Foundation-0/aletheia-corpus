import Foundations.PairList

/-! One set of ordinal indices suffices to recover the list of measures.
The membership test uses only the enumeration, algebra, and restricted graph. -/
namespace UniversalDet.Foundations.Extender
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Berkeley Measure Preserve
variable {M D V J C I B F R Y X G : Z} {κ δ η θ ζ : Ord} {i : Z → Z}
variable {L a p : Z}

def Reads (W L C G a : Z) :=
  ∃ p ∈ W, pair a p ∈ L ∧ ∃ x ∈ W, ∃ U ∈ W, p = pair x U ∧
    (∀ z ∈ U, z ∈ C) ∧ ∀ z ∈ C, z ∈ U ↔ ∃ b ∈ W, pair z b ∈ G ∧ x ∈ b

theorem reads_code {α : Type} (l c g a : α) : Expressible
    (fun W (v : α → Z) => Reads W (v l) (v c) (v g) (v a)) := by
  unfold Reads
  firstOrder

def record (V X L C G : Z) := X.sep (Reads V L C G)

theorem record_mem (v : ModelsZF V) (hx : X ∈ V) (hl : L ∈ V)
    (hc : C ∈ V) (hg : G ∈ V) : record V X L C G ∈ V :=
  (reads_code (some 0) (some 1) (some 2) none).sep v hx ![L,C,G]
    (by intro k; fin_cases k; exact hl; exact hc; exact hg)

theorem reads_graph (v : ModelsZF V) (hl : L ∈ V) (hg : graphOn C i ∈ V)
    (uniq : UniqueValues L) (h : pair a p ∈ L) :
    Reads V L C (graphOn C i) a ↔ ∃ x : Z, p = pair x (derived C i x) := by
  have hp := snd_in v.trans (v.trans _ hl h)
  constructor
  · rintro ⟨q,_,b,x,_,U,_,e,s,r⟩
    refine ⟨x,(uniq h b).trans (e.trans (pair_inj.mpr ⟨rfl,?_⟩))⟩
    ext z
    rw [derived,mem_sep]
    constructor
    · intro hz
      obtain ⟨y,_,hy,k⟩ := (r _ (s _ hz)).mp hz
      exact ⟨s _ hz,(pair_graphOn.mp hy).2 ▸ k⟩
    · rintro ⟨hz,k⟩
      have g : pair z (i z) ∈ graphOn C i := pair_graphOn.mpr ⟨hz,rfl⟩
      exact (r z hz).mpr ⟨_,snd_in v.trans (v.trans _ hg g),g,k⟩
  · rintro ⟨x,rfl⟩
    refine ⟨_,hp,h,x,fst_in v.trans hp,_,snd_in v.trans hp,rfl,fun _ t => (mem_sep.mp t).1,?_⟩
    intro z hz
    constructor
    · intro t
      have g : pair z (i z) ∈ graphOn C i := pair_graphOn.mpr ⟨hz,rfl⟩
      exact ⟨_,snd_in v.trans (v.trans _ hg g),g,(mem_sep.mp t).2⟩
    · rintro ⟨y,_,hy,k⟩
      exact mem_sep.mpr ⟨hz,(pair_graphOn.mp hy).2 ▸ k⟩

theorem decode (v : ModelsZF V) (n : ModelsZF J) (sub : J ⊆ V)
    (hi : I ∈ J) (hb : B ∈ J) (hl : L ∈ J) (hg : graphOn C i ∈ V)
    (uniq : UniqueValues L) (covers : Covers X (prod I B) L)
    (bd : ∀ x ∈ I, derived C i x ∈ B) (h : record V X L C (graphOn C i) ∈ J) :
    graphOn I (derived C i) ∈ J := by
  let T := record V X L C (graphOn C i)
  have e : graphOn I (derived C i) = (prod I B).sep (fun p => ∃ a ∈ T, pair a p ∈ L) := by
    ext p
    rw [mem_sep]
    constructor
    · intro r
      obtain ⟨x,hx,rfl⟩ := mem_graphOn.mp r
      have k := pair_mem_prod.mpr ⟨hx,bd _ hx⟩
      obtain ⟨a,ha,t⟩ := covers _ k
      exact ⟨k,a,mem_sep.mpr ⟨ha,(reads_graph v (sub hl) hg uniq t).mpr ⟨x,rfl⟩⟩,t⟩
    · rintro ⟨k,a,ha,t⟩
      obtain ⟨x,rfl⟩ := (reads_graph v (sub hl) hg uniq t).mp (mem_sep.mp ha).2
      exact pair_graphOn.mpr ⟨(pair_mem_prod.mp k).1,rfl⟩
  rw [e]
  have code : Expressible (fun _ (w : Option (Fin 2) → Z) =>
      ∃ a ∈ w (some 0), pair a (w none) ∈ w (some 1)) := by firstOrder
  exact code.sep n (n.product hi hb) ![T,L] (by intro k; fin_cases k; exact h; exact hl)

end
end UniversalDet.Foundations.Extender
