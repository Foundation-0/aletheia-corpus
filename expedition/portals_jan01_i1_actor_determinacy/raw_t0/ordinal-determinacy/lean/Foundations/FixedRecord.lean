import Foundations.RecordTransfer

/-! The ordinal code is canonical whenever the moving graph can be
named in the comparison collapses. -/
namespace UniversalDet.Foundations.Extender
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Berkeley Measure Preserve
variable {M D V J C I B F R Y X G : Z} {κ δ η θ ζ : Ord} {i : Z → Z}
open Successor
variable {s : OrdinaryTower V κ} {H : s.Index → Z} {A L : Z} {α β : Type}

theorem Named.inside (n : Named s H A) (k : s.Index) : (s.images k).map A ∈ H k := by
  obtain ⟨_,_,_,_,_,e⟩ := n
  exact (e k).1

theorem read_at (v : ModelsZF V) (hk : κ.toZFSet ∈ V) (h : Compares s H)
    (hx : X ∈ V) (hl : L ∈ V) (hc : C ∈ V) (hg : G ∈ V)
    (l : Named s H L) (g : Named s H G) (k : s.Index) (a : Z) :
    a ∈ (s.images k).map (record V X L C G) ↔
      a ∈ (s.images k).map X ∧
      Reads (H k) ((s.images k).map L) ((s.images k).map C) ((s.images k).map G) a := by
  let j := s.images k
  have m := (full_collapse_zf v hk (h k).1).trans
  constructor
  · intro t
    have ha := j.trans _ (j.elem.maps (record_mem v hx hl hc hg)) t
    obtain ⟨b,r⟩ := (read_move v j hx hl hc hg ha).mp t
    exact ⟨b,read_up j.trans m (j.elem.maps hg) (l.inside k) (g.inside k) r⟩
  · rintro ⟨b,r⟩
    have ha := j.trans _ (j.elem.maps hx) b
    exact (read_move v j hx hl hc hg ha).mpr
      ⟨b,read_up m j.trans (g.inside k) (j.elem.maps hl) (j.elem.maps hg) r⟩

theorem fixed_record (v : ModelsZF V) (hk : κ.toZFSet ∈ V) (h : Compares s H)
    (hx : OrdSet V X) (hl : L ∈ V) (hc : C ∈ V) (hg : G ∈ V)
    (x : Fixed s X) (l : Named s H L) (c : Named s H C) (g : Named s H G) :
    Fixed s (record V X L C G) := by
  intro j k
  ext a
  rw [read_at v hk h hx.1 hl hc hg l g j,read_at v hk h hx.1 hl hc hg l g k,x j k]
  exact and_congr_right fun t => same_read v hk h l c g (image_member_old s hx k t) j k

theorem records (v : ModelsZFC V) (cnt : (V : Set Z).Countable)
    (unb : UnboundedSupercompacts V) (supply : Cross.Supply V)
    (sc : SupercompactIn V κ) (r : RepresentsAll s)
    (ord : ∀ a ∈ V, a.IsOrdinal → Fixed s a) (h : Compares s H)
    (hc : C ∈ (N V).carrier) (hg : G ∈ V) (g : Named s H G) :
    RecordsIn V (N V).carrier C G := by
  intro γ hx L hl
  have hxv := Berkeley.sub V hx
  have hlv := Berkeley.sub V hl
  have hcv := Berkeley.sub V hc
  have hr := record_mem v.1 hxv hlv hcv hg
  have o := isOrdinal_toZFSet γ
  refine canonical_mem v.1 hr ((Cross.canonical_iff v cnt unb supply sc s r
    ⟨hr,fun _ t => o.mem (mem_sep.mp t).1⟩).mpr ?_)
  exact fixed_record v.1 sc.2.1.1 h ⟨hxv,fun _ t => o.mem t⟩ hlv hcv hg (ord _ hxv o)
    (names_inner v cnt unb supply sc r ord h hl)
    (names_inner v cnt unb supply sc r ord h hc) g

end
end UniversalDet.Foundations.Extender
