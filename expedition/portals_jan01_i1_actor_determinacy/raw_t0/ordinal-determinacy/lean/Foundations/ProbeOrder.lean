import Foundations.ProbeSpace

/-! First-order definitions of both comparisons and the signed club tests.
The graph is directed from a function to its strict predecessors. -/
namespace UniversalDet.Foundations.GHCode
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor
variable {M B Y S : Z} {δ : Ord} {ι : Type}

def Cmp (strict : Bool) (M w Y p q : Z) :=
  ∃ X ∈ M, ∃ F ∈ M, p = pair X F ∧ ∃ U ∈ M, ∃ G ∈ M, q = pair U G ∧
    ∃ V ∈ M, ClubCode.Space M w X V ∧ ∃ W ∈ M, ClubCode.Space M w U W ∧
    ∃ D ∈ M, (∀ z ∈ M, z ∈ D ↔ z ∈ X ∨ z ∈ U) ∧
    ∃ C ∈ M, ClubCode.Club M w D C ∧ ∀ a ∈ C, CompareAt strict X V F U W G Y a

def Chosen (yes : Bool) (M w Y p S : Z) :=
  ∃ X ∈ M, ∃ F ∈ M, p = pair X F ∧ ∃ C ∈ M, ClubCode.Club M w X C ∧
    ∀ a ∈ C, ∃ x ∈ Y, pair a x ∈ F ∧ sign yes x S

def Edges (M w Y B R : Z) :=
  ∀ p ∈ B, ∀ q ∈ B, pair p q ∈ R ↔ Cmp true M w Y q p

set_option maxHeartbeats 1200000 in
theorem cmp_code (strict : Bool) (w y p q : ι) :
    Expressible (fun M r => Cmp strict M (r w) (r y) (r p) (r q)) := by
  unfold Cmp
  iterate 2
    apply Expressible.bound
    apply Expressible.bound
    apply Expressible.conj
    · firstOrder
  iterate 2
    apply Expressible.bound
    apply Expressible.conj (ClubCode.space_code _ _ _)
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply Expressible.bound
  apply Expressible.conj (ClubCode.club_code _ _ _)
  cases strict <;> simp only [CompareAt, Restricts, rel, Bool.false_eq_true, ↓reduceIte] <;> firstOrder

theorem chosen_code (yes : Bool) (w y p s : ι) :
    Expressible (fun M r => Chosen yes M (r w) (r y) (r p) (r s)) := by
  unfold Chosen
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply Expressible.bound
  apply Expressible.conj (ClubCode.club_code _ _ _)
  cases yes <;> simp only [sign,Bool.false_eq_true,↓reduceIte] <;> firstOrder

theorem edges_code (w y b r : ι) :
    Expressible (fun M v => Edges M (v w) (v y) (v b) (v r)) := by
  unfold Edges
  apply Expressible.boundedAll
  apply Expressible.boundedAll
  apply Expressible.iff
  · firstOrder
  apply cmp_code

theorem cmp_iff (strict : Bool) {f g : Probe M Y δ} (m : ModelsZF M)
    (hf : f.Visible M) (hg : g.Visible M) :
    Cmp strict M omegaZ Y (label f) (label g) ↔ GH strict M f g := by
  have hd := m.un f.inside g.inside
  constructor
  · rintro ⟨X,_,F,_,e,U,_,G,_,e',V,hv,v,W,hw,w,D,dm,d,C,hc,c,t⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e'
    obtain rfl := ClubCode.unique m hv v
    obtain rfl := ClubCode.unique m hw w
    have eq : D = f.support ∪ g.support := by
      ext z
      exact ⟨fun k => mem_union.mpr ((d _ (m.trans _ dm k)).mp k),
        fun k => (d _ (m.trans _ hd k)).mpr (mem_union.mp k)⟩
    subst D
    have l := (ClubCode.club m hd hc).mp c
    exact ⟨_,l,fun {_} h => mem_sep.mpr ⟨l.domain h,t _ h⟩⟩
  rintro ⟨C,c,l⟩
  exact ⟨_,f.inside,_,hf,rfl,_,g.inside,_,hg,rfl,_,countable_in m f.inside,
    ClubCode.space M _,_,countable_in m g.inside,ClubCode.space M _,_,hd,
    fun _ _ => mem_union,_,c.member,(ClubCode.club m hd c.member).mpr c,
    fun _ h => (mem_sep.mp (l h)).2⟩

theorem chosen_iff (yes : Bool) {f : Probe M Y δ} (m : ModelsZF M) (hf : f.Visible M) :
    Chosen yes M omegaZ Y (label f) S ↔ Tests yes M f S := by
  constructor
  · rintro ⟨X,_,F,_,e,C,hc,c,t⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    have l := (ClubCode.club m f.inside hc).mp c
    exact ⟨_,l,fun {_} h => mem_sep.mpr ⟨l.domain h,t _ h⟩⟩
  rintro ⟨C,c,l⟩
  exact ⟨_,f.inside,_,hf,rfl,_,c.member,(ClubCode.club m f.inside c.member).mpr c,
    fun _ h => (mem_sep.mp (l h)).2⟩

theorem make_edges (m : ModelsZF M) (hy : Y ∈ M) (hb : B ∈ M) :
    ∃ R ∈ M, Edges M omegaZ Y B R := by
  have c : Expressible (fun M (v : Option (Fin 3) → Z) =>
      ∃ p ∈ v (some 0), ∃ q ∈ v (some 0), v none = pair p q ∧
        Cmp true M (v (some 1)) (v (some 2)) q p) := by
    apply Expressible.bounded
    apply Expressible.bounded
    apply Expressible.conj
    · firstOrder
    apply cmp_code
  refine ⟨_,c.sep m (m.product hb hb) ![B,omegaZ,Y]
    (by intro i; fin_cases i; exact hb; exact m.omega_mem; exact hy),?_⟩
  intro p hp q hq
  constructor
  · intro h
    obtain ⟨x,_,y,_,e,t⟩ := (mem_sep.mp h).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact t
  exact fun h => mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hp,hq⟩,_,hp,_,hq,rfl,h⟩

end
end UniversalDet.Foundations.GHCode
