import Foundations.Attractor

/-! Simultaneous minimal ranks and the safety region. -/
namespace UniversalDet.Foundations.Arena
noncomputable section
open ZFSet Search.Code.Listing
variable {M B R O T F G x y a b : Z}

theorem Step.map (s : Step B R O T x a F)
    (k : ∀ y ∈ B, Lower a F y → Lower b G y) : Step B R O T x b G := by
  rcases s with t|⟨p,q⟩
  · exact .inl t
  refine .inr ⟨?_,fun h y hy e => k _ hy (q h y hy e)⟩
  intro h
  obtain ⟨y,hy,e,r⟩ := p h
  exact ⟨y,hy,e,k _ hy r⟩

def Ranks (M B R O T F : Z) :=
  ∀ x a, pair x a ∈ F ↔ x ∈ B ∧ a ∈ M ∧ Minimal M B R O T x a

namespace Ranks
variable (f : Ranks M B R O T F)
include f

theorem unique (m : ModelsZF M) : UniqueValues F := by
  intro x a b h k
  obtain ⟨hx,ha,t⟩ := (f _ _).mp h
  exact (minimum m (mem_sep.mpr ⟨hx,a,ha,t.1⟩ : x ∈ region M B R O T)).unique
    ⟨ha,t⟩ ((f _ _).mp k).2

theorem valid (m : ModelsZF M) : Valid M B R O T F := by
  intro x hx a ha e
  obtain ⟨G,hg,v,t⟩ := ((f x a).mp e).2.2.1
  obtain ⟨o,s⟩ := v x hx a ha t
  refine ⟨o,s.map ?_⟩
  rintro y hy ⟨b,hb,k⟩
  have h := m.trans _ ha hb
  have r : Mark M B R O T y b := ⟨G,hg,v,k⟩
  obtain ⟨c,⟨hc,l⟩,_⟩ := minimum m (mem_sep.mpr ⟨hy,b,h,r⟩ : y ∈ region M B R O T)
  refine ⟨c,?_,(f _ _).mpr ⟨hy,hc,l⟩⟩
  rcases l.le hy hc h r with lt|rfl
  · exact (ordinal_iff.mp o).isTransitive _ hb lt
  · exact hb

theorem ranked (h : pair x a ∈ F) : x ∈ region M B R O T := by
  obtain ⟨hx,ha,k⟩ := (f x a).mp h
  exact mem_sep.mpr ⟨hx,a,ha,k.1⟩

theorem bounded (m : ModelsZF M) (hx : x ∈ region M B R O T) :
    Lower F.rank.toZFSet F x := by
  obtain ⟨a,⟨ha,k⟩,_⟩ := minimum m hx
  have e := (f x a).mpr ⟨sep_subset hx,ha,k⟩
  have h : a.rank < F.rank :=
    ((rank_lt_of_mem (show a ∈ ({x,a} : Z) from mem_pair.mpr (.inr rfl))).trans
      (rank_lt_of_mem (show ({x,a} : Z) ∈ pair x a by simp [pair]))).trans (rank_lt_of_mem e)
  refine ⟨a,?_,e⟩
  rw [← (k.1.ordinal (sep_subset hx) ha).toZFSet_rank_eq]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr h

theorem add (m : ModelsZF M) (hb : B ∈ M) (hf : F ∈ M) (hx : x ∈ B)
    (s : Step B R O T x F.rank.toZFSet F) : x ∈ region M B R O T := by
  let a := F.rank.toZFSet
  have ha := m.rankOrdinal hf
  have hg := m.adjoin (m.ordered (m.trans _ hb hx) ha) hf
  refine mem_sep.mpr ⟨hx,a,ha,_,hg,?_,mem_insert _ _⟩
  intro y hy b h e
  suffices OrdinalTest b ∧ Step B R O T y b F from
    ⟨this.1,this.2.map (fun _ _ ⟨c,hc,k⟩ => ⟨c,hc,mem_insert_of_mem _ k⟩)⟩
  rcases mem_insert_iff.mp e with e|e
  · obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨ordinal_iff.mpr (isOrdinal_toZFSet _),s⟩
  · exact f.valid m _ hy _ h e

theorem outside (m : ModelsZF M) (hb : B ∈ M) (hf : F ∈ M) (hx : x ∈ B)
    (h : x ∉ region M B R O T) :
    x ∉ T ∧ (x ∈ O → ∀ y ∈ B, pair x y ∈ R → y ∉ region M B R O T) ∧
      (x ∉ O → ∃ y ∈ B, pair x y ∈ R ∧ y ∉ region M B R O T) := by
  have no := fun t => h (f.add m hb hf hx t)
  refine ⟨fun k => no (.inl k),?_,?_⟩
  · intro i y hy e r
    exact no (.inr ⟨fun _ => ⟨y,hy,e,f.bounded m r⟩,fun j => (j i).elim⟩)
  · intro i
    by_contra! neg
    exact no (.inr ⟨fun j => (i j).elim,fun _ y hy e => f.bounded m (neg y hy e)⟩)

end Ranks
end
end UniversalDet.Foundations.Arena
