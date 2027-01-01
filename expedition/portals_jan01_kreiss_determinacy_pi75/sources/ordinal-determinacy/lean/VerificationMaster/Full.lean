import VerificationMaster.Traces

namespace VerificationMaster.SC
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Measure TA Boundary
variable {M I U J W F A B X Y R x y H T D S : Z} {δ κ η α β : Ord} {p : Z → Z → Prop}

open Foundations Comparison.Hull Limit.Hierarchy
def Full (M D : Z) := ∀ x ∈ D, powers M x ⊆ D

theorem full (m : ModelsZFC M) (x : X ∈ M) (h : H ∈ M)
    (good : ∀ y ∈ H, y ∈ X → Trace M X y H) :
    Full M (Comparison.Hull.model (H ∩ X)) := by
  let J := H ∩ X
  let F := graphOn J (collapse J)
  have a := m.1
  have j : J ∈ M := (Tm.inter (α := Unit) a (Tm.const h) (Tm.const x)).closed (fun _ => H) (fun _ => h)
  have g : F ∈ M := (Foundations.Hull.internal m j).2
  intro y hy Y hY
  obtain ⟨u,i,rfl⟩ := mem_model.mp hy
  have c := mem_inter.mp i
  have hu := a.trans _ x c.2
  obtain ⟨l,r⟩ := mem_powers.mp hY
  let B := u.sep (fun z => z ∈ J ∧ ev F z ∈ Y)
  have o : B ∈ powers M u := mem_powers.mpr ⟨Rel.sep a hu (by model),sep_subset⟩
  obtain ⟨A,k,w,p⟩ := good u c.1 c.2 _ o
  apply mem_model.mpr
  refine ⟨A,mem_inter.mpr ⟨k,w⟩,?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨b,u',e,rfl⟩ := mem_collapse.mp hz
    have q := (mem_sep.mp ((p b (mem_inter.mp e).1).mpr u')).2.2
    rwa [show ev F b = collapse J b from ev_graph e] at q
  intro hz
  obtain ⟨b,u',e,v⟩ := mem_collapse.mp (r hz)
  refine mem_collapse.mpr ⟨b,(p _ (mem_inter.mp e).1).mp ?_,e,v⟩
  exact mem_sep.mpr ⟨u',e,by rwa [show ev F b = collapse J b from ev_graph e,v]⟩

theorem rank_eq (m : ModelsZF M) (d : D ∈ M)
    (a : Full M D) (c : ∀ i < κ, rankIn D i ∈ D) :
    rankIn D κ = rankIn M κ := by
  induction κ using WellFounded.induction (wellFounded_lt : WellFounded ((· < ·) : Ord → Ord → Prop)) with
  | h κ ih =>
    ext x
    rw [rankIn_iff,rankIn_iff]
    refine ⟨fun h => ⟨m.trans _ d h.1,h.2⟩,?_⟩
    rintro ⟨hx,k⟩
    refine ⟨a _ (c x.rank k) (mem_powers.mpr ⟨hx,?_⟩),k⟩
    rw [ih _ k (fun i hi => c _ (hi.trans k))]
    exact (subset_rank m.trans hx).mpr le_rfl

theorem full_value (m : ModelsZF M) (d : D ∈ M) (t : D.IsTransitive)
    (a : Full M D) (x : X ∈ D) (v : Value D κ.toZFSet X) : X = rankIn M κ := by
  obtain ⟨G,g,h,r⟩ := v
  have c := correct t h
  exact ((row_iff t c x).mp r).trans (rank_eq m d a (fun _ l => (c _ l).1))

theorem full_rank : Full M (rankIn M κ) := by
  intro x h y k
  obtain ⟨_,a⟩ := rankIn_iff.mp h
  obtain ⟨q,b⟩ := mem_powers.mp k
  exact rankIn_iff.mpr ⟨q,(rank_mono b).trans_lt a⟩

end
end VerificationMaster.SC
