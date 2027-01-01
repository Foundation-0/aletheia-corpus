import Foundations.OrdinalChart

/-! Use the chart internally in D, and read its labels at any of
the larger model's tower indices. -/
namespace UniversalDet.Foundations.Extender
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Berkeley Measure Preserve
variable {M D V J C I B F R Y X G : Z} {κ δ η θ ζ : Ord} {i : Z → Z}
open Successor
variable {s : OrdinaryTower V κ} {H : s.Index → Z} {A L : Z} {α β : Type}
variable {K P Q T S X' a : Z}
open GHCode
variable {w E z : Z} {ι : Type}

structure Grid (D : Z) (κ : Ord) (Y B R X : Z) (s : OrdinaryTower V κ) : Prop where
  here : X ∈ D
  probes : B ∈ D
  edges : R ∈ D
  chart : Chart D omegaZ (rankIn D κ) Y B R ∅ X
  image : ∀ k, (s.images k).map Y = X
  read : ∀ a ∈ X, ∀ z ∈ B, Stands D omegaZ Y B R ∅ z a →
    ∃ f : Probe D Y κ, f.Visible D ∧ z = label f ∧ Represents s f.support f.graph a

theorem grid_of_chart (b : Board D Y κ D) (c : Board D Y κ V)
    (h : Agreement.ClosedUnderSubsets D V) (r : RepresentsAll b.tower)
    (t : RepresentsAll c.tower) (hd : κ.toZFSet ∈ D)
    (small : ∀ U ∈ V, U.rank < κ → U ∈ D)
    (x : Fixed b.tower Y) (y : Fixed c.tower Y) (hb : B ∈ D) (hr : R ∈ D) (hx : X ∈ D)
    (a : Chart D omegaZ (rankIn D κ) Y B R ∅ X) : Grid D κ Y B R X c.tower := by
  obtain ⟨j⟩ := b.some_index
  have e := (chart_iff b hd r hb a.1 hr a.2.1 hx x).mp a
  refine ⟨hx,hb,hr,a,fun k => (Agreement.same_image b c h r t hd small x y j k).symm.trans (e j),?_⟩
  intro u hu p hp l
  obtain ⟨f,hf,rfl,k⟩ := (stands_iff b hd r hb a.1 hr a.2.1 hp (b.ground.trans _ hx hu)).mp l
  refine ⟨_,hf,rfl,?_⟩
  have o := l.2.1.ordinal hp (b.ground.trans _ hx hu)
  rw [← o.toZFSet_rank_eq] at k ⊢
  exact (c.rep_iff (f := f) (c.sub hf)).mp
    ((Agreement.exact_score b c h r t hd small hf).mp ((b.rep_iff hf).mpr k))

theorem chart_exists (b : Board D Y κ D) (hd : κ.toZFSet ∈ D) (r : RepresentsAll b.tower)
    (fix : Fixed b.tower Y) : ∃ B ∈ D, ∃ R ∈ D, ∃ X ∈ D,
      Chart D omegaZ (rankIn D κ) Y B R ∅ X := by
  obtain ⟨B,hb,u⟩ := make_space b.ground hd b.bound
  obtain ⟨R,hr,v⟩ := make_edges b.ground b.bound hb
  obtain ⟨X,hx,g⟩ := b.tower.common_old b.count b.bound (fun _ a => b.ordinal.mem a) fix
  exact ⟨_,hb,_,hr,_,hx,(chart_iff b hd r hb u hr v hx fix).mpr g⟩

theorem Chart.move (d : ModelsZF D) (v : ModelsZF V)
    (e : Elementary (fun _ => False) D V i) (sm : SmallColumns D V (rankIn V κ) i)
    (sc : SupercompactIn V κ) (kd : rankIn D κ = rankIn V κ) (hy : Y ∈ D)
    (hb : B ∈ D) (hr : R ∈ D) (hx : X ∈ D)
    (a : Chart D omegaZ (rankIn D κ) Y B R ∅ X) :
    Chart V omegaZ (rankIn V κ) (i Y) (i B) (i R) ∅ (i X) := by
  have hk := v.rank_mem sc.2.1.1
  have q := sm _ hk (fun _ k => k)
  have ho : omegaZ ⊆ rankIn V κ :=
    fun _ k => rankIn_iff.mpr ⟨v.trans _ v.omega_mem k,
      (rank_lt_of_mem k).trans ((Ordinal.rank_toZFSet _).trans_lt sc.1)⟩
  rw [kd] at a
  have u : InModel D ![omegaZ,rankIn V κ,Y,B,R,∅,X] := by
    intro j; fin_cases j; exact d.omega_mem; exact q.1; exact hy; exact hb; exact hr; exact d.empty; exact hx
  have t := ((chart_code (0 : Fin 7) 1 2 3 4 5 6).transfer e d.trans v.trans _ u).mp a
  change Chart V (i omegaZ) (i (rankIn V κ)) (i Y) (i B) (i R) (i ∅) (i X) at t
  rwa [(sm _ v.omega_mem ho).2,q.2,(sm _ v.empty (fun _ k => (notMem_empty _ k).elim)).2] at t

end
end UniversalDet.Foundations.Extender
