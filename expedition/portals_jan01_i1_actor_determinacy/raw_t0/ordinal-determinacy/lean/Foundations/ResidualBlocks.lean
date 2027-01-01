import Foundations.ResidualWitness

/-! The partial collapse generics named by the common rank trace.
Their heights are bounded by rank, without extra height choices. -/
namespace UniversalDet.Foundations.Residual
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Search.Code.Collapse Limit.Packing
variable {γ μ : Ord}
open Fusion
variable {τ σ ν u v : Z}
open Double
variable {s : Z}

def block (M : Z) (κ : Ord) (S g : Z) := Double.induced M κ g (nodes M κ ∩ S)

def marked (M : Z) (κ : Ord) (x : Z) :=
  (nodes M κ).sep fun r => Covers M κ x r

theorem marked_ideal (d : Ground M κ) (hx : x ∈ levy κ) : marked M κ x ∈ ideals M κ := by
  have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      pair (v (some 0)) (v none) ∈ v (some 1)) := by firstOrder
  have k : marked M κ x ∈ M := c.sep d.model.1 d.nodes_mem ![x,Double.table M κ] (by
    intro j; fin_cases j; exact d.collapse.point hx; exact d.table_mem)
  exact ideal.mpr ⟨k,fun _ l => (mem_sep.mp l).1,
    fun _ a _ b i => mem_sep.mpr ⟨b,d.monotone hx i (mem_sep.mp a).2⟩⟩

theorem block_mem (d : Ground M κ) (gen : Gen M κ g) (hs : S ∈ M) :
    block M κ S g ∈ extension M g :=
  induced_mem (d.run gen) (d.tower.ground gen (d.model.1.intersection d.nodes_mem hs))

theorem block_val (gen : Gen M κ g) (hp : p ∈ g) (h : pair p τ ∈ nodes M κ) (s : pair p τ ∈ S) :
    val g τ ∈ block M κ S g := by
  unfold block Double.induced
  obtain ⟨_,b,c⟩ := Double.node.mp h
  exact mem_sep.mpr ⟨c _ gen hp,_,hp,_,b,mem_inter.mpr ⟨h,s⟩,rfl⟩

theorem short (d : Ground M κ) (lim : IsSuccLimit β) (h : G ∈ block M κ (rankIn M β) g) :
    ∃ α < β, LevyGeneric M α G := by
  unfold block Double.induced at h
  obtain ⟨b,_,_,τ,_,i,rfl⟩ := mem_sep.mp h
  obtain ⟨_,α,l,t⟩ := Partials.inside.mp b
  by_cases a : α < β
  · exact ⟨_,a,t⟩
  have u := (rankIn_iff.mp (snd_in (rankIn_trans d.model.1.trans _) (mem_inter.mp i).2)).2
  have z := (val_rank g τ).trans_lt u
  have j := lim.succ_lt z
  have e := (band_split (j.le.trans (not_lt.mp a))).first d.model.1
    (Preserve.low (small_levy d.model.1 d.card l)) t
  have k : val g τ ⊆ levy (Order.succ (val g τ).rank) :=
    fun _ x => restrict_rank (t.cond _ x) ((rank_lt_of_mem x).trans (lt_succ _))
  rw [Tower.trace_self k] at e
  exact ⟨_,j,e⟩

structure Session (M : Z) (κ β : Ord) (F g : Z) : Prop where
  ground : Ground M κ
  selector : Selector M κ F
  gen : Gen M κ g
  low : β < κ
  high : Ordinal.omega0 < β
  limit : IsSuccLimit β
  meets : Meets M κ F (rankIn M β) g
  columns : ∀ x ∈ levy β, marked M κ x ∈ family M κ F (rankIn M β)

namespace Session
variable (w : Session M κ β F g)
include w

theorem cut : Simultaneous.Cut M κ (rankIn M β) :=
  Simultaneous.rank_cut w.ground.model.1 w.ground.card w.low w.limit

theorem produce (h : pair p τ ∈ nodes M κ) (s : pair p τ ∈ rankIn M β)
    (hd : D ∈ family M κ F (rankIn M β))
    (k : ∃ q ∈ g, can (steps M κ) (rankIn M κ) D (pair p τ) q) :
    ∃ q ∈ g, ∃ σ ∈ rankIn M κ, pair q σ ∈ D ∩ rankIn M β ∧
      val g σ ∈ block M κ (rankIn M β) g ∧ val g τ ⊆ val g σ := by
  obtain ⟨_,a,b⟩ := k
  obtain ⟨q,i,j,σ,l,r,u,rfl,z⟩ := reflect w.ground w.gen w.meets hd h s a b
  have t := w.ground.base.left z
  have y := pairs w.ground.model.1 w.limit _ j _ l
  have v := ((Double.step t h).mp z).2 _ w.gen i
  exact ⟨_,i,_,(Double.node.mp t).2.1,mem_inter.mpr ⟨u,y⟩,block_val w.gen i t y,v⟩

end Session
end
end UniversalDet.Foundations.Residual
