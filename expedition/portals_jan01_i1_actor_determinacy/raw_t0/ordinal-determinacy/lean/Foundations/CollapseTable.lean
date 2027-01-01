import Foundations.Compatible

/-! Every subset of the bound in a comparison collapse can be read
from a table of small conditions belonging to the ground. -/
namespace UniversalDet.Foundations.Extender
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Berkeley Measure Preserve
variable {M D V J C I B F R Y X G : Z} {κ δ η θ ζ : Ord} {i : Z → Z}
open Successor
variable {s : OrdinaryTower V κ} {H : s.Index → Z} {A L : Z} {α β : Type}
variable {K P Q T S X' a b : Z}
open Search.Code.Collapse Forcing
variable {x g : Z}

theorem ground_table (b : Forcing.Base V P R) (ht : IsTop P R T)
    (gen : Generic V P R g) (hk : K ∈ V) (sub : P ⊆ K) (hx : X ∈ V)
    (h : x ∈ extension V g) (inc : x ⊆ X) :
    ∃ U ∈ V, U ⊆ prod K X ∧ Uses K X U g x := by
  obtain ⟨n,hn,rfl⟩ := (eval_extension V g x).mp h
  obtain ⟨A,ha,t⟩ := Persist.table_exists b ht hn hx
  refine ⟨_,b.model.intersection (b.model.product hk hx) ha,
    fun _ k => (mem_inter.mp k).1,⟨fun _ u => inc u,?_⟩⟩
  intro a w
  constructor
  · intro hit
    have av := b.model.trans _ hx w
    have tv := b.point ht.1
    have e : Holds (extension V g) (Form.mem (0 : Fin 2) 1) (val g ∘ ![check T a,n]) := by
      change val g (check T a) ∈ val g n
      rwa [val_check (ht.member gen)]
    obtain ⟨q,hq,f⟩ := (b.truth gen _ _ (by intro i; fin_cases i; exact check_mem b.model tv av; exact hn)).mp e
    have l := gen.cond _ hq
    exact ⟨q,sub l,hq,mem_inter.mpr ⟨pair_mem_prod.mpr ⟨sub l,w⟩,
      (t q l a w).mpr ((Persist.entry_iff b.model tv av).mpr f)⟩⟩
  · rintro ⟨q,_,hq,k⟩
    exact t.sound b ht hn hx gen hq w (mem_inter.mp k).2

theorem collapse_table (v : ModelsZF V) (sc : SupercompactIn V κ) (c : FullCollapse V κ D)
    (hx : X ∈ V) (h : x ∈ D) (inc : x ⊆ X) :
    ∃ U ∈ V, U ⊆ prod (rankIn V κ) X ∧ ∃ g ∈ D, Uses (rankIn V κ) X U g x := by
  obtain ⟨_,g,hg,_,e⟩ := c
  have gen := reverse_generic (P := levy κ) (fun _ => levy_mem) hg
  have hd := sc.2.1.1
  have b := levy_order v hd
  have sub : levy κ ⊆ rankIn V κ :=
    fun _ k => rankIn_iff.mpr ⟨b.point k,condition_rank (sc.2.1.limit v sc.1.le) sc.1 k⟩
  rw [Small.extension_eq (raw_valuation e v.trans).universe_eq] at h ⊢
  obtain ⟨U,u,r,t⟩ := ground_table b (Collapse.top _) gen (v.rank_mem hd) sub hx h inc
  exact ⟨U,u,r,g,b.generic_mem gen,t⟩

end
end UniversalDet.Foundations.Extender
