import Foundations.PartialsCommon
import Foundations.SimultaneousModels

/-! Every partial generic in the tower extension has a name strictly
below the tower height. We trim the truth table on a bounded suborder. -/
namespace UniversalDet.Foundations.Double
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

theorem nice (m : ModelsZF M) (ht : t ∈ M) (i : t ∈ g)
    (hy : Y ∈ M) (hq : Q ∈ M) (hu : U ∈ M)
    (s : H ⊆ Y) (r : ∀ x ∈ Y, x ∈ H ↔ ∃ p ∈ g ∩ Q, pair x p ∈ U) :
    ∃ τ ∈ M, val g τ = H := by
  obtain ⟨B,hb,w,b,_⟩ := m.bound (check_mem m ht hy) ht
  have box : ∀ x ∈ Y, check t x ∈ B :=
    fun _ h => fst_in w (w _ b (mem_check.mpr ⟨_,h,rfl⟩))
  let τ := (prod B Q).sep fun z =>
    ∃ x ∈ Y, ∃ p ∈ Q, ∃ y ∈ M, Trace Collects M t x y ∧ z = pair y p ∧ pair x p ∈ U
  have code : Expressible (fun W (v : Option (Fin 4) → Z) =>
    ∃ x ∈ v (some 0), ∃ p ∈ v (some 1), ∃ y ∈ W, Trace Collects W (v (some 2)) x y ∧
      v none = pair y p ∧ pair x p ∈ v (some 3)) := by
    iterate 2 apply Expressible.bounded
    apply Expressible.bound
    apply Expressible.conj (trace_code collects_code _ _ _)
    firstOrder
  have h : τ ∈ M := code.sep m (m.product hb hq) ![Y,Q,t,U] (by
    intro j; fin_cases j; exact hy; exact hq; exact ht; exact hu)
  refine ⟨τ,h,?_⟩
  ext z
  rw [mem_val]
  constructor
  · rintro ⟨y,p,hp,k,rfl⟩
    obtain ⟨x,hx,q,hq',a,ha,c,e,l⟩ := (mem_sep.mp k).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    rw [(check_iff m ht (m.trans _ hy hx) ha).mp c,val_check i]
    exact (r _ hx).mpr ⟨_,mem_inter.mpr ⟨hp,hq'⟩,l⟩
  intro hz
  have x := s hz
  obtain ⟨p,hp,h⟩ := (r _ x).mp hz
  obtain ⟨a,l⟩ := mem_inter.mp hp
  have y := check_mem m ht (m.trans _ hy x)
  exact ⟨_,_,a,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨box _ x,l⟩,_,x,_,l,_,y,
    (check_iff m ht (m.trans _ hy x) y).mpr rfl,rfl,h⟩,val_check i z⟩

theorem small_name (w : Founded M κ g) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (hh : H ∈ Partials.conditions M κ (extension M g)) :
    ∃ τ ∈ rankIn M κ, val g τ = H := by
  obtain ⟨h,α,l,r⟩ := Partials.inside.mp hh
  have k := Magidor.cut w.model.1 w.card
  have y := small_levy w.model.1 w.card l
  obtain ⟨f,hf,e⟩ := Fusion.enumerate w y h (fun _ a => r.cond _ a) r.nonempty
  obtain ⟨Q,hq,S,_,b,z,a⟩ := Subtower.localized w.model cnt unb w.card w.gen (low y) f hf
  have u : H ∈ extension M (g ∩ Q) := by
    rw [e]
    exact values_mem (b.zf z) (b.zf z).omega_mem (b.ground z (low y)) a
  obtain ⟨T,t,c,_⟩ := positive_table b z u (low y)
  have d := k.product y hq
  have i := Cross.subset_in d (w.model.1.intersection t (low d)) (fun _ h => (mem_inter.mp h).2)
  have top := Tower.top w.model.1 w.card
  apply nice k (mem_sep.mp top.1).1 (top.member w.gen) y hq i (fun _ j => r.cond _ j)
  intro x hx
  rw [c _ hx]
  exact ⟨fun ⟨_,hp,j⟩ => ⟨_,hp,mem_inter.mpr ⟨j,pair_mem_prod.mpr ⟨hx,(mem_inter.mp hp).2⟩⟩⟩,
    fun ⟨_,hp,j⟩ => ⟨_,hp,(mem_inter.mp j).1⟩⟩

end
end UniversalDet.Foundations.Double
