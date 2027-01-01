import UniversalDet.LimitMinimum

/-!
# Compressing a name by one smaller prefix

For x contained in the evaluations of L, consider the subset of L
whose evaluations lie in x. It belongs to the prefix world. The table
of positive answers there, read as a name by the full filter, evaluates
to x. No identification of the two evaluations of a name in L is used.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Forcing Iteration
variable {D V G L x : Z} {κ α : Ord}

def Covered (G L x : Z) : Prop := ∀ y ∈ x, ∃ t ∈ L, val G t = y

def Sizes (D V G : Z) (κ α : Ord) : Prop :=
  ∃ b < κ, ∀ x ∈ rankIn V α, ∃ t ∈ rankIn D b, val G t = x

namespace BoundedExtension
variable (e : BoundedExtension D V G κ)
include e

theorem preimage (hL : L ∈ rankIn D κ) (hx : x ∈ V) :
    L.sep (fun t => val G t ∈ x) ∈ V := by
  have h := e.ground (rankIn_iff.mp hL).1
  let A := graphOn (rankIn D κ) (val G)
  let v := ![A,x]
  have hv : InModel V v := by
    intro i
    fin_cases i
    · exact e.graph
    · exact hx
  have p : Expressible (fun _ (w : Option (Fin 2) → Z) =>
      ∃ y ∈ w (some 1), pair (w none) y ∈ w (some 0)) := by firstOrder
  have eq : L.sep (fun t => val G t ∈ x) = L.sep (fun t => ∃ y ∈ x, pair t y ∈ A) := by
    ext t
    rw [mem_sep,mem_sep]
    apply and_congr_right
    intro ht
    have h' := rankIn_trans e.base.trans κ _ hL ht
    exact ⟨fun hy => ⟨_,hy,pair_graphOn.mpr ⟨h',rfl⟩⟩,
      fun ⟨_,hy,hp⟩ => (pair_graphOn.mp hp).2 ▸ hy⟩
  rw [eq]
  exact p.sep e.model h v hv

theorem shrink (subs : LocalSubsets D G κ) (hL : L ∈ rankIn D κ) :
    ∃ b < κ, ∀ x ∈ extension D G, Covered G L x →
      ∃ t ∈ rankIn D b, val G t = x := by
  obtain ⟨B,hB,T,o,gen,all⟩ := subs L hL
  have lim := e.limit
  have lt := Iteration.rank_prod_lt lim (rankIn_iff.mp hL).2 (rankIn_iff.mp hB).2
  have h := (rankIn_iff.mp hL).1
  obtain ⟨t,ht⟩ := gen.nonempty
  have base : Base D B T := ⟨e.base,o⟩
  have tD := base.point (gen.cond _ ht)
  have eq : extension D G = V := by
    ext y
    exact (eval_extension D G y).trans (e.evaluates y).symm
  refine ⟨_,lim.succ_lt lt,?_⟩
  intro x hx cover
  let X := L.sep (fun u => val G u ∈ x)
  have hX : X ∈ extension D G := eq.symm ▸ e.preimage hL (eq ▸ hx)
  obtain ⟨τ,hτ,hval⟩ := (eval_extension _ _ _).mp (all X hX sep_subset)
  let F := Forcing.table D B T t τ L
  have hF : F ∈ D := table_mem base tD hτ h
  have sub : F ⊆ prod L B := ZFSet.sep_subset
  have hit := reads base gen ht hτ h
  refine ⟨F,rankIn_iff.mpr ⟨hF,(rank_mono sub).trans_lt (Order.lt_succ _)⟩,?_⟩
  ext y
  rw [mem_val]
  constructor
  · rintro ⟨u,p,hp,hup,rfl⟩
    obtain ⟨hu,hb⟩ := pair_mem_prod.mp (sub hup)
    have hm := (hit.truth u hu).mpr ⟨p,mem_inter.mpr ⟨hp,hb⟩,hup⟩
    rw [hval] at hm
    exact (mem_sep.mp hm).2
  · intro hy
    obtain ⟨u,hu,rfl⟩ := cover _ hy
    have hm : u ∈ val (G ∩ B) τ := by rw [hval]; exact mem_sep.mpr ⟨hu,hy⟩
    obtain ⟨p,hp,hup⟩ := (hit.truth u hu).mp hm
    exact ⟨u,p,(mem_inter.mp hp).1,hup,rfl⟩

theorem successor (subs : LocalSubsets D G κ) (s : Sizes D V G κ α) : Sizes D V G κ (α+1) := by
  obtain ⟨i,hi,h⟩ := s
  obtain ⟨b,hb,k⟩ := e.shrink subs (e.rank hi)
  refine ⟨b,hb,?_⟩
  intro x hx
  obtain ⟨xv,lt⟩ := rankIn_iff.mp hx
  apply k x ((eval_extension _ _ _).mpr ((e.evaluates x).mp xv))
  intro y hy
  exact h y (rankIn_iff.mpr ⟨e.model.trans _ xv hy,
    (rank_lt_of_mem hy).trans_le (Order.lt_succ_iff.mp lt)⟩)

end BoundedExtension
end
end UniversalDet.Limit
