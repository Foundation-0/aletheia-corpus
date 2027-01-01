import Foundations.FusionOrder
import Foundations.FusionGeneric
import Foundations.Preparation

/-! A small extra band supplies an atomless quotient, disjoint
from the original conditions by rank. -/
namespace UniversalDet.Foundations.Fusion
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

def sums (K A B : Z) := (((⋃₀ A) ∪ (⋃₀ B)).powerset ∩ K).sep fun x =>
  ∃ a ∈ A, ∃ b ∈ B, (∀ z ∈ x, z ∈ a ∨ z ∈ b) ∧ (∀ z ∈ a, z ∈ x) ∧ ∀ z ∈ b, z ∈ x

theorem sums_mem (k : ModelsZF K) (ha : A ∈ K) (hb : B ∈ K) :
    sums K A B ∈ K := by
  have c : Expressible (fun _ (u : Option (Fin 2) → Z) =>
    ∃ a ∈ u (some 0), ∃ b ∈ u (some 1), (∀ z ∈ u none, z ∈ a ∨ z ∈ b) ∧
      (∀ z ∈ a, z ∈ u none) ∧ ∀ z ∈ b, z ∈ u none) := by firstOrder
  exact c.sep k (k.power _ (k.un (k.union _ ha) (k.union _ hb))) ![A,B]
    (by intro i; fin_cases i; exact ha; exact hb)

theorem sums_split (k : ModelsZF K) (ha : A ∈ K) (hb : B ∈ K)
    (ea : (∅ : Z) ∈ A) (eb : (∅ : Z) ∈ B)
    (dis : ∀ p ∈ A, ∀ q ∈ B, ∀ z ∈ p, z ∉ q) : Split (sums K A B) A B := by
  have join (p) (hp : p ∈ A) (q) (hq : q ∈ B) : p ∪ q ∈ sums K A B := by
    refine mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr ?_,
      k.un (k.trans _ ha hp) (k.trans _ hb hq)⟩,_,hp,_,hq,fun _ z => mem_union.mp z,
      fun _ z => mem_union.mpr (.inl z),fun _ z => mem_union.mpr (.inr z)⟩
    exact fun _ z => mem_union.mpr ((mem_union.mp z).imp
      (fun t => mem_sUnion.mpr ⟨_,hp,t⟩) (fun t => mem_sUnion.mpr ⟨_,hq,t⟩))
  refine ⟨fun x h => ?_,fun x h => ?_,dis,join,?_⟩
  · have e : x ∪ (∅ : Z) = x := by ext; simp
    exact e ▸ join _ h _ eb
  · have e : (∅ : Z) ∪ x = x := by ext; simp
    exact e ▸ join _ ea _ h
  intro x hx
  obtain ⟨p,hp,q,hq,s,t,u⟩ := (mem_sep.mp hx).2
  exact ⟨_,hp,_,hq,ZFSet.ext fun _ => ⟨fun l => mem_union.mpr (s _ l),
    fun l => (mem_union.mp l).elim (t _) (u _)⟩⟩

theorem apart (h : A.rank < α) (β : Ord) :
    ∀ p ∈ A, ∀ q ∈ band α β, ∀ z ∈ p, z ∉ q := by
  intro p hp q hq z hz u
  obtain ⟨n,hn,c,hc,x,hx,rfl⟩ := (levy_mem.mp (mem_sep.mp hq).1).2.2 _ u
  apply (mem_sep.mp hq).2 _ u
  have t : c ∈ α.toZFSet := by
    have e : pair (pair n c) x ∈ vonNeumann α :=
      mem_vonNeumann.mpr ((rank_lt_of_mem hz).trans ((rank_lt_of_mem hp).trans h))
    have d := snd_in (isTransitive_vonNeumann α) (fst_in (isTransitive_vonNeumann α) e)
    have l := Ordinal.toZFSet_mem_toZFSet_iff.mpr (mem_vonNeumann.mp d)
    rwa [((isOrdinal_toZFSet _).mem hc).toZFSet_rank_eq] at l
  exact pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨hn,t⟩,(isOrdinal_toZFSet α).mem_trans hx t⟩

end
end UniversalDet.Foundations.Fusion
