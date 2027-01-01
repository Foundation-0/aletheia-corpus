import Continuum.ReflectWorld

/- Reflect to the parameter-free inner world before restricting the graph. -/
namespace CanonicalContinuum.Reuse
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Limit
local notation "Ord" => UniversalDet.Ord
variable {s : Forcing.Presentation} {M N U D W P R A S t X Y z G H : Z}
    {B : Ord → Prop} {α η δ b jmp d : Ord} {j : Z → Z}
local notation "V₁" => extension D G

open UniversalDet.Foundations UniversalDet.Foundations.Preserve

variable {ι : Type} {n : ℕ} {ρ ν β κ : Ord}

open UniversalDet.Search.Code
variable {L : Language} {E : Expanded} {K : Z} {high : Bool}

def tags := tagSet (fun _ => ∅) (fun _ => False)

theorem rank_tag : ∃ L, ∀ M, ModelsZF M → Search.Code.Describes L M ⟨M,tags⟩ := by
  have c : Expressible (fun M (v : Fin 1 → Z) => ∃ x ∈ M, ∃ y ∈ M, RankIs M x y ∧
      ∃ i ∈ M, ∃ p ∈ M, (∀ u ∈ i, ¬ u = u) ∧ p = pair x y ∧ v 0 = pair i p) := by
    apply Expressible.bound
    apply Expressible.bound
    apply Expressible.conj
    · apply rank_is
    firstOrder
  obtain ⟨φ,t⟩ := c
  refine ⟨⟨.eq 0 0,φ⟩,fun M m => ⟨fun _ k => k, fun _ k => ⟨fun _ => k,fun _ => rfl⟩,?_⟩⟩
  intro z k
  refine (t M m.trans (fun _ => False) (fun _ => z) (fun _ => k)).trans ?_
  change _ ↔ tags z
  constructor
  · rintro ⟨x,h,y,a,r,i,_,p,_,e,rfl,g⟩
    have h0 : i = natZ 0 := by
      ext u
      simp [natZ,show u ∉ i from fun f => e _ f rfl]
    exact ⟨0,x,y,by rw [← h0]; exact g,((rankIs_iff m h a).mp r).symm⟩
  rintro ⟨i,x,y,rfl,p⟩
  obtain _|_|i := i
  · have q := snd_in m.trans k
    have a := fst_in m.trans q
    have b' := snd_in m.trans q
    exact ⟨x,a,y,b',(rankIs_iff m a b').mpr (Eq.symm p),_,fst_in m.trans k,_,q,
      by simp [natZ],rfl,rfl⟩
  · exact False.elim (notMem_empty _ p)
  exact False.elim p

theorem cut_limit (m : ModelsZF W) (k : b.toZFSet ∈ W) (s : ModelsZF (rankIn W b)) :
    Order.IsSuccLimit b := by
  apply (noLast_iff _).mp
  have low : Ordinal.omega0 < b := (Ordinal.rank_toZFSet _).symm.trans_lt
    (rankIn_iff.mp s.omega_mem).2
  refine ⟨⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr low,rfl⟩,?_⟩
  intro x t
  obtain ⟨i,h,rfl⟩ := Ordinal.mem_toZFSet_iff.mp t
  have a := Gap.up s (rankIn_iff.mpr ⟨m.trans _ k t,(Ordinal.rank_toZFSet _).trans_lt h⟩)
  exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr ((Ordinal.rank_toZFSet _).symm.trans_lt
    (rankIn_iff.mp a).2),Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ _)⟩

theorem tagged (l : Seed.Link W (rankIn W b) (rankIn W d) δ jmp j)
    (k : b.toZFSet ∈ W) (p : b < jmp) (u : Ordinal.omega0 < δ) :
    Tagged W (fun _ => ∅) (fun _ => False) δ b d j := by
  obtain ⟨L,f⟩ := rank_tag
  exact ⟨l.outer, fun _ a => Limit.Packing.low l.outer k a,
    cut_limit l.outer k l.critical.source,u,
    (Ordinal.rank_toZFSet _).symm.trans_lt (rankIn_iff.mp l.critical.high).2,
    ⟨l.critical.fixed,by rw [l.height]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr p⟩,
    restrict_map (K := rankIn W d) (f _ l.critical.source) (f _ l.critical.target) l.critical.elem⟩

end
end CanonicalContinuum.Reuse
