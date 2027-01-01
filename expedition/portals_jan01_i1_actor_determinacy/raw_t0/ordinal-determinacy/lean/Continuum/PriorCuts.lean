import Continuum.RunEstimates

/- Reflect one finite simulation test for elementary inclusion of the lower segment. -/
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

variable {τ : Ord}

variable {F x p q r i I : Z}
local notation "Δ" => δ.toZFSet
local notation "src" => rankIn K b

open UniversalDet.Limit.Family
variable {φ : Recurrence.Rule} {σ : Stages.Series}

local notation "P₀" => Family.carrier K σ
local notation "R₀" => Family.relation K σ
local notation "P₁" => Stages.Data.P (σ δ)
local notation "R₁" => Stages.Data.R (σ δ)

def Prior (M a I : Z) :=
  ∃ z ∈ I, a ∈ z ∧ DirectTest M z ∧
    ∃ X ∈ M, Hierarchy.Value M z X ∧ ∃ Y ∈ M, Hierarchy.Value M I Y ∧
      ∃ w ∈ M, Seed.Omega w ∧ ∃ G ∈ M,
        Simulation.Test M w G X Y ∧ ∀ x ∈ X, pair x x ∈ G

theorem prior_code (a i : ι) : Expressible (fun M v => Prior M (v a) (v i)) := by
  unfold Prior
  apply Expressible.bounded
  apply Expressible.conj
  · firstOrder
  apply Expressible.conj
  · apply direct_code
  apply Expressible.bound
  apply Expressible.conj
  · apply Hierarchy.code_value
  apply Expressible.bound
  apply Expressible.conj
  · apply Hierarchy.code_value
  apply Expressible.bound
  apply Expressible.conj
  · apply Seed.omega_code
  apply Expressible.bound
  apply Expressible.conj
  · apply Simulation.test_code
  firstOrder

theorem assignments (m : ModelsZF K) (x : X ∈ K) : Simulation.Complete K X :=
  Simulation.complete m m.trans (fun _ h => h) x (m.power _ (m.product m.omega_mem x))
    (fun _ h => h)

theorem prior_sound (m : ModelsZF K) (x : Reflected K δ)
    (t : Prior K η.toZFSet Δ) : ∃ i > η, i < δ ∧ Reflected K i := by
  obtain ⟨z,k,h,o,X,a,r,Y,b,v,w,_,s,G,g,l,f⟩ := t
  obtain ⟨i,lt,rfl⟩ := Ordinal.mem_toZFSet_iff.mp k
  have u := m.trans _ x.mem k
  obtain rfl := (Hierarchy.value_iff m u a).mp r
  obtain rfl := (Hierarchy.value_iff m x.mem b).mp v
  obtain rfl := Seed.omega_iff.mp s
  obtain ⟨j,_,e,t⟩ := Simulation.sound m a b g m.trans m.omega_mem
    (assignments m a) (assignments m b) l
  have inc : rankIn K i ⊆ rankIn K δ := fun _ a =>
    rankIn_iff.mpr ⟨(rankIn_iff.mp a).1,(rankIn_iff.mp a).2.trans lt⟩
  refine ⟨i,Ordinal.toZFSet_mem_toZFSet_iff.mp h,lt,(direct_iff m u).mp o,
    fun _ a => (rankIn_iff.mp a).1,?_⟩
  intro n φ v p
  have eq : j ∘ v = v := funext fun k => t _ (p k) _ (inc (p k)) (f _ (p k))
  have w := e.2 n φ v p
  rw [eq] at w
  exact w.trans (x.elem.2 n φ v (fun k => inc (p k)))

theorem prior (v : InnerWorld W K) (u : CriticalLinks K.rank K (Adequate W K) δ)
    (i : η < δ) : ∃ a > η, a < δ ∧ Reflected K a := by
  obtain ⟨b,_,c,d,h,p,q,_,bb,cc,_,j,l⟩ := u.2.2 _ u.1
  have x := v.cut u.2.1.1
  have y := v.cut cc.1
  have step := h.trans p
  have e := tagged l (v.cut bb.1).mem p u.2.1.1.2.1
  have z := l.critical.high
  have a := l.critical.source
  have k := a.trans _ z (Ordinal.toZFSet_mem_toZFSet_iff.mpr i)
  have o := v.model
  have test := Simulation.ambient o a l.critical.target (p.trans q).le l.critical.elem
    (fun _ h => by
      obtain ⟨n,rfl⟩ := omegaZ_cases h
      exact l.critical.fixed _ ((Ordinal.natCast_lt_omega0 n).trans e.big)) (a.rank_mem z)
  rw [map_rankIn l.critical.elem a l.critical.target.trans z,l.height,Ordinal.rank_toZFSet,
      nested h.le,nested q.le] at test
  have val : Prior K η.toZFSet c.toZFSet := by
    refine ⟨Δ,Ordinal.toZFSet_mem_toZFSet_iff.mpr step,
      Ordinal.toZFSet_mem_toZFSet_iff.mpr i,(direct_iff o x.mem).mpr x.toDirect,
      _,o.rank_mem x.mem,(Hierarchy.built o x.mem).2,_,o.rank_mem y.mem,(Hierarchy.built o y.mem).2,
      _,o.omega_mem,Seed.omega_iff.mpr rfl,_,l.graph,test,?_⟩
    intro w r
    exact pair_graphOn.mpr ⟨rankIn_iff.mpr ⟨(rankIn_iff.mp r).1,(rankIn_iff.mp r).2.trans h⟩,
      (e.fixed (rankIn_iff.mp r).1 (rankIn_iff.mp r).2).symm⟩
  have m : InModel (rankIn K b) ![η.toZFSet,Δ] := by intro i; fin_cases i; exact k; exact z
  have f := prior_code (0 : Fin 2) 1
  apply prior_sound o x
  apply (f.transfer l.leftCut a.trans o.trans _ m).mp
  apply (f.transfer (combined l) a.trans o.trans _ m).mpr
  change Prior K (j η.toZFSet) (j Δ)
  rwa [l.critical.fixed _ i,l.height]

end
end CanonicalContinuum.Reuse
