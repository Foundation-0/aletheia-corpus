import Foundations.PovedaQuotient

/-! The union of an old increasing sequence of conditions in the
projected filter belongs to the filter whenever it is a condition. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}

theorem trace_sequence (m : ModelsZF M) (hp : P ∈ M) (hq : Q ∈ M) (hu : U ∈ M)
    (f : ℕ → Z) (hf : seqZ f ∈ M) (p : ∀ i, f i ∈ P) (q : ∀ i, f i ∩ U ∈ Q) :
    seqZ (fun i => f i ∩ U) ∈ M := by
  let Y := (prod omegaZ Q).sep fun z => ∃ n ∈ omegaZ, ∃ b ∈ Q, z = pair n b ∧
    ∃ a ∈ P, pair n a ∈ seqZ f ∧ Restricts U a b
  have c : Expressible (fun _ (v : Option (Fin 5) → Z) =>
      ∃ n ∈ v (some 0), ∃ b ∈ v (some 1), v none = pair n b ∧
        ∃ a ∈ v (some 2), pair n a ∈ v (some 3) ∧ Restricts (v (some 4)) a b) := by
    unfold Restricts
    firstOrder
  have h : Y ∈ M := c.sep m (m.product m.omega_mem hq) ![omegaZ,Q,P,seqZ f,U] (by
    intro i; fin_cases i; exact m.omega_mem; exact hq; exact hp; exact hf; exact hu)
  have eq : Y = seqZ (fun i => f i ∩ U) := by
    ext z
    constructor
    · intro hz
      obtain ⟨n,hn,b,_,rfl,a,_,e,t⟩ := (mem_sep.mp hz).2
      obtain ⟨i,rfl⟩ := omegaZ_cases hn
      rw [← (seqZ_apply _ _ _).mp e] at t
      exact (seqZ_apply _ _ _).mpr (trace.unique t)
    intro hz
    obtain ⟨i,rfl⟩ := mem_range.mp hz
    exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨natZ_in_omega i,q i⟩,_,natZ_in_omega i,_,q i,rfl,
      _,p i,(seqZ_apply _ _ _).mpr rfl,trace⟩
  rwa [← eq]

theorem joint_member (m : ModelsZFC M) (b : Base M Q (endSteps K Q))
    (cl : LiteralClosed M Q (endSteps K Q)) (gen : Generic M Q (endSteps K Q) H)
    (f : ℕ → Z) (hf : seqZ f ∈ M) (q : ∀ i, f i ∈ H) :
    ∃ r ∈ H, ∀ i, EndExtends K (f i) r := by
  let F : Play (Letter Q) := fun i => ⟨_,gen.cond _ (q i)⟩
  obtain ⟨r,hr,k⟩ := common_prefix m b b cl gen F hf (by
    intro i
    exact mem_sep.mpr ⟨(F i).property,_,q i,fun _ _ l => l⟩)
  exact ⟨_,hr,fun i => (end_step.mp (k _ _ (F i).property (b.reflexive (F i).property))).2.2⟩

theorem trace_union (m : ModelsZFC M) (b : Base M Q (endSteps K Q))
    (cl : LiteralClosed M Q (endSteps K Q)) (gen : Generic M Q (endSteps K Q) H)
    (hp : P ∈ M) (hu : U ∈ M) (f : ℕ → Z) (hf : seqZ f ∈ M)
    (p : ∀ i, f i ∈ preimage P U H) (q : (⋃₀ ZFSet.range f) ∩ U ∈ Q) :
    (⋃₀ ZFSet.range f) ∩ U ∈ H := by
  have a i := preimage_iff.mp (p i)
  have l := trace_sequence m.1 hp b.order.conditions hu f hf
    (fun i => (a i).1) (fun i => gen.cond _ (a i).2)
  obtain ⟨r,hr,t⟩ := joint_member m b cl gen _ l (fun i => (a i).2)
  apply gen.upward _ hr _ q
  refine end_step.mpr ⟨gen.cond _ hr,q,?_,?_⟩
  · intro x hx
    obtain ⟨i,k⟩ := chain_iff.mp (mem_inter.mp hx).1
    exact (t i).1 _ (mem_inter.mpr ⟨k,(mem_inter.mp hx).2⟩)
  intro X hx a x h k
  obtain ⟨i,e⟩ := chain_iff.mp (mem_inter.mp hx).1
  obtain ⟨s,u⟩ := mem_inter.mp ((t i).2 _ (mem_inter.mpr ⟨e,(mem_inter.mp hx).2⟩) a _ h k)
  exact mem_inter.mpr ⟨chain_iff.mpr ⟨_,s⟩,u⟩

end
end UniversalDet.Foundations.Poveda
