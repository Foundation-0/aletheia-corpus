module

public import AbcConjecture.Foundations.JetTheory.BandUniqueness
public import AbcConjecture.Foundations.Preliminaries.HadamardSpaces.CentralLevels

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.FrameCones
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} (Kb p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F} {s : OnePoint (ZMod p)}

private theorem invFun_rat (v : OnePoint (ZMod p)) : Function.invFun (rat (K := Kb p) p) (rat p v) = v :=
  Function.leftInverse_invFun (rat p).injective v

private theorem forall_nodes {P : OnePoint (ZMod p) → Prop} (h : ∀ v ∈ C, P v) :
    ∀ v ∈ C.map (rat (K := Kb p) p), P (Function.invFun (rat p) v) := fun v hv => by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
  rw [invFun_rat]
  exact h w hw

theorem rationalNodeFiber_congr_labels (h : ∀ v ∈ C, z v = z' v) : hR p C z s = hR p C z' s :=
  hInf_congr p _ _ _ _ (forall_nodes h)

theorem hR_pos (u : M.F) : ∑ v ∈ C, ip u (z v) ≤ ip u (hR p C z s) := by
  have := hInf_pos p (C.map (rat p)) (fun v => z (Function.invFun (rat p) v)) (rat p s) u
  simp only [Finset.sum_map, invFun_rat, coneInner_comm _ u] at this
  exact this

open Classical in
theorem rationalNodeFiber_ite_box_level {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, HCone.Par n n' (z v)) :
    HCone.Par n n' (hR p C z s) ∧
      ∀ a ∈ C, hR p C (fun v => if v = a then z v ⊞₂ n else z v) s = hR p C z s ⊞₂ n := by
  have keeps := forall_nodes fun v hv => (Fil.Opp.keeps_iff hn _).2 (hk v hv)
  refine ⟨(Fil.Opp.keeps_iff hn _).1 (hInf_keeps p _ _ _ hn keeps), fun a ha => ?_⟩
  have := hInf_keep p _ _ (rat p s) hn keeps fun v => if Function.invFun (rat p) v = a then 1 else 0
  simp only [Finset.sum_map, invFun_rat, Finset.sum_ite_eq', ha, ite_true, one_smul] at this
  refine Eq.trans (hInf_congr p _ _ _ _ fun v _ => ?_) this
  split_ifs <;> simp [*]

theorem rationalNodeFiber_box_sum_levels {P : Set M.F} (hP : IsCone P) {x : OnePoint (ZMod p) → M.F}
    {φ : OnePoint (ZMod p) → M.F → ℝ} (hz : ∀ v ∈ C, z v ∈ P) (hx : ∀ v, IsLevel P (x v) (φ v)) {y : M.F}
    (hy : IsLevel P y fun u => ∑ v ∈ C, φ v u) : hR p C (fun v => z v ⊞₂ x v) s = hR p C z s ⊞₂ y := by
  classical
  have part : ∀ D ⊆ C, ∃ y, IsLevel P y (fun u => ∑ v ∈ D, φ v u) ∧
      hR p C (fun v => if v ∈ D then z v ⊞₂ x v else z v) s = hR p C z s ⊞₂ y := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact fun _ => ⟨0, IsLevel.zero hP, by simp⟩
    | insert a D ha ih =>
      intro hD
      obtain ⟨y, hy, e⟩ := ih ((Finset.subset_insert a D).trans hD)
      obtain ⟨n', opp, par⟩ := (hx a).exists_opp
      have mem : ∀ v ∈ C, (if v ∈ D then z v ⊞₂ x v else z v) ∈ P := fun v hv => by
        split_ifs
        exacts [hP.box _ (hz v hv) _ (hx v).mem, hz v hv]
      refine ⟨y ⊞₂ x a, (hy.box hP (hx a)).congr fun u _ => by rw [Finset.sum_insert ha, add_comm], ?_⟩
      rw [← HCone.Par.assoc opp (rationalNodeFiber_ite_box_level opp fun v hv => par _ (hz v hv)).1 (par y hy.mem), ← e,
        ← (rationalNodeFiber_ite_box_level opp fun v hv => par _ (mem v hv)).2 a (hD (Finset.mem_insert_self a D))]
      refine rationalNodeFiber_congr_labels fun v _ => ?_
      by_cases hv : v = a
      · simp [hv, ha]
      · simp [hv]
  obtain ⟨y', hy', e⟩ := part C subset_rfl
  rw [hy.unique hy' fun _ _ => rfl, ← e]
  exact rationalNodeFiber_congr_labels fun v hv => (ite_eq_left hv).symm

end AbcFoundations.JetTheory.FrameCones
