module
public import AbcConjecture.Foundations.JetTheory.LiftLabels
public import AbcConjecture.Foundations.HarderNarasimhan.StrongCurve
public import AbcConjecture.Foundations.Preliminaries.HadamardSpaces.CentralLevels
import AbcConjecture.Foundations.JetTheory.FrameCones.Domination
import all AbcConjecture.Foundations.JetTheory.Cones

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.Tile
open HCone Hadamard JetTheory FrameCones
variable {p : ℕ} [Fact p.Prime]

section Curves
variable {M : FiniteLengthSystem.{0} (Kb p)} {N : Finset (OnePoint (Kb p))} {z z' : OnePoint (Kb p) → M.F}

theorem hInf_par {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ N, HCone.Par n n' (z v)) (s) :
    HCone.Par n n' (hInf p N z s) :=
  (Fil.Opp.keeps_iff hn _).1 (hInf_keeps p N z s hn fun v hv => (Fil.Opp.keeps_iff hn _).2 (hk v hv))

theorem hInf_level {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ N, HCone.Par n n' (z v))
    (a : OnePoint (Kb p) → ℝ≥0) (s) :
    hInf p N (fun v => z v ⊞₂ a v • n) s = hInf p N z s ⊞₂ (∑ v ∈ N, a v) • n :=
  hInf_keep p N z s hn (fun v hv => (Fil.Opp.keeps_iff hn _).2 (hk v hv)) a

theorem hInf_box_level {P : Set M.F} (hP : IsCone P) {x : OnePoint (Kb p) → M.F}
    {φ : OnePoint (Kb p) → M.F → ℝ} (hz : ∀ v ∈ N, z v ∈ P) (hx : ∀ v, IsLevel P (x v) (φ v)) {y : M.F}
    (hy : IsLevel P y fun u => ∑ v ∈ N, φ v u) (s) : hInf p N (fun v => z v ⊞₂ x v) s = hInf p N z s ⊞₂ y := by
  classical
  have part : ∀ D ⊆ N, ∃ y, IsLevel P y (fun u => ∑ v ∈ D, φ v u) ∧
      hInf p N (fun v => if v ∈ D then z v ⊞₂ x v else z v) s = hInf p N z s ⊞₂ y := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact fun _ => ⟨0, IsLevel.zero hP, by simp⟩
    | insert a D ha ih =>
      intro hD
      obtain ⟨y, hy, e⟩ := ih ((Finset.subset_insert a D).trans hD)
      obtain ⟨n', opp, par⟩ := (hx a).exists_opp
      have mem : ∀ v ∈ N, (if v ∈ D then z v ⊞₂ x v else z v) ∈ P := fun v hv => by
        split_ifs
        exacts [hP.box _ (hz v hv) _ (hx v).mem, hz v hv]
      have one := hInf_level opp (fun v hv => par _ (mem v hv)) (fun v => if v = a then 1 else 0) s
      rw [Finset.sum_ite_eq', ite_eq_left (hD (Finset.mem_insert_self a D)), one_smul] at one
      refine ⟨y ⊞₂ x a, (hy.box hP (hx a)).congr fun u _ => by rw [Finset.sum_insert ha, add_comm], ?_⟩
      rw [← HCone.Par.assoc opp (hInf_par opp (fun v hv => par _ (hz v hv)) s) (par y hy.mem), ← e, ← one]
      refine hInf_congr p _ _ _ _ fun v _ => ?_
      by_cases hv : v = a
      · simp [hv, ha]
      · simp [hv]
  obtain ⟨y', hy', e⟩ := part N subset_rfl
  rw [hy.unique hy' fun _ _ => rfl, ← e]
  exact hInf_congr p _ _ _ _ fun v hv => (ite_eq_left hv).symm

theorem hC_eq_of_off (h : ∀ s ∉ N, hInf p N z s = hInf p N z' s) : hC p N z = hC p N z' := by
  have off : ∀ᶠ s in cofinite, s ∉ N := N.eventually_cofinite_notMem
  have prod : ∀ r, (∀ s ∉ N, nrm (hInf p N z s) = r) → ip (hC p N z) (hC p N z') = r ^ 2 := fun r hr =>
    tendsto_nhds_unique ((hC p N z).tendsto_inner_fiber_cofinite (hC p N z')) (tendsto_const_nhds.congr' (off.mono fun s hs => by
      simp only [hC_fib, ← h s hs, coneInner_self, hr s hs]))
  have left := prod _ fun s _ => (nrm_hC p N z s).symm
  have right := prod _ fun s hs => (congrArg nrm (h s hs)).trans (nrm_hC p N z' s).symm
  refine dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ?_)
  rw [dist_sq_eq]
  linarith

theorem hInf_rat (C : Finset (OnePoint (ZMod p))) (z : OnePoint (Kb p) → M.F) (s) :
    hInf p (C.map (rat p)) z (rat p s) = hR p C (fun v => z (rat p v)) s :=
  hInf_congr p _ _ _ _ fun v hv => by
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hv
    rw [Function.leftInverse_invFun (rat p).injective]
end Curves

variable {W : ResData p} {j : ℕ}

theorem g_hInf (σ : Ren) (N) (z : OnePoint (Kb p) → W.M.F) (s) :
    σ • hInf p N z s = hInf p N (fun v => σ • z v) s :=
  (hInf_hom p _ _ _ (W.act.hom σ) (W.act_length σ Unit)).symm

variable [W.IsDense] {g : FinitaryGLZModPow p j} {β : OnePoint (Kb p) → ℕ →₀ ℝ} {z : OnePoint (Kb p) → W.M.F}

theorem prec_hInf {d : ℕ} {N : Finset (OnePoint (Kb p))} (hz : ∀ v ∈ N, Prec d g (β v) (z v)) (s) :
    Prec d g (∑ v ∈ N, β v) (hInf p N z s) := by
  obtain ⟨I, on, hI⟩ := exists_livesOn_finset_off_oddNames fun v hv => (hz v hv).1
  refine prec_iff.2 ⟨⟨I, fun a I' ha hd => ?_, hI⟩,
    hInf_par (opp_negCoordinateFiltration _) (fun v hv => (prec_iff.1 (hz v hv)).2.1) s, fun σ hσ => ?_⟩
  · rw [g_hInf]
    exact hInf_congr p _ _ _ _ fun v hv => on v hv a I' ha hd
  · rw [← hInf_box_level cone_kept (fun v hv => kept_of_off (on v hv) hI g) (fun v => level_theta ιO g (β v))
      (level_theta_sum ιO g N β), g_hInf]
    exact hInf_congr p _ _ _ _ fun v hv => (prec_iff.1 (hz v hv)).2.2 σ hσ

variable {D : Digits W} {η l : ℝ} (h : JetTheory.Par p η l) {G : UniformVariablePoint W j} (hG : Good D η l j G)
include h hG

theorem fiber_mem_fiberCone_sum {N : Finset (OnePoint (Kb p))} (hz : ∀ v ∈ N, InFrameCone G g (β v) (z v)) (s) :
    InFrameCone G g (∑ v ∈ N, β v) (hInf p N z s) := by
  filter_upwards [(eventually_all_finset N).2 hz, eventually_supp g (∑ v ∈ N, β v)] with d a b
  have prec := prec_hInf (fun v hv => (a v hv).1) s
  refine ⟨prec, le_antisymm (inner_Vd_le_inner_Theta_of_prec h hG b.1 b.2 prec) ?_⟩
  rw [inner_Vd_Theta_sum h hG b.1, ← Finset.sum_congr rfl fun v hv => (a v hv).2, coneInner_comm]
  simpa only [coneInner_comm (StandardFrameSum G d)] using hInf_pos p N z s (StandardFrameSum G d)

theorem gr_hInf_rat (O : InvMember D η l G) {C : Finset (OnePoint (ZMod p))}
    (hz : ∀ v ∈ C.map (rat p), InFrameCone G g (β v) (z v)) (s : OnePoint (ZMod p)) :
    O.gr (hInf p (C.map (rat p)) z (rat p s)) = hInf p (C.map (rat p)) (fun v => O.gr (z v)) (rat p s) := by
  rw [hInf_rat, hInf_rat]
  exact gr_curveFiber h hG O.T C (fun v hv => hz _ (Finset.mem_map_of_mem _ hv)) s

theorem gr_hInf_off (O : InvMember D η l G) {C : Finset (OnePoint (ZMod p))} (h3 : 3 ≤ C.card)
    (hz : ∀ v ∈ C.map (rat p), InFrameCone G g (β v) (z v)) {s} (hs : s ∉ C.map (rat p)) :
    O.gr (hInf p (C.map (rat p)) z s) = hInf p (C.map (rat p)) (fun v => O.gr (z v)) s := by
  refine degen_hInf p _ z O.T.gr (by rwa [Finset.card_map]) hs (le_of_eq ?_)
  rw [hInf_nrm p _ _ s (rat p OnePoint.infty), hInf_nrm p _ z s (rat p OnePoint.infty),
    ← gr_hInf_rat h hG O hz, O.nrm_gr]

end AbcFoundations.WittJets.Tile
