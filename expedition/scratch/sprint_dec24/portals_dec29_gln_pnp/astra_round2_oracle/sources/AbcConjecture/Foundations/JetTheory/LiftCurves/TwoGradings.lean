module

public import AbcConjecture.Foundations.JetTheory.BandCurves

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.LiftCurves
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} (Kb p)}

section Fibres
variable (C : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))
private theorem inv_rat (v : OnePoint (ZMod p)) : Function.invFun (rat (K := Kb p) p) (rat p v) = v :=
  Function.leftInverse_invFun (rat p).injective v
theorem rationalNodeFiber_congr_on_nodes (h : ∀ v ∈ C, z v = z' v) : hR p C z s = hR p C z' s :=
  hInf_congr p _ _ _ _ fun v hv => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
    rw [inv_rat, h w hw]
theorem rationalNodeFiber_lipschitz : dist (hR p C z s) (hR p C z' s) ≤ ∑ v ∈ C, dist (z v) (z' v) := by
  refine (hInf_lip p _ _ _ _).trans_eq ?_
  simp only [Finset.sum_map, inv_rat]
theorem hR_pos (u : M.F) : ∑ v ∈ C, ip (z v) u ≤ ip (hR p C z s) u := by
  refine (hInf_pos p _ _ _ u).trans_eq' ?_
  simp only [Finset.sum_map, inv_rat]
private theorem keeps_inv {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, HCone.Par n n' (z v)) :
    ∀ v ∈ C.map (rat p), Fil.Keeps n n' (z (Function.invFun (rat (K := Kb p) p) v)) := fun v hv => by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
  rw [inv_rat]
  exact (Fil.Opp.keeps_iff hn _).2 (hk w hw)
theorem par_rationalNodeFiber {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, HCone.Par n n' (z v)) :
    HCone.Par n n' (hR p C z s) :=
  (Fil.Opp.keeps_iff hn _).1 (hInf_keeps p _ _ _ hn (keeps_inv C hn hk))
theorem rationalNodeFiber_box_card_mul_smul {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, HCone.Par n n' (z v)) (c : ℝ≥0) :
    hR p C (fun v => z v ⊞₂ c • n) s = hR p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  refine (hInf_keep p _ _ _ hn (keeps_inv C hn hk) fun _ => c).trans ?_
  rw [Finset.sum_const, Finset.card_map, nsmul_eq_mul]
  rfl
end Fibres

structure Two (n₀ n₀' n₁ n₁' : M.F) : Prop where
  opp₀ : n₀ ⊞₂ n₀' = 0
  opp₁ : n₁ ⊞₂ n₁' = 0
  keep : HCone.Par n₀ n₀' n₁
def Both (n₀ n₀' n₁ n₁' x : M.F) : Prop := HCone.Par n₀ n₀' x ∧ HCone.Par n₁ n₁' x

namespace Two
variable {n₀ n₀' n₁ n₁' x y : M.F} (T : Two n₀ n₀' n₁ n₁')
include T
theorem both_box (hx : Both n₀ n₀' n₁ n₁' x) (hy : Both n₀ n₀' n₁ n₁' y) : Both n₀ n₀' n₁ n₁' (x ⊞₂ y) :=
  ⟨.box T.opp₀ hx.1 hy.1, .box T.opp₁ hx.2 hy.2⟩
theorem both_rationalNodeFiber {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, Both n₀ n₀' n₁ n₁' (z v)) (s) : Both n₀ n₀' n₁ n₁' (hR p C z s) :=
  ⟨par_rationalNodeFiber C s T.opp₀ fun v hv => (hz v hv).1, par_rationalNodeFiber C s T.opp₁ fun v hv => (hz v hv).2⟩
private theorem par_mid (hx : HCone.Par n₀ n₀' x) (c : ℝ≥0) : HCone.Par n₀ n₀' (x ⊞₂ c • n₁) :=
  .box T.opp₀ hx (T.keep.smul c)
theorem shift (hx : HCone.Par n₀ n₀' x) (c : ℝ≥0) : x ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ c • n₁ ⊞₂ c • n₀ := by
  rw [smul_box, box_comm (c • n₀), Par.assoc (opp_smul T.opp₀ c) (hx.smul_left c) ((T.keep.smul c).smul_left c)]
theorem assoc (hx : Both n₀ n₀' n₁ n₁' x) (hy : Both n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ (y ⊞₂ c • (n₀ ⊞₂ n₁)) := by
  rw [T.shift (T.both_box hx hy).1, T.shift hy.1, Par.assoc (opp_smul T.opp₁ c) (hx.2.smul_left c) (hy.2.smul_left c),
    Par.assoc (opp_smul T.opp₀ c) (hx.1.smul_left c) ((T.par_mid hy.1 c).smul_left c)]
theorem dist_box (hx : Both n₀ n₀' n₁ n₁' x) (hy : Both n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    dist (x ⊞₂ c • (n₀ ⊞₂ n₁)) (y ⊞₂ c • (n₀ ⊞₂ n₁)) = dist x y := by
  rw [T.shift hx.1, T.shift hy.1,
    Par.dist_box (opp_smul T.opp₀ c) ((T.par_mid hx.1 c).smul_left c) ((T.par_mid hy.1 c).smul_left c),
    Par.dist_box (opp_smul T.opp₁ c) (hx.2.smul_left c) (hy.2.smul_left c)]
theorem box_box (hx : Both n₀ n₀' n₁ n₁' x) (hy : Both n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    (c • n₀ ⊞₂ x) ⊞₂ (c • n₁ ⊞₂ y) = x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) := by
  rw [T.shift (T.both_box hx hy).1, Par.assoc (opp_smul T.opp₁ c) (hx.2.smul_left c) (hy.2.smul_left c),
    box_comm x (y ⊞₂ c • n₁),
    Par.assoc (opp_smul T.opp₀ c) ((T.par_mid hy.1 c).smul_left c) (hx.1.smul_left c), box_comm (c • n₀) x,
    box_comm (c • n₁) y, box_comm]
theorem inner_box_levels_eq_add (hx : HCone.Par n₀ n₀' x) : ip x (n₀ ⊞₂ n₁) = ip x n₀ + ip x n₁ := by
  rw [box_comm, Par.inner_box_of_parallel T.opp₀ T.keep hx, add_comm]
theorem rationalNodeFiber_box_smul_level {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, Both n₀ n₀' n₁ n₁' (z v)) (c : ℝ≥0) (s) :
    hR p C (fun v => z v ⊞₂ c • (n₀ ⊞₂ n₁)) s = hR p C z s ⊞₂ ((C.card : ℝ≥0) * c) • (n₀ ⊞₂ n₁) := by
  rw [rationalNodeFiber_congr_on_nodes C s fun v hv => T.shift (hz v hv).1 c, rationalNodeFiber_box_card_mul_smul C s T.opp₀ fun v hv => T.par_mid (hz v hv).1 c,
    rationalNodeFiber_box_card_mul_smul C s T.opp₁ fun v hv => (hz v hv).2, T.shift (T.both_rationalNodeFiber hz s).1]
end Two

theorem inner_rationalNodeFiber_eq_zero {n n' : M.F} (hn : n ⊞₂ n' = 0) {C : Finset (OnePoint (ZMod p))}
    {z : OnePoint (ZMod p) → M.F} (h : ∀ v ∈ C, ip (z v) n = 0 ∧ ip (z v) n' = 0) (s) : ip (hR p C z s) n = 0 := by
  have a := hR_pos (z := z) C s n
  have b := hR_pos (z := z) C s n'
  rw [Finset.sum_eq_zero fun v hv => (h v hv).1] at a
  rw [Finset.sum_eq_zero fun v hv => (h v hv).2] at b
  linarith [ip_add_ip_nonpos_of_box_eq_zero hn (hR p C z s)]

theorem isBoundedBorelProfile_zero : IsBoundedBorelProfile p 0 := IsBoundedBorelProfile.const 0
theorem integrable_mul {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ γ' : ℝ → ℝ≥0}
    (h : IsBoundedBorelProfile p γ) (h' : IsBoundedBorelProfile p γ') : Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨meas, c, hc⟩ := h.mul h'
  refine Integrable.of_bound (C := c) (measurable_coe_nnreal_real.comp meas).aestronglyMeasurable ?_
  filter_upwards [show Set.Ico 1 (p : ℝ) ∈ ae m from hm] with μ hμ
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hc ⟨μ, hμ, rfl⟩

section Bands
variable (B : Bands p M) {d d' : Vec p} {a b a' b' : ℝ → ℝ≥0}
theorem F_zero (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa using B.F_smul isBoundedBorelProfile_zero 0 hd
theorem dist_F (ha : IsBoundedBorelProfile p a) (ha' : IsBoundedBorelProfile p a') (hd : d ≠ 0) :
    dist (B.F a d) (B.F a' d) ^ 2 = ∫ μ, ((a μ : ℝ) - a' μ) ^ 2 ∂B.m := by
  have i := fun {a b} (ha : IsBoundedBorelProfile p a) (hb : IsBoundedBorelProfile p b) => integrable_mul B.m_supp ha hb
  rw [dist_sq_eq, ← coneInner_self, ← coneInner_self, B.inner_lineBand_lineBand ha ha hd, B.inner_lineBand_lineBand ha' ha' hd, B.inner_lineBand_lineBand ha ha' hd,
    ← integral_add (i ha ha) (i ha' ha'), ← integral_const_mul]
  exact (integral_sub ((i ha ha).add (i ha' ha')) ((i ha ha').const_mul 2)).symm.trans
    (integral_congr_ae (.of_forall fun μ => by simp only [Pi.add_apply]; ring))
private theorem isCone_line (hd : d ≠ 0) : IsCone {x | ∃ a, IsBoundedBorelProfile p a ∧ B.F a d = x} where
  zero := ⟨0, isBoundedBorelProfile_zero, F_zero B hd⟩
  smul := by rintro c _ ⟨a, ha, rfl⟩; exact ⟨_, ha.smul c, B.F_smul ha c hd⟩
  box := by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact ⟨_, ha.add hb, B.F_add ha hb hd⟩
theorem dist_plane (hd : LinearIndependent (ZMod p) ![d, d']) (ha : IsBoundedBorelProfile p a) (hb : IsBoundedBorelProfile p b)
    (ha' : IsBoundedBorelProfile p a') (hb' : IsBoundedBorelProfile p b') : dist (B.F a d ⊞₂ B.F b d') (B.F a' d ⊞₂ B.F b' d') ^ 2 =
      dist (B.F a d) (B.F a' d) ^ 2 + dist (B.F b d') (B.F b' d') ^ 2 :=
  (prod_cones (isCone_line B (hd.ne_zero 0)) (isCone_line B (hd.ne_zero 1))
    (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact B.inner_F_F_eq_zero_of_linearIndependent ha hb hd)
    ⟨a, ha, rfl⟩ ⟨a', ha', rfl⟩ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩).1
end Bands

end AbcFoundations.JetTheory.LiftCurves
