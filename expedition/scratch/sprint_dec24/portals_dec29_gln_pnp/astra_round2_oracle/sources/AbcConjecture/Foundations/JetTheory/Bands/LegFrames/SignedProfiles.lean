module

public import AbcConjecture.Foundations.JetTheory.Bands.BandSystem
public import AbcConjecture.Foundations.JetTheory.Bands.MemberOrder.Legs

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard Member MemberOrder
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem BoundedBorelProfile.memLp (γ : BoundedBorelProfile (p := p)) {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    MemLp (fun μ => (γ.1 μ : ℝ)) 2 m := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine MemLp.of_bound γ.2.1.coe_nnreal_real.aestronglyMeasurable C (mem_of_superset h fun μ hμ => ?_)
  simpa using hC ⟨μ, hμ, rfl⟩

variable {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M}
theorem Member.Compat.dist_leg_sq {X Y : Member a} (h : Compat X Y) (s) :
    dist (X.leg s) (Y.leg s) ^ 2 = dist (X.f 0) (Y.f 0) ^ 2 / 2 := by
  rw [dist_sq_eq, dist_sq_eq, nrm_leg_sq, nrm_leg_sq, h.inner_leg_leg_eq_half]
  ring

namespace BandSystem
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : Member a} (B : BandSystem X)
def signedLeg (γ γ' : BoundedBorelProfile (p := p)) (s t : OnePoint (ZMod p)) : M.F := (B.prof γ).leg s ⊞₂ (B.prof γ').leg t
variable {s t u : OnePoint (ZMod p)}
theorem leg_add (γ δ : BoundedBorelProfile) (s) : (B.prof (γ.add δ)).leg s = (B.prof γ).leg s ⊞₂ (B.prof δ).leg s :=
  (B.add γ δ _ fun _ => rfl).leg s
theorem leg_smul (c : ℝ≥0) (γ : BoundedBorelProfile) (s) : (B.prof (γ.smul c)).leg s = c • (B.prof γ).leg s := by
  rw [(B.smul c γ _ fun _ => rfl).leg, Member.leg_smul]
theorem signedLeg_zero (γ : BoundedBorelProfile) (s t) : B.signedLeg γ (.const 0) s t = (B.prof γ).leg s := by
  rw [signedLeg, (B.profile_const_eqv_smul 0).leg, Member.leg_smul, HCone.zero_smul, box_zero]
theorem signedLeg_comm (γ γ' : BoundedBorelProfile) (s t) : B.signedLeg γ' γ s t = B.signedLeg γ γ' t s := box_comm _ _
theorem signedLeg_smul (c : ℝ≥0) (γ γ' : BoundedBorelProfile) (s t) : B.signedLeg (γ.smul c) (γ'.smul c) s t = c • B.signedLeg γ γ' s t := by
  rw [signedLeg, leg_smul, leg_smul, ← smul_box, signedLeg]
theorem signedLeg_add (h : s ≠ t) (γ γ' δ δ' : BoundedBorelProfile) :
    B.signedLeg (γ.add δ) (γ'.add δ') s t = B.signedLeg γ γ' s t ⊞₂ B.signedLeg δ δ' s t := by
  rw [signedLeg, leg_add, leg_add, Par.box_box_comm ((B.prof δ).leg_opp h) ((B.prof δ').leg_opp h.symm)
    (par_leg (B.compat _ _) h) (par_leg' (B.compat _ _) h) (par_leg' (B.compat _ _) h.symm)
    (par_leg (B.compat _ _) h.symm) (par_leg' (B.compat _ _) h.symm), signedLeg, signedLeg]
private theorem signedLeg_box_leg (h : s ≠ t) (γ γ' δ' : BoundedBorelProfile) :
    B.signedLeg γ γ' s t ⊞₂ ((B.prof δ').leg s ⊞₂ (B.prof γ').leg s) = (B.prof (γ.add δ')).leg s := by
  rw [signedLeg, leg_add, Par.box_box_cancel ((B.prof γ').leg_opp h.symm) (par_leg' (B.compat _ _) h.symm)
    (par_leg' (B.compat _ _) h.symm)]
theorem dist_signedLeg_sq (h : s ≠ t) (γ γ' δ δ' : BoundedBorelProfile) : dist (B.signedLeg γ γ' s t) (B.signedLeg δ δ' s t) ^ 2 =
    (∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂B.m) / 2 := by
  have opp := (B.prof (δ'.add γ')).leg_opp h
  have par : ∀ η η', Par ((B.prof (δ'.add γ')).leg s) ((B.prof (δ'.add γ')).leg t) (B.signedLeg η η' s t) :=
    fun η η' => Par.box opp (par_leg (B.compat _ _) h) (par_leg' (B.compat _ _) h)
  rw [← Par.dist_box opp (par γ γ') (par δ δ'), leg_add, B.signedLeg_box_leg h, box_comm ((B.prof δ').leg s),
    B.signedLeg_box_leg h, (B.compat _ _).dist_leg_sq, (B.dist_sq _ _).1]
  congr 2 with μ
  simp only [BoundedBorelProfile.add, NNReal.coe_add]
  ring
theorem dist_signedLeg_lt (h : s ≠ t) {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (le : B.m ≤ m)
    {γ γ' δ δ' : BoundedBorelProfile} {ε : ℝ} (hε : 0 < ε)
    (near : ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε ^ 2) :
    dist (B.signedLeg γ γ' s t) (B.signedLeg δ δ' s t) < ε := by
  have mono := integral_mono_measure le (.of_forall fun _ => sq_nonneg _)
    (((γ.memLp hm).sub (γ'.memLp hm)).sub ((δ.memLp hm).sub (δ'.memLp hm))).integrable_sq
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  rw [B.dist_signedLeg_sq h]
  exact (div_lt_iff₀ two_pos).2 ((mono.trans_lt near).trans (by nlinarith [sq_pos_of_pos hε]))
theorem signedLeg_congr (h : s ≠ t) {γ γ' δ δ' : BoundedBorelProfile} (e : ∀ μ, γ.1 μ + δ'.1 μ = δ.1 μ + γ'.1 μ) :
    B.signedLeg γ γ' s t = B.signedLeg δ δ' s t := by
  have zero : ∀ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 = 0 := fun μ => by
    have : (γ.1 μ + δ'.1 μ : ℝ) = δ.1 μ + γ'.1 μ := by exact_mod_cast e μ
    exact pow_eq_zero_iff two_ne_zero |>.2 (by linarith)
  have := B.dist_signedLeg_sq h γ γ' δ δ'
  simp only [zero, integral_zero, zero_div] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
theorem signedLeg_box_signedLeg (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) (γ γ' : BoundedBorelProfile) :
    B.signedLeg γ γ' s t ⊞₂ B.signedLeg γ γ' s u = (2 : ℝ≥0) • (B.prof (γ.tsub γ')).leg s := by
  have diff : ∀ μ, γ.1 μ + (γ'.tsub γ).1 μ = (γ.tsub γ').1 μ + γ'.1 μ := fun μ => by
    change γ.1 μ + (γ'.1 μ - γ.1 μ) = γ.1 μ - γ'.1 μ + γ'.1 μ
    rw [add_tsub_eq_max, tsub_add_eq_max]
  have orth : ipL (B.prof (γ.tsub γ')) (B.prof (γ'.tsub γ)) = 0 := by
    rw [B.ip_eq]
    refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    change ((γ.1 μ - γ'.1 μ : ℝ≥0) : ℝ) * (γ'.1 μ - γ.1 μ : ℝ≥0) = 0
    rcases le_total (γ.1 μ) (γ'.1 μ) with le | le <;> simp [tsub_eq_zero_of_le le]
  have par : Par ((B.prof (γ'.tsub γ)).leg t) ((B.prof (γ'.tsub γ)).leg u) ((B.prof (γ.tsub γ')).leg s) := by
    rw [Par, (B.compat _ _).inner_leg_leg_eq_zero orth, (B.compat _ _).inner_leg_leg_eq_zero orth, add_zero]
  rw [B.signedLeg_congr hst diff, B.signedLeg_congr hsu diff, signedLeg, signedLeg,
    Par.box_box_cancel ((B.prof _).leg_opp htu) par par, ← one_add_one_eq_two, ← smul_box_smul, _root_.one_smul]
end BandSystem

end AbcFoundations.JetTheory
