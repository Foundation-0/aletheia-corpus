/- Reading edition
Uses stability under modular compatibility to construct nearby fixed points for pairwise
coprime squarefree blocks of prescribed depth with disjoint coordinate stabilizers.
-/

module

public import P.Auxiliary.C.CompatibleFamilyAsymptoticStability
public import P.Auxiliary.L.LocalPointApproximationByBlocks
import P.Auxiliary.U.UniformResidueCoordinateStabilizers

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.GrowthScaleModels.CoprimeBlockApproximation
open BlockLocalApproximation
variable {R : GrowthScale} {σ : Type} [Fintype σ]

def logShiftRange (R : GrowthScale) (z : σ → ℕ → ℝ) : Set (ℕ → ℝ) :=
  Set.range fun p : σ × ℕ => fun i => z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)

omit [Fintype σ] in
theorem tower_constants_of_shift_range (z : σ → ℕ → ℝ) (α : σ) : HeightModel.LogShiftClosed R (logShiftRange R z) (z α) := fun k => ⟨(α, k), rfl⟩

def BoundedTensorSublattice (W : HeightModel R) (Z : σ → IntegerProcess) (z : σ → ℕ → ℝ) (k : σ → ℕ) (a : σ × Fin R.n → ℝ≥0) (e : ℝ) : Prop :=
  ∀ (P : ℕ → ℕ) (Z₂ : σ → IntegerProcess), (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.primeWindow i) → W.Good (logShiftRange R z) P →
    R.JointBoxLaw Z₂ z → (∀ α, R.CongruentWithInverseScaleError (fun i => P i ^ k α) (Z α) (Z₂ α)) →
    dist (W.ν (.fin P) (W.K Z a)) (W.ν (.fin P) (W.K Z₂ a)) ≤ e

theorem exists_congruence_stabilizers {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) {m : ℕ} {u : Fin m → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i)
    {w : ℝ} (hw : 0 < w) (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {k : σ → ℕ} (hk : ∀ α, 0 < k α)
    (ht : ∀ α, m * (k α * w) < R.budget (z α)) :
    ∃ H : Fin m → Set FiniteRenamingSequence, GrowthScale.DisjointCoordinateStabilizers H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, R.CongruentWithInverseScaleError (fun i => u b i ^ k α) (Z α) (g • Z α) := by
  have hSumConst := fun α => tendsto_log_prod_pow_div_J Finset.univ h0 hu (k α)
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hSumConst
  refine exists_stabilizers_of_uniform_residues h.1 (fun b α i => u b i ^ k α) ?_
    (h.modular_uniform_below_budget (fun α i => ∏ b, u b i ^ k α) (fun α i => ?_) (fun α => expBounded_of_log_div_J_tendsto (hSumConst α)) fun α => ?_)
  · filter_upwards [eventually_all.2 fun b => eventually_two_le_of_pos_log_limit hw (hu b)] with i hi
    exact ⟨fun b α => (hi b).trans (Nat.le_self_pow (hk α).ne' _),
      fun α b b' h => Nat.Coprime.pow _ _ (hcop i h)⟩
  · exact Finset.prod_pos fun b _ => pow_pos (h0 b i) _
  · exact Or.inr ((GrowthScale.ultralimit_eq_of_tendsto (hSumConst α)).trans_lt (ht α))

theorem exists_fixed_point_approx (W : HeightModel R) {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) {k : σ → ℕ} {a : σ × Fin R.n → ℝ≥0}
    {e : ℝ} (st : BoundedTensorSublattice W Z z k a e) {Ps : ℕ → Finset ℕ} (hJoinShiftedUnit : ∀ i, Ps i ⊆ R.primeWindow i)
    (hGrowth18 : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.Good (logShiftRange R z) P)
    (ok : (Place2.fin fun i => ∏ P ∈ Ps i, P).IsAdmissiblePlace R) (G : Subgroup FiniteRenamingSequence)
    (hG : ∀ g ∈ G, ∀ α, R.CongruentWithInverseScaleError (fun i => (∏ P ∈ Ps i, P) ^ k α) (Z α) (g • Z α)) :
    ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧ dist p (W.ν _ (W.K Z a)) ≤ e := by
  have : IsIsometricSMul G (W.B (.fin fun i => ∏ P ∈ Ps i, P)) := ⟨fun g => isometry_smul _ (g : FiniteRenamingSequence)⟩
  obtain ⟨p, fix, controlled_approx_of_same_point⟩ := CompleteCATZeroSpace.exists_fixedPoint_of_bounded_orbit (G := G) (W.ν (.fin fun i => ∏ P ∈ Ps i, P) (W.K Z a)) e
    fun g => by
      rw [Subgroup.smul_def, ← W.lift_equivariant _ _ _ ok, W.smul_combination _ _ _ fun α => ⟨_, h.coordinate2 α⟩, dist_comm]
      refine W.dist_prod_place_map_le Ps _ _ _ (fun i P hP => (Finset.mem_filter.1 (hJoinShiftedUnit i hP)).2) ok fun P hP => ?_
      refine st P _ (hP.mono fun i hi => hJoinShiftedUnit i hi) (hGrowth18 P hP) (h.smul g) fun α => ?_
      exact congruentMod_of_eventually_dvd (hG g g.2 α) (hP.mono fun i hi => pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hi) _)
  exact ⟨p, fun g hg => fix ⟨g, hg⟩, controlled_approx_of_same_point⟩

theorem exists_coprime_block_fixed_points {a' b c : ℕ → ℕ} (W : HeightEstimateModel R a' b c) {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) {k : σ → ℕ}
    {a : σ × Fin R.n → ℝ≥0} {e : ℝ} (st : BoundedTensorSublattice W.toHeightModel Z z k a e) (hk : ∀ α, 0 < k α) (m : ℕ) {w : ℝ}
    (hw : 0 < w) (ht : ∀ α, m * (k α * w) < R.budget (z α)) :
    ∃ (u : Fin m → ℕ → ℕ) (pt : ∀ β, W.B (.fin (u β))), (∀ β, (Place2.fin (u β)).IsAdmissiblePlace R ∧ (Place2.fin (u β)).depth R = w) ∧
      (∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i)) ∧ (∀ β i, Squarefree (u β i)) ∧
      (∃ H : Fin m → Set FiniteRenamingSequence, GrowthScale.DisjointCoordinateStabilizers H ∧ ∀ β, ∀ g ∈ H β, g • pt β = pt β) ∧
      ∀ β, dist (pt β) (W.ν _ (W.K Z a)) ≤ e := by
  obtain ⟨𝒢, hJoinShiftedUnit, hCountable, hGrowth18⟩ := W.good (logShiftRange R z) (Set.countable_range _)
  obtain ⟨Ps, hPs, hdisj, -, hProdBound⟩ :=
    R.exists_disjoint_prime_products 𝒢 hJoinShiftedUnit hCountable 1 (GrowthScale.exponential_bound_const 1) (fun _ => one_pos) m hw
  have prime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (hJoinShiftedUnit i (hPs β i hP))).2
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (∏ P ∈ Ps β i, P) (∏ P ∈ Ps β' i, P) := fun i β β' h =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun P' hP' =>
      (Nat.coprime_primes (prime β i P hP) (prime β' i P' hP')).2 ((hdisj i h).forall_ne_finset hP hP')
  obtain ⟨H, hH, hHBound⟩ := exists_congruence_stabilizers h (u := fun β i => ∏ P ∈ Ps β i, P)
    (fun β i => Finset.prod_pos fun P hP => (prime β i P hP).pos) hw hProdBound hcop hk ht
  have point := fun β => (hH.exists_subgroup β).elim fun G hG => (exists_fixed_point_approx W.toHeightModel h st
    (fun i => (hPs β i).trans (hJoinShiftedUnit i)) (fun P hP => hGrowth18 P (hP.mono fun i hi => hPs β i hi))
    (fin_within_bounds_of_pos_log_limit hw (hProdBound β)) G fun g hg α => hHBound β g (hG ▸ hg) α).imp fun p hp =>
      And.intro (fun g (hg : g ∈ H β) => hp.1 g (by rwa [← hG] at hg)) hp.2
  choose pt fix controlled_approx_of_same_point using point
  refine ⟨fun β i => ∏ P ∈ Ps β i, P, pt, fun β => ⟨fin_within_bounds_of_pos_log_limit hw (hProdBound β), GrowthScale.ultralimit_eq_of_tendsto (hProdBound β)⟩, hcop,
    fun β i => ?_, ⟨H, hH, fix⟩, controlled_approx_of_same_point⟩
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP P' hP' h => ?_)
    fun P hP => (prime β i P hP).squarefree
  exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (prime β i P hP) (prime β i P' hP')).2 h)

end AuxiliaryTheory.GrowthScaleModels.CoprimeBlockApproximation
