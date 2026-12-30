module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.CongruentConfigurations
public import AbcConjecture.Foundations.Heights.TwistBlocks.Twist
import AbcConjecture.Foundations.WittJets.LiouvillePoints.OrderTwist.ResidueIndexing

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights.OrderTwist
open TwistBlocks
variable {R : Regime} {σ : Type} [Fintype σ]

def sizes (R : Regime) (z : σ → ℕ → ℝ) : Set (ℕ → ℝ) :=
  Set.range fun p : σ × ℕ => fun i => z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)

omit [Fintype σ] in
theorem tower_sizes (z : σ → ℕ → ℝ) (α : σ) : LimData.Tower R (sizes R z) (z α) := fun k => ⟨(α, k), rfl⟩

def Stable (W : LimData R) (Z : σ → IntVariableSeq) (z : σ → ℕ → ℝ) (k : σ → ℕ) (a : σ × Fin R.n → ℝ≥0) (e : ℝ) : Prop :=
  ∀ (P : ℕ → ℕ) (Z₂ : σ → IntVariableSeq), (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.win i) → W.Good (sizes R z) P →
    R.Config Z₂ z → (∀ α, R.Congr (fun i => P i ^ k α) (Z α) (Z₂ α)) →
    dist (W.ν (.fin P) (W.K Z a)) (W.ν (.fin P) (W.K Z₂ a)) ≤ e

theorem exists_groups {Z : σ → IntVariableSeq} {z} (h : R.Config Z z) {m : ℕ} {u : Fin m → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i)
    {w : ℝ} (hw : 0 < w) (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {k : σ → ℕ} (hk : ∀ α, 0 < k α)
    (ht : ∀ α, m * (k α * w) < R.sz (z α)) :
    ∃ H : Fin m → Set GroupSeq, Regime.IndepGroups H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, R.Congr (fun i => u b i ^ k α) (Z α) (g • Z α) := by
  have rate := fun α => rate_prod_pow Finset.univ h0 hu (k α)
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at rate
  refine exists_indepGroups h.1 (fun b α i => u b i ^ k α) ?_
    (h.un (fun α i => ∏ b, u b i ^ k α) (fun α i => ?_) (fun α => exp_of_rate (rate α)) fun α => ?_)
  · filter_upwards [eventually_all.2 fun b => two_le_of_rate hw (hu b)] with i hi
    exact ⟨fun b α => (hi b).trans (Nat.le_self_pow (hk α).ne' _),
      fun α b b' h => Nat.Coprime.pow _ _ (hcop i h)⟩
  · exact Finset.prod_pos fun b _ => pow_pos (h0 b i) _
  · exact Or.inr ((Regime.lim_eq (rate α)).trans_lt (ht α))

theorem exists_point (W : LimData R) {Z : σ → IntVariableSeq} {z} (h : R.Config Z z) {k : σ → ℕ} {a : σ × Fin R.n → ℝ≥0}
    {e : ℝ} (st : Stable W Z z k a e) {Ps : ℕ → Finset ℕ} (hwin : ∀ i, Ps i ⊆ R.win i)
    (hgood : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.Good (sizes R z) P)
    (ok : (LimitPlaceIndex.fin fun i => ∏ P ∈ Ps i, P).IsAdmissiblePlace R) (G : Subgroup GroupSeq)
    (hG : ∀ g ∈ G, ∀ α, R.Congr (fun i => (∏ P ∈ Ps i, P) ^ k α) (Z α) (g • Z α)) :
    ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧ dist p (W.ν _ (W.K Z a)) ≤ e := by
  have : IsIsometricSMul G (W.B (.fin fun i => ∏ P ∈ Ps i, P)) := ⟨fun g => isometry_smul _ (g : GroupSeq)⟩
  obtain ⟨p, fix, near⟩ := Hadamard.exists_fixed (G := G) (W.ν (.fin fun i => ∏ P ∈ Ps i, P) (W.K Z a)) e
    fun g => by
      rw [Subgroup.smul_def, ← W.ν_g _ _ _ ok, W.K_g _ _ _ fun α => ⟨_, h.hasSize α⟩, dist_comm]
      refine W.block_le Ps _ _ _ (fun i P hP => (Finset.mem_filter.1 (hwin i hP)).2) ok fun P hP => ?_
      refine st P _ (hP.mono fun i hi => hwin i hi) (hgood P hP) (h.smul g) fun α => ?_
      exact congr_of_dvd (hG g g.2 α) (hP.mono fun i hi => pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hi) _)
  exact ⟨p, fun g hg => fix ⟨g, hg⟩, near⟩

theorem exists_places {a' b c : ℕ → ℕ} (W : LimitHeightInequalities R a' b c) {Z : σ → IntVariableSeq} {z} (h : R.Config Z z) {k : σ → ℕ}
    {a : σ × Fin R.n → ℝ≥0} {e : ℝ} (st : Stable W.toLimData Z z k a e) (hk : ∀ α, 0 < k α) (m : ℕ) {w : ℝ}
    (hw : 0 < w) (ht : ∀ α, m * (k α * w) < R.sz (z α)) :
    ∃ (u : Fin m → ℕ → ℕ) (pt : ∀ β, W.B (.fin (u β))), (∀ β, (LimitPlaceIndex.fin (u β)).IsAdmissiblePlace R ∧ (LimitPlaceIndex.fin (u β)).depth R = w) ∧
      (∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i)) ∧ (∀ β i, Squarefree (u β i)) ∧
      (∃ H : Fin m → Set GroupSeq, Regime.IndepGroups H ∧ ∀ β, ∀ g ∈ H β, g • pt β = pt β) ∧
      ∀ β, dist (pt β) (W.ν _ (W.K Z a)) ≤ e := by
  obtain ⟨𝒢, hwin, hmost, hgood⟩ := W.good (sizes R z) (Set.countable_range _)
  obtain ⟨Ps, hPs, hdisj, -, hrate⟩ :=
    R.exists_blocks 𝒢 hwin hmost 1 (Regime.exp_const 1) (fun _ => one_pos) m hw
  have prime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (hwin i (hPs β i hP))).2
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (∏ P ∈ Ps β i, P) (∏ P ∈ Ps β' i, P) := fun i β β' h =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun P' hP' =>
      (Nat.coprime_primes (prime β i P hP) (prime β' i P' hP')).2 ((hdisj i h).forall_ne_finset hP hP')
  obtain ⟨H, hH, hcongr⟩ := exists_groups h (u := fun β i => ∏ P ∈ Ps β i, P)
    (fun β i => Finset.prod_pos fun P hP => (prime β i P hP).pos) hw hrate hcop hk ht
  have point := fun β => (hH.subgroup β).elim fun G hG => (exists_point W.toLimData h st
    (fun i => (hPs β i).trans (hwin i)) (fun P hP => hgood P (hP.mono fun i hi => hPs β i hi))
    (admissible_of_pos_rate hw (hrate β)) G fun g hg α => hcongr β g (hG ▸ hg) α).imp fun p hp =>
      And.intro (fun g (hg : g ∈ H β) => hp.1 g (by rwa [← hG] at hg)) hp.2
  choose pt fix near using point
  refine ⟨fun β i => ∏ P ∈ Ps β i, P, pt, fun β => ⟨admissible_of_pos_rate hw (hrate β), Regime.lim_eq (hrate β)⟩, hcop,
    fun β i => ?_, ⟨H, hH, fix⟩, near⟩
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP P' hP' h => ?_)
    fun P hP => (prime β i P hP).squarefree
  exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (prime β i P hP) (prime β i P' hP')).2 h)

end AbcFoundations.Heights.OrderTwist
