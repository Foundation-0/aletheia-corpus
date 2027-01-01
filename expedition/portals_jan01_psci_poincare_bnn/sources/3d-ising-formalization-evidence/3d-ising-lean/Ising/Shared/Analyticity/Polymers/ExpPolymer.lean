import Ising.Shared.Analyticity.Polymers.ExpDefs
import Ising.Shared.Analyticity.Polymers.EncFactor
import Ising.Shared.Analyticity.BlockDynamics.DynLaw
import Ising.Shared.Analyticity.Polymers.ExpPolymerComb
import Ising.Shared.Analyticity.Pressure.LimitZeroFree

/-!
# Stage G of the Ott route: the polymer form of `Z_Λ(β + z) / Z_Λ(β)` (G1)

* `ottExp_partitionFn_eq_expect`: `Z_Λ(β + z) = Z_Λ(β) · E[∏_{v ∈ LL} (1 + f_v(s_T))]`, by
  stationarity (C1), the complex partition function being `ottLimitPartitionFn` of stage H.
* `ottExp_polymer_form` (**G1**): `Z_Λ(β + z) = Z_Λ(β) · Ξ(LL)`, where `Ξ` is the partition
  function `ottPolymer_Xi` of the polymer model on the coarse lattice with the ∗-adjacency
  `ottBox_starGraph`, polymers the ∗-connected sets and activities `ottExp_activity` (Ott,
  arXiv:2003.05879, (15)–(17)). The identity holds for every complex `z`.
-/

namespace Ising3D

/-! ### Linearity of the expectation and stationarity for complex observables -/

/-- The expectation of a finite sum is the sum of the expectations. -/
theorem ottExp_expect_sum (β q : ℝ) (Λ : Finset Site) (l S T : ℕ) {ι : Type*} (s : Finset ι)
    (F : ι → ottProb_space Λ l S T → ℂ) :
    ottProb_expect β q Λ l S T (fun ω ↦ ∑ i ∈ s, F i ω) =
      ∑ i ∈ s, ottProb_expect β q Λ l S T (F i) := by
  simp only [ottProb_expect, Finset.mul_sum]
  exact Finset.sum_comm

/-- **C1 for complex observables.** For `t ≤ T` and a complex observable `A`,
`Z_Λ(β) · E[A(s_t)] = Σ_σ A(σ) · boltzmann(σ)` (apply `ottDyn_global_stationary` to the real
and imaginary parts). -/
theorem ottExp_expect_global (β q : ℝ) (Λ : Finset Site) (l S T : ℕ) {t : ℕ} (ht : t ≤ T)
    (A : Finset Site → ℂ) :
    (partitionFn Λ (fun _ ↦ β) 0 : ℂ) * ottProb_expect β q Λ l S T
        (fun ω ↦ A (ottDyn_global Λ l S (ottProb_noise Λ l S T ω) t)) =
      ∑ σ ∈ Λ.powerset, A σ * (boltzmann Λ (fun _ ↦ β) 0 σ : ℂ) := by
  have hre := ottDyn_global_stationary β q Λ l S T ht (fun σ ↦ (A σ).re)
  have him := ottDyn_global_stationary β q Λ l S T ht (fun σ ↦ (A σ).im)
  have hZ : (partitionFn Λ (fun _ ↦ β) 0 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (partitionFn_pos Λ _ 0).ne'
  have hsplit : ottProb_expect β q Λ l S T
        (fun ω ↦ A (ottDyn_global Λ l S (ottProb_noise Λ l S T ω) t)) =
      (ottProb_mean β q Λ l S T
        (fun ω ↦ (A (ottDyn_global Λ l S (ottProb_noise Λ l S T ω) t)).re) : ℂ) +
      (ottProb_mean β q Λ l S T
        (fun ω ↦ (A (ottDyn_global Λ l S (ottProb_noise Λ l S T ω) t)).im) : ℂ) *
          Complex.I := by
    rw [← ottProb_expect_ofReal, ← ottProb_expect_ofReal]
    simp only [ottProb_expect]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [mul_assoc, ← mul_add, Complex.re_add_im]
  rw [hsplit, hre, him]
  simp only [gibbs, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [div_mul_eq_mul_div, ← add_div, mul_div_cancel₀ _ hZ, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  conv_rhs => rw [← Complex.re_add_im (A σ)]
  ring

/-! ### The block energies: partition of the bonds and locality -/

/-- All the entries of the vector `![a, a, a]` are `a`. -/
theorem ottExp_vec_const (a : ℕ) (i : Fin 3) : ![a, a, a] i = a := by
  fin_cases i <;> rfl

/-- The block index of a site of `Λ_N` belongs to the coarse lattice. -/
theorem ottExp_index_mem_coarse {L N : ℕ} {x : Site} (hx : x ∈ ottBox_region L N) :
    ottBox_index L x ∈ ottBox_coarse N := by
  simp only [ottBox_region, ottBox_coarse, box, Fintype.mem_piFinset, Finset.mem_Ico,
    ottExp_vec_const] at hx ⊢
  intro i
  have h := hx i
  have hpos : (0 : ℤ) < 2 * (L : ℤ) + 1 := by positivity
  unfold ottBox_index
  refine ⟨Int.ediv_nonneg h.1 hpos.le, Int.ediv_lt_of_lt_mul hpos ?_⟩
  have h2 := h.2
  push_cast at h2
  exact h2

/-- The block energies sum to the bond sum of the cube `Λ_N`. -/
theorem ottExp_sum_energy (L N : ℕ) (σ : Finset Site) :
    ∑ v ∈ ottBox_coarse N, ottExp_energy L N v σ = ottLimitBondSum (ottBox_region L N) σ := by
  unfold ottExp_energy ottLimitBondSum
  refine Finset.sum_fiberwise_of_maps_to (fun b hb ↦ ?_) _
  simp only [bonds, Finset.mem_filter, Finset.mem_product] at hb
  exact ottExp_index_mem_coarse hb.1.1

/-- `∏_{v ∈ LL} (1 + f_v(σ)) = exp (z · Σ_{⟨x,y⟩} σ_x σ_y)`. -/
theorem ottExp_prod_one_add_factor (L N : ℕ) (z : ℂ) (σ : Finset Site) :
    ∏ v ∈ ottBox_coarse N, (1 + ottExp_factor L N z v σ) =
      Complex.exp (z * (ottLimitBondSum (ottBox_region L N) σ : ℂ)) := by
  simp only [ottExp_factor, add_sub_cancel]
  rw [← Complex.exp_sum, ← Finset.mul_sum, ← ottExp_sum_energy, Complex.ofReal_sum]

/-- The Boltzmann weight on the isotropic zero-field line is `exp (β · bondSum)`. -/
theorem ottExp_boltzmann_iso (Λ : Finset Site) (β : ℝ) (σ : Finset Site) :
    boltzmann Λ (fun _ ↦ β) 0 σ = Real.exp (β * ottLimitBondSum Λ σ) := by
  unfold boltzmann ottLimitBondSum
  congr 1
  rw [zero_mul, add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- A site `y` of `Λ_N` with `x_i ≤ y_i ≤ x_i + 1` for all `i` lies in the enlarged block of the
block index of `x`. -/
theorem ottExp_mem_plusRegion {L N : ℕ} {x y : Site} (hy : y ∈ ottBox_region L N)
    (h : ∀ i, x i ≤ y i ∧ y i ≤ x i + 1) : y ∈ ottEnc_plusRegion L N {ottBox_index L x} := by
  refine Finset.mem_filter.2 ⟨hy, _, Finset.mem_singleton_self _, ottBlock_mem_ball.2 fun i ↦ ?_⟩
  have hpos : (0 : ℤ) < 2 * (L : ℤ) + 1 := by positivity
  have h1 := Int.ediv_mul_le (x i) hpos.ne'
  have h2 := Int.lt_ediv_add_one_mul_self (x i) hpos
  obtain ⟨h3, h4⟩ := h i
  simp only [ottBox_centre, ottBox_index]
  rw [abs_le]
  push_cast
  constructor <;> linarith

/-- `Δ⁺` is monotone in `Δ`. -/
theorem ottExp_plusRegion_mono (L N : ℕ) {Δ Δ' : Finset Site} (h : Δ ⊆ Δ') :
    ottEnc_plusRegion L N Δ ⊆ ottEnc_plusRegion L N Δ' := by
  intro x hx
  obtain ⟨hxΛ, j, hj, hxj⟩ := Finset.mem_filter.1 hx
  exact Finset.mem_filter.2 ⟨hxΛ, j, h hj, hxj⟩

/-- The block energy `H_v` only depends on the configuration on the enlarged block `{v}⁺`. -/
theorem ottExp_energy_congr {L N : ℕ} {v : Site} {σ σ' : Finset Site}
    (h : ∀ x ∈ ottEnc_plusRegion L N {v}, (x ∈ σ ↔ x ∈ σ')) :
    ottExp_energy L N v σ = ottExp_energy L N v σ' := by
  unfold ottExp_energy
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  obtain ⟨hbΛ, rfl⟩ := Finset.mem_filter.1 hb
  simp only [bonds, Finset.mem_filter, Finset.mem_product] at hbΛ
  have hspin : ∀ y ∈ ottEnc_plusRegion L N {ottBox_index L b.1}, spin σ y = spin σ' y := by
    intro y hy
    unfold spin
    simp only [h y hy]
  have hunit : ∀ i, (0 : ℤ) ≤ unitVec b.2 i ∧ unitVec b.2 i ≤ 1 := by
    intro i
    unfold unitVec
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  rw [hspin _ (ottExp_mem_plusRegion hbΛ.1.1 fun i ↦ ⟨le_rfl, by omega⟩),
    hspin _ (ottExp_mem_plusRegion hbΛ.2 fun i ↦ by
      have := hunit i
      simp only [Pi.add_apply]
      omega)]

/-- The product `∏_{v ∈ A} f_v` only depends on the configuration on `A⁺`. -/
theorem ottExp_prod_factor_congr {L N : ℕ} (z : ℂ) {A : Finset Site} {σ σ' : Finset Site}
    (h : ∀ x ∈ ottEnc_plusRegion L N A, (x ∈ σ ↔ x ∈ σ')) :
    ∏ v ∈ A, ottExp_factor L N z v σ = ∏ v ∈ A, ottExp_factor L N z v σ' := by
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  unfold ottExp_factor
  rw [ottExp_energy_congr fun x hx ↦
    h x (ottExp_plusRegion_mono L N (Finset.singleton_subset_iff.2 hv) hx)]

/-- **Expansion of the ratio of partition functions.** For every complex `z`,
`Z_Λ(β + z) = Z_Λ(β) · E[∏_{v ∈ LL} (1 + f_v(s_T))]` on the cube `Λ = Λ_N`, where `s_T` is the
final configuration of the dynamics and `f_v = exp (z H_v) - 1`. -/
theorem ottExp_partitionFn_eq_expect (β : ℝ) (l S L K N M : ℕ) (z : ℂ) :
    ottLimitPartitionFn (ottBox_region L N) (fun _ ↦ (β : ℂ) + z) 0 =
      (partitionFn (ottBox_region L N) (fun _ ↦ β) 0 : ℂ) *
        ottProb_expect β (ottConst_q l) (ottBox_region L N) l S (M * K) (fun ω ↦
          ∏ v ∈ ottBox_coarse N, (1 + ottExp_factor L N z v (ottEnc_final l S L K N M ω))) := by
  have h := ottExp_expect_global β (ottConst_q l) (ottBox_region L N) l S (M * K) le_rfl
    (fun σ ↦ Complex.exp (z * (ottLimitBondSum (ottBox_region L N) σ : ℂ)))
  simp only [ottExp_prod_one_add_factor]
  unfold ottEnc_final
  rw [h, ottLimitPartitionFn_iso]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [ottExp_boltzmann_iso, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ### The pointwise polymer identity and the factorisation over a polymer family -/

/-- **G1, pointwise.** For every sample `ω`, `∏_{v ∈ LL} (1 + f_v(s_T))` is the polymer partition
function of the coarse lattice with the pointwise activities
`Σ_{A ⊆ γ} ∏_{v ∈ A} f_v(s_T) · 1{C_A = γ}` on the ∗-connected sets `γ` (F0 and
`ottExp_sum_prod_eq_Xi`). -/
theorem ottExp_prod_one_add_eq_Xi (l S L K N M : ℕ) (z : ℂ) (ω : ottEnc_sample l S L K N M) :
    ∏ v ∈ ottBox_coarse N, (1 + ottExp_factor L N z v (ottEnc_final l S L K N M ω)) =
      ottPolymer_Xi ottBox_starGraph (ottPolymer_trunc ottBox_starGraph
        (ottExp_ptAct (ottEnc_clusterAt l S L K N M ω)
          (fun v ↦ ottExp_factor L N z v (ottEnc_final l S L K N M ω)))) (ottBox_coarse N) := by
  have h := ottExp_sum_prod_eq_Xi ottBox_starGraph (R := ottBox_coarse N)
    (C := ottEnc_clusterAt l S L K N M ω) (fun A ↦ ottEnc_clusterOf_biUnion N M _ A)
    (fun y hy ↦ ottEnc_mem_clusterOf_self _ hy)
    (fun y hy ↦ ottEnc_clusterOf_connected (ottEnc_notGood_subset l S L K N M _) hy)
    (fun v ↦ ottExp_factor L N z v (ottEnc_final l S L K N M ω)) (ottBox_coarse N) subset_rfl
  rw [Finset.prod_one_add, ← h]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  exact (Finset.filter_true_of_mem fun A _ ↦ ottEnc_clusterOf_subset N M _ A).symm

/-- **F3 for a family of polymers.** For `K ≥ 1`, `L ≥ 3 l + 1` and a family `F` of pairwise
disjoint sets of blocks, all different from the whole coarse lattice, the expectation of the
product of the pointwise activities is the product of the activities. -/
theorem ottExp_expect_prod_ptAct {β : ℝ} {l S L K N M : ℕ} (hK : 1 ≤ K) (hL : 3 * l + 1 ≤ L)
    (z : ℂ) (F : Finset (Finset Site))
    (hF : ∀ γ ∈ F, γ ⊆ ottBox_coarse N ∧ γ ≠ ottBox_coarse N)
    (hdisj : ∀ γ ∈ F, ∀ γ' ∈ F, γ ≠ γ' → Disjoint γ γ') :
    ottProb_expect β (ottConst_q l) (ottBox_region L N) l S (M * K) (fun ω ↦
        ∏ γ ∈ F, ottExp_ptAct (ottEnc_clusterAt l S L K N M ω)
          (fun v ↦ ottExp_factor L N z v (ottEnc_final l S L K N M ω)) γ) =
      ∏ γ ∈ F, ottExp_activity β l S L K N M z γ := by
  unfold ottExp_ptAct ottExp_activity
  simp only [Finset.prod_sum]
  rw [ottExp_expect_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_pi] at hp
  exact ottEnc_expect_prod hK hL F.attach (fun γ ↦ p γ.1 γ.2) (fun γ ↦ γ.1)
    (fun γ _ ↦ (Finset.mem_powerset.1 (hp γ.1 γ.2)).trans (hF γ.1 γ.2).1)
    (fun γ _ ↦ (hF γ.1 γ.2).2)
    (fun γ _ γ' _ hne ↦ hdisj γ.1 γ.2 γ'.1 γ'.2 fun h ↦ hne (Subtype.ext h))
    (fun γ σ ↦ ∏ v ∈ p γ.1 γ.2, ottExp_factor L N z v σ)
    (fun γ _ σ σ' h ↦ ottExp_prod_factor_congr z h)

/-- For an admissible polymer family `F` of the coarse lattice, the expectation of the product
of the truncated pointwise activities is the product of the truncated activities: if all members
of `F` are ∗-connected this is F3 (or linearity, when `F` consists of the giant polymer), and
otherwise both sides vanish. -/
theorem ottExp_expect_prod_trunc {β : ℝ} {l S L K N M : ℕ} (hK : 1 ≤ K) (hL : 3 * l + 1 ≤ L)
    (z : ℂ) {F : Finset (Finset Site)}
    (hF : F ∈ ottPolymer_fam ottBox_starGraph (ottBox_coarse N)) :
    ottProb_expect β (ottConst_q l) (ottBox_region L N) l S (M * K) (fun ω ↦
        ∏ γ ∈ F, ottPolymer_trunc ottBox_starGraph
          (ottExp_ptAct (ottEnc_clusterAt l S L K N M ω)
            (fun v ↦ ottExp_factor L N z v (ottEnc_final l S L K N M ω))) γ) =
      ∏ γ ∈ F, ottPolymer_trunc ottBox_starGraph (ottExp_activity β l S L K N M z) γ := by
  obtain ⟨h1, h2⟩ := ottPolymer_mem_fam.1 hF
  by_cases hall : ∀ γ ∈ F, (ottBox_starGraph.induce (γ : Set Site)).Connected
  · have e1 : ∀ ω : ottEnc_sample l S L K N M,
        ∏ γ ∈ F, ottPolymer_trunc ottBox_starGraph
          (ottExp_ptAct (ottEnc_clusterAt l S L K N M ω)
            (fun v ↦ ottExp_factor L N z v (ottEnc_final l S L K N M ω))) γ =
        ∏ γ ∈ F, ottExp_ptAct (ottEnc_clusterAt l S L K N M ω)
          (fun v ↦ ottExp_factor L N z v (ottEnc_final l S L K N M ω)) γ := fun ω ↦
      Finset.prod_congr rfl fun γ hγ ↦ ottPolymer_trunc_of_connected (hall γ hγ)
    simp only [e1]
    rw [Finset.prod_congr rfl fun γ hγ ↦ ottPolymer_trunc_of_connected (hall γ hγ)]
    by_cases hLL : ottBox_coarse N ∈ F
    · have hFeq : F = {ottBox_coarse N} := by
        refine Finset.eq_singleton_iff_unique_mem.2 ⟨hLL, fun γ hγ ↦ ?_⟩
        by_contra hne
        obtain ⟨hsub, y, hy⟩ := h1 γ hγ
        exact (h2 γ hγ _ hLL hne y hy y (hsub hy)).1 rfl
      rw [hFeq]
      simp only [Finset.prod_singleton]
      unfold ottExp_ptAct ottExp_activity
      exact ottExp_expect_sum _ _ _ _ _ _ _ _
    · exact ottExp_expect_prod_ptAct hK hL z F
        (fun γ hγ ↦ ⟨(h1 γ hγ).1, fun h ↦ hLL (h ▸ hγ)⟩)
        (fun γ hγ γ' hγ' hne ↦ Finset.disjoint_left.2 fun y hy hy' ↦
          (h2 γ hγ γ' hγ' hne y hy y hy').1 rfl)
  · push Not at hall
    obtain ⟨γ, hγ, hnc⟩ := hall
    have e0 : ∀ ω : ottEnc_sample l S L K N M,
        ∏ γ ∈ F, ottPolymer_trunc ottBox_starGraph
          (ottExp_ptAct (ottEnc_clusterAt l S L K N M ω)
            (fun v ↦ ottExp_factor L N z v (ottEnc_final l S L K N M ω))) γ = 0 := fun ω ↦
      Finset.prod_eq_zero hγ (ottPolymer_trunc_of_not_connected hnc)
    simp only [e0]
    rw [Finset.prod_eq_zero hγ (ottPolymer_trunc_of_not_connected hnc)]
    simp [ottProb_expect]

/-- **G1 (polymer form).** For `K ≥ 1`, `L ≥ 3 l + 1` and every complex `z`,
`Z_Λ(β + z) = Z_Λ(β) · Ξ(LL)`, the polymer partition function of the ∗-connected subsets of the
coarse lattice with activities `w_z = ottExp_activity β l S L K N M z` (decompose `C_A` into its
∗-components and use the factorisation F3). -/
theorem ottExp_polymer_form (β : ℝ) {l S L K : ℕ} (hK : 1 ≤ K) (hL : 3 * l + 1 ≤ L) (N M : ℕ)
    (z : ℂ) :
    ottLimitPartitionFn (ottBox_region L N) (fun _ ↦ (β : ℂ) + z) 0 =
      (partitionFn (ottBox_region L N) (fun _ ↦ β) 0 : ℂ) *
        ottPolymer_Xi ottBox_starGraph
          (ottPolymer_trunc ottBox_starGraph (ottExp_activity β l S L K N M z))
          (ottBox_coarse N) := by
  rw [ottExp_partitionFn_eq_expect β l S L K N M z]
  congr 1
  simp only [ottExp_prod_one_add_eq_Xi]
  unfold ottPolymer_Xi
  rw [ottExp_expect_sum]
  exact Finset.sum_congr rfl fun F hF ↦ ottExp_expect_prod_trunc hK hL z hF

end Ising3D
