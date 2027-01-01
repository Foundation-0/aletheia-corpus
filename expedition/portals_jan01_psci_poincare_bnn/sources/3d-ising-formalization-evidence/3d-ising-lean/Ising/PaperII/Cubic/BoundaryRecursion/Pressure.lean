import Ising.PaperII.Cubic.BoundaryRecursion.Limit

/-!
# The physical pressure and fixed exterior spins (stage AD)

`manuscript/cubic_ising_ams.tex`, tex 775-841:

* `cubAD_Zcube_eq_partitionFn`: the cube partition function `Z_{C_N}(K)` of the paper is the
  library's `partitionFn (box N) K 0`;
* `cubAD_physical_pressure`: eq. `bulk:physical-pressure`, for `K_i ≥ 0` the limit
  `p₃(K) = lim N⁻³ log Z_{C_N}(K)` exists, equals `log 2 + Σ_i log cosh K_i + φ₃(tanh K)`, and
  equals the library's `pressure K 0`;
* `cubAD_boundary_independence`: Proposition 4.3 (`bulk:boundary-independence`), for every real
  `K` and every exterior assignment `τ`,
  `|N⁻³ log Z^τ_{C_N}(K) - N⁻³ log Z_{C_N}(K)| ≤ (2/N) Σ_i |K_i|`;
* `cubAD_boundary_independence_limit`, `cubAD_tendsto_Ztau_pressure`: exterior spins, even ones
  depending on `N`, do not change the thermodynamic pressure.

Auxiliary results (prefix `cubAD_pr_`): the normalisation of `Z_{C_N}` with `N²(N - 1)` edges per
direction, the convergence of the cube sequence to `pressure K 0` for every real `K`, and the
count of at most `2N²` boundary pairs per direction that bounds the boundary energy.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset Filter Topology

/-- The paper's cube partition function (directional couplings `K_e = K_{dir e}`) is the
library's zero-field partition function of the box with sides `N`. -/
theorem cubAD_Zcube_eq_partitionFn (N : ℕ) (K : Fin 3 → ℝ) :
    cubAD_Zcube N K = partitionFn (cubAD_cube N) K 0 := by
  unfold cubAD_Zcube cubAA_Z partitionFn boltzmann
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [zero_mul, add_zero, latticeEdges, Finset.sum_image bond_sym2_injective.injOn]
  refine congrArg Real.exp (Finset.sum_congr rfl fun b _ ↦ ?_)
  dsimp only
  rw [cubAA_dir_bond]
  simp only [pairSpin, Sym2.lift_mk]
  ring

/-- The normalisation `Z_{C_N}(K) = 2^{N³} (∏_i cosh(K_i)^{N²(N-1)}) P^□_N(tanh K)` of the cube
partition function (eq. `partition-normalization` with `N²(N - 1)` edges per direction). -/
theorem cubAD_pr_Zcube_eq (N : ℕ) (K : Fin 3 → ℝ) :
    cubAD_Zcube N K = 2 ^ (N ^ 3) * (∏ i, Real.cosh (K i) ^ (N ^ 2 * (N - 1))) *
      MvPolynomial.aeval (fun i ↦ Real.tanh (K i)) (cubAD_P N) := by
  have hcard : (cubAD_cube N).card = N ^ 3 := by
    rw [cubAD_cube, card_box]
    ring
  have hprod : ∏ e ∈ latticeEdges (cubAD_cube N), Real.cosh (K (cubAA_dir e)) =
      ∏ i, Real.cosh (K i) ^ (N ^ 2 * (N - 1)) := by
    rw [← Finset.prod_fiberwise (latticeEdges (cubAD_cube N)) cubAA_dir]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_congr rfl (g := fun _ ↦ Real.cosh (K i))
      (fun e he ↦ by rw [(Finset.mem_filter.1 he).2]), Finset.prod_const,
      cubAD_card_latticeEdges_dir]
  rw [cubAD_Zcube, cubAA_Z_eq _ _ (latticeEdges_valid _), cubAD_P, MvPolynomial.aeval_rename,
    hcard, hprod]
  rfl

/-- For couplings `K_i ≥ 0` the point `tanh K` lies in `[0, 1]³`. -/
theorem cubAD_pr_tanh_mem (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i) :
    (fun i ↦ Real.tanh (K i)) ∈ Set.Icc (0 : Fin 3 → ℝ) 1 := by
  refine ⟨fun i ↦ ?_, fun i ↦ (Real.tanh_lt_one _).le⟩
  dsimp only
  rw [Pi.zero_apply, Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.2 (hK i)) (Real.cosh_pos _).le

/-- For `K_i ≥ 0`: `log Z_{C_N}(K) = N³ log 2 + Σ_i N²(N-1) log cosh K_i + log P^□_N(tanh K)`. -/
theorem cubAD_pr_log_Zcube (N : ℕ) (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i) :
    Real.log (cubAD_Zcube N K) = ((N ^ 3 : ℕ) : ℝ) * Real.log 2 +
      ∑ i, ((N ^ 2 * (N - 1) : ℕ) : ℝ) * Real.log (Real.cosh (K i)) +
        Real.log (MvPolynomial.aeval (fun i ↦ Real.tanh (K i)) (cubAD_P N)) := by
  have hP := cubAD_one_le_P N (cubAD_pr_tanh_mem K hK)
  rw [cubAD_pr_Zcube_eq, Real.log_mul (by positivity) (by linarith), Real.log_mul
    (by positivity) (Finset.prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero _ (Real.cosh_pos _).ne'),
    Real.log_pow, Real.log_prod (fun i _ ↦ pow_ne_zero _ (Real.cosh_pos _).ne')]
  simp only [Real.log_pow]

/-- `N²(N - 1)/N³ → 1`. -/
theorem cubAD_pr_tendsto_coeff :
    Tendsto (fun N : ℕ ↦ ((N ^ 2 * (N - 1) : ℕ) : ℝ) / (N : ℝ) ^ 3) atTop (𝓝 1) := by
  have h : Tendsto (fun N : ℕ ↦ 1 - 1 / (N : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat 1)
  refine h.congr' (eventually_atTop.2 ⟨1, fun N hN ↦ ?_⟩)
  have hN' : (N : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  dsimp only
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hN, Nat.cast_one]
  field_simp

/-- For every real `K` the free-boundary cube sequence `N⁻³ log Z_{C_N}(K)` converges to the
library's pressure `pressure K 0` (the cubes are boxes with all sides tending to infinity). -/
theorem cubAD_pr_tendsto_cube (K : Fin 3 → ℝ) :
    Tendsto (fun N : ℕ ↦ Real.log (cubAD_Zcube N K) / (N : ℝ) ^ 3) atTop
      (𝓝 (pressure K 0)) := by
  have hD : Tendsto (fun N : ℕ ↦ fun _ : Fin 3 ↦ N) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨Finset.univ.sup b, fun n hn d ↦
      (Finset.le_sup (f := b) (Finset.mem_univ d)).trans hn⟩
  refine ((tendsto_pressure K 0).comp hD).congr fun N ↦ ?_
  simp only [Function.comp_apply]
  rw [cubAD_Zcube_eq_partitionFn, show ((N * N * N : ℕ) : ℝ) = (N : ℝ) ^ 3 by push_cast; ring]
  rfl

/-- The physical pressure (eq. `bulk:physical-pressure`, tex 775-790): for couplings `K_i ≥ 0`,
`N⁻³ log Z_{C_N}(K) → log 2 + Σ_i log cosh K_i + φ₃(tanh K)`; hence `p₃(K)` is this value, and
it is the library's pressure `pressure K 0` (limit over all boxes). -/
theorem cubAD_physical_pressure (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i) :
    Tendsto (fun N : ℕ ↦ Real.log (cubAD_Zcube N K) / (N : ℝ) ^ 3) atTop
        (𝓝 (Real.log 2 + ∑ i, Real.log (Real.cosh (K i)) +
          cubAD_phi3 fun i ↦ Real.tanh (K i))) ∧
      cubAD_p3 K = Real.log 2 + ∑ i, Real.log (Real.cosh (K i)) +
          cubAD_phi3 (fun i ↦ Real.tanh (K i)) ∧
      pressure K 0 = cubAD_p3 K := by
  have hlim : Tendsto (fun N : ℕ ↦ Real.log (cubAD_Zcube N K) / (N : ℝ) ^ 3) atTop
      (𝓝 (Real.log 2 + ∑ i, Real.log (Real.cosh (K i)) +
        cubAD_phi3 fun i ↦ Real.tanh (K i))) := by
    have h1 := ((tendsto_const_nhds (x := Real.log 2)).add (tendsto_finsetSum Finset.univ
      fun i _ ↦ cubAD_pr_tendsto_coeff.mul_const (Real.log (Real.cosh (K i))))).add
      (cubAD_tendsto_f (cubAD_pr_tanh_mem K hK))
    simp only [one_mul] at h1
    refine h1.congr' (eventually_atTop.2 ⟨1, fun N hN ↦ ?_⟩)
    have hN3 : (N : ℝ) ^ 3 ≠ 0 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      positivity
    dsimp only
    rw [cubAD_pr_log_Zcube N K hK, cubAD_f, add_div, add_div, Finset.sum_div]
    simp only [div_mul_eq_mul_div]
    push_cast
    field_simp
  have hp3 : cubAD_p3 K = Real.log 2 + ∑ i, Real.log (Real.cosh (K i)) +
      cubAD_phi3 (fun i ↦ Real.tanh (K i)) := hlim.limUnder_eq
  exact ⟨hlim, hp3, (tendsto_nhds_unique (cubAD_pr_tendsto_cube K) hlim).trans hp3.symm⟩

/-- The face `{u ∈ C_N : u + e_i ∉ C_N}` of the cube has at most `N²` sites. -/
theorem cubAD_pr_card_filter_add_not (N : ℕ) (i : Fin 3) :
    ((cubAD_cube N).filter fun u ↦ u + unitVec i ∉ cubAD_cube N).card ≤ N ^ 2 := by
  show ((box fun _ ↦ N).filter fun u ↦ u + unitVec i ∉ box fun _ ↦ N).card ≤ N ^ 2
  have hc := Finset.card_filter_add_card_filter_not (s := box fun _ ↦ N)
    (fun u ↦ u + unitVec i ∈ box fun _ ↦ N)
  have hA : ((box fun _ ↦ N).filter fun u ↦ u + unitVec i ∈ box fun _ ↦ N).card =
      N ^ 2 * (N - 1) := by
    rw [filter_box_add_unitVec, card_box_eq_prod, Fin.prod_univ_three]
    fin_cases i <;> simp [sq] <;> ring
  rw [hA, card_box] at hc
  generalize ((box fun _ ↦ N).filter fun u ↦ u + unitVec i ∉ box fun _ ↦ N).card = b at hc ⊢
  rcases N with _ | m
  · simp at hc
    simp [hc]
  · simp only [Nat.add_sub_cancel] at hc
    nlinarith

/-- For any finite `Λ ⊂ ℤ³` and vector `a`, `#{u ∈ Λ : u - a ∉ Λ} = #{u ∈ Λ : u + a ∉ Λ}`
(both are `#Λ` minus the number of pairs `u, u + a` in `Λ`). -/
theorem cubAD_pr_card_filter_sub_not (Λ : Finset Site) (a : Site) :
    (Λ.filter fun u ↦ u - a ∉ Λ).card = (Λ.filter fun u ↦ u + a ∉ Λ).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := Λ) (fun u ↦ u + a ∈ Λ)
  have h2 := Finset.card_filter_add_card_filter_not (s := Λ) (fun u ↦ u - a ∈ Λ)
  have himg : (Λ.filter fun u ↦ u - a ∈ Λ) = (Λ.filter fun u ↦ u + a ∈ Λ).image (· + a) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hw, hwa⟩
      exact ⟨w - a, ⟨hwa, by simpa using hw⟩, by simp⟩
    · rintro ⟨u, ⟨hu, hua⟩, rfl⟩
      exact ⟨hua, by simpa using hu⟩
  rw [himg, Finset.card_image_of_injective _ (add_left_injective a)] at h2
  omega

/-- The direction of the pair `{v, v - e_i}` is `i`. -/
theorem cubAD_pr_dir_sub (v : Site) (i : Fin 3) : cubAA_dir s(v, v - unitVec i) = i := by
  rw [Sym2.eq_swap, show v = v - unitVec i + unitVec i by simp, add_sub_cancel_right,
    cubAA_dir_bond]

/-- At most `2N²` boundary pairs `(u, v)`, `u ∈ C_N`, `v ∉ C_N`, `u ∼ v`, have direction `i`:
they are `(u, u + e_i)` with `u + e_i ∉ C_N` or `(u, u - e_i)` with `u - e_i ∉ C_N`. -/
theorem cubAD_pr_card_extPairs_dir (N : ℕ) (i : Fin 3) :
    ((cubAD_extPairs N).filter fun p ↦ cubAA_dir s(p.1, p.2) = i).card ≤ 2 * N ^ 2 := by
  set A := (cubAD_cube N).filter fun u ↦ u + unitVec i ∉ cubAD_cube N
  set B := (cubAD_cube N).filter fun u ↦ u - unitVec i ∉ cubAD_cube N
  have hsub : ((cubAD_extPairs N).filter fun p ↦ cubAA_dir s(p.1, p.2) = i) ⊆
      A.image (fun u ↦ (u, u + unitVec i)) ∪ B.image (fun u ↦ (u, u - unitVec i)) := by
    intro p hp
    obtain ⟨hp, hdir⟩ := Finset.mem_filter.1 hp
    simp only [cubAD_extPairs, cubAD_extBdry, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hu, -, hv⟩, hnb⟩ := hp
    simp only [cubAD_nbrs, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hnb
    rcases hnb with ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [← hj, cubAA_dir_bond] at hdir
      subst hdir
      refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨p.1, Finset.mem_filter.2
        ⟨hu, hj ▸ hv⟩, ?_⟩)
      rw [hj]
    · rw [← hj, cubAD_pr_dir_sub] at hdir
      subst hdir
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨p.1, Finset.mem_filter.2
        ⟨hu, hj ▸ hv⟩, ?_⟩)
      rw [hj]
  have hB : B.card ≤ N ^ 2 := by
    rw [cubAD_pr_card_filter_sub_not]
    exact cubAD_pr_card_filter_add_not N i
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ A.card + B.card := (Finset.card_union_le _ _).trans
        (add_le_add Finset.card_image_le Finset.card_image_le)
    _ ≤ N ^ 2 + N ^ 2 := add_le_add (cubAD_pr_card_filter_add_not N i) hB
    _ = 2 * N ^ 2 := by ring

/-- A spin has absolute value one. -/
theorem cubAD_pr_abs_spin (S : Finset Site) (x : Site) : |spin S x| = 1 := by
  unfold spin
  split_ifs <;> simp

/-- The boundary energy is bounded independently of the spins:
`|V_N(σ, τ; K)| ≤ 2N² Σ_i |K_i|`. -/
theorem cubAD_pr_abs_VN_le (N : ℕ) (K : Fin 3 → ℝ) (T Tτ : Finset Site) :
    |cubAD_VN N K T Tτ| ≤ 2 * (N : ℝ) ^ 2 * ∑ i, |K i| := by
  unfold cubAD_VN
  calc _ ≤ ∑ p ∈ cubAD_extPairs N, |K (cubAA_dir s(p.1, p.2))| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
        rw [abs_mul, abs_mul, cubAD_pr_abs_spin, cubAD_pr_abs_spin, mul_one, mul_one]
    _ = ∑ i, ∑ p ∈ (cubAD_extPairs N).filter (fun p ↦ cubAA_dir s(p.1, p.2) = i), |K i| := by
        rw [← Finset.sum_fiberwise (cubAD_extPairs N) (fun p ↦ cubAA_dir s(p.1, p.2))]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
        rw [(Finset.mem_filter.1 hp).2]
    _ = ∑ i, (((cubAD_extPairs N).filter
          (fun p ↦ cubAA_dir s(p.1, p.2) = i)).card : ℝ) * |K i| := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i, 2 * (N : ℝ) ^ 2 * |K i| := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact_mod_cast cubAD_pr_card_extPairs_dir N i
    _ = 2 * (N : ℝ) ^ 2 * ∑ i, |K i| := by rw [Finset.mul_sum]

/-- Independence of fixed exterior spins (Proposition 4.3, eq. `bulk:boundary-comparison`,
tex 792-818): for every real `K`, every `N` and every exterior assignment `τ` (given by its
minus set `Tτ`; only its values on `∂_ext C_N` enter),
`|N⁻³ log Z^τ_{C_N}(K) - N⁻³ log Z_{C_N}(K)| ≤ (2/N) Σ_i |K_i|`. -/
theorem cubAD_boundary_independence (N : ℕ) (K : Fin 3 → ℝ) (Tτ : Finset Site) :
    |Real.log (cubAD_Ztau N K Tτ) / (N : ℝ) ^ 3 - Real.log (cubAD_Zcube N K) / (N : ℝ) ^ 3| ≤
      2 / N * ∑ i, |K i| := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  set D := 2 * (N : ℝ) ^ 2 * ∑ i, |K i| with hD
  have hZ : cubAD_Zcube N K =
      ∑ T ∈ (cubAD_cube N).powerset, Real.exp (cubAD_UN N K T) := rfl
  have hZpos : 0 < cubAD_Zcube N K := by
    rw [hZ]
    exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨∅, Finset.empty_mem_powerset _⟩
  have hup : cubAD_Ztau N K Tτ ≤ Real.exp D * cubAD_Zcube N K := by
    rw [hZ, Finset.mul_sum, cubAD_Ztau]
    refine Finset.sum_le_sum fun T _ ↦ ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (cubAD_pr_abs_VN_le N K T Tτ)).2])
  have hlo : Real.exp (-D) * cubAD_Zcube N K ≤ cubAD_Ztau N K Tτ := by
    rw [hZ, Finset.mul_sum, cubAD_Ztau]
    refine Finset.sum_le_sum fun T _ ↦ ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (cubAD_pr_abs_VN_le N K T Tτ)).1])
  have hτpos : 0 < cubAD_Ztau N K Tτ := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hZpos) hlo
  have h1 := Real.log_le_log hτpos hup
  have h2 := Real.log_le_log (mul_pos (Real.exp_pos _) hZpos) hlo
  rw [Real.log_mul (Real.exp_pos _).ne' hZpos.ne', Real.log_exp] at h1 h2
  have hN3 : (0 : ℝ) < (N : ℝ) ^ 3 := by positivity
  rw [← sub_div, abs_div, abs_of_pos hN3, div_le_iff₀ hN3,
    show (2 / (N : ℝ) * ∑ i, |K i|) * (N : ℝ) ^ 3 = D by
      rw [hD]
      field_simp]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The final assertion of Proposition 4.3 (tex 819-821): when the free-boundary limit exists,
every choice of exterior spins, even one depending on `N`, has the same thermodynamic
pressure. -/
theorem cubAD_boundary_independence_limit (K : Fin 3 → ℝ) (Tτ : ℕ → Finset Site) (p : ℝ)
    (hp : Tendsto (fun N : ℕ ↦ Real.log (cubAD_Zcube N K) / (N : ℝ) ^ 3) atTop (𝓝 p)) :
    Tendsto (fun N : ℕ ↦ Real.log (cubAD_Ztau N K (Tτ N)) / (N : ℝ) ^ 3) atTop (𝓝 p) := by
  have hb : Tendsto (fun N : ℕ ↦ 2 / (N : ℝ) * ∑ i, |K i|) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).mul_const (∑ i, |K i|)
  have hd := squeeze_zero_norm (fun N ↦ by
    rw [Real.norm_eq_abs]
    exact cubAD_boundary_independence N K (Tτ N)) hb
  simpa using hp.add hd

/-- For every real `K` the free-boundary cube limit exists (it is the library's
`pressure K 0`), so every choice of exterior spins gives `pressure K 0`. -/
theorem cubAD_tendsto_Ztau_pressure (K : Fin 3 → ℝ) (Tτ : ℕ → Finset Site) :
    Tendsto (fun N : ℕ ↦ Real.log (cubAD_Ztau N K (Tτ N)) / (N : ℝ) ^ 3) atTop
      (𝓝 (pressure K 0)) :=
  cubAD_boundary_independence_limit K Tτ _ (cubAD_pr_tendsto_cube K)

end

end Ising3D
