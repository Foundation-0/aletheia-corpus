import Ising.PaperII.Cubic.BoundaryRecursion.Limit

/-!
# The periodic normalisation has the same limit (stage AD)

`manuscript/cubic_ising_ams.tex`, Theorem 4.2, last assertion (tex 699-700, 765-772): for
`N ≥ 3` the torus `T_N = (ℤ/N)³` is obtained from `C_N` by adding at most `N²` edges in each
direction, so `0 ≤ N⁻³ log P_{T_N}(t) - f_N(t) ≤ A(t)/N` on `[0, 1]³`, and
`N⁻³ log P_{T_N}(t) → φ₃(t)` uniformly on `[0, 1]³`.

Auxiliary results (prefix `cubAD_to_`): the reduction map `cubAD_to_red N : ℤ³ → (ℤ/N)³`, which
embeds the edges of `C_N` into the torus without changing directions, and the count of at most
`N²` torus edges per direction outside the image (`cubAD_to_card_extra_dir`).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset Filter Topology

/-- The reduction map `ℤ³ → (ℤ/N)³`, `x ↦ (x_i mod N)_i`. -/
def cubAD_to_red (N : ℕ) (x : Site) : InfraSite N := fun i ↦ ((x i : ℤ) : ZMod N)

/-- Reduction mod `N` maps `x + e_d` to `x̄ + ē_d`. -/
theorem cubAD_to_red_add_unitVec (N : ℕ) (x : Site) (d : Fin 3) :
    cubAD_to_red N (x + unitVec d) = cubAD_to_red N x + infraUnit N d := by
  funext j
  simp only [cubAD_to_red, Pi.add_apply, unitVec, infraUnit, Pi.single_apply]
  split_ifs <;> push_cast <;> ring

/-- Reduction mod `N` is injective on the cube `C_N = {0, …, N-1}³`. -/
theorem cubAD_to_red_injOn (N : ℕ) : Set.InjOn (cubAD_to_red N) ↑(cubAD_cube N) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, cubAD_mem_cube] at hx hy
  funext i
  have h := congrFun hxy i
  simp only [cubAD_to_red] at h
  rw [ZMod.intCast_eq_intCast_iff'] at h
  rwa [Int.emod_eq_of_lt (hx i).1 (hx i).2, Int.emod_eq_of_lt (hy i).1 (hy i).2] at h

/-- For `N ≥ 2` the torus edge `{a, a + ē_d}` has direction `d`. -/
theorem cubAD_to_torusDir_bond (N : ℕ) (hN : 2 ≤ N) (a : InfraSite N) (d : Fin 3) :
    cubAD_torusDir N s(a, a + infraUnit N d) = d := by
  have h1 := infra_one_ne_zero hN
  fin_cases d <;> simp [cubAD_torusDir, infraUnit, h1]

/-- The reductions of the lattice edges of `C_N` are edges of the torus `T_N`. -/
theorem cubAD_to_image_subset (N : ℕ) [NeZero N] :
    (latticeEdges (cubAD_cube N)).image (Sym2.map (cubAD_to_red N)) ⊆ infraEdges N := by
  intro e he
  obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 he
  obtain ⟨x0, d, -, -, rfl⟩ := cubAD_mem_latticeEdges.1 he0
  rw [Sym2.map_mk, cubAD_to_red_add_unitVec]
  exact infraEdges_mk_add_mem N _ d

/-- For `N ≥ 2`, the even-subgraph polynomial of the reduced cube edges, with the torus
directional weights `x_e = t_{dir e}`, is `P^□_N(t)`. -/
theorem cubAD_to_aeval_P_image (N : ℕ) (hN : 2 ≤ N) (t : Fin 3 → ℝ) :
    MvPolynomial.aeval (fun e ↦ t (cubAD_torusDir N e))
        (cubAA_P ((latticeEdges (cubAD_cube N)).image (Sym2.map (cubAD_to_red N)))) =
      MvPolynomial.aeval t (cubAD_P N) := by
  have hf : Set.InjOn (cubAD_to_red N)
      ↑(cubAA_verts (latticeEdges (cubAD_cube N)) ∪ (∅ : Finset Site)) := by
    refine (cubAD_to_red_injOn N).mono (Finset.coe_subset.2 ?_)
    rw [Finset.union_empty]
    exact cubAD_verts_latticeEdges_subset _
  have h := cubAD_N_image (cubAD_to_red N) hf
  rw [Finset.image_empty, cubAA_N_empty, cubAA_N_empty] at h
  rw [h, MvPolynomial.aeval_rename, cubAD_P, MvPolynomial.aeval_rename]
  refine cubAD_aeval_P_congr fun e he ↦ ?_
  obtain ⟨x0, d, -, -, rfl⟩ := cubAD_mem_latticeEdges.1 he
  simp only [Function.comp_apply]
  rw [Sym2.map_mk, cubAD_to_red_add_unitVec, cubAD_to_torusDir_bond N hN, cubAA_dir_bond]

/-- For `N ≥ 2` at most `N²` torus edges of direction `i` are not reductions of cube edges: such
an edge is `{y, y + ē_i}` with `y_i = N - 1`. -/
theorem cubAD_to_card_extra_dir (N : ℕ) [NeZero N] (hN : 2 ≤ N) (i : Fin 3) :
    ((infraEdges N \ (latticeEdges (cubAD_cube N)).image (Sym2.map (cubAD_to_red N))).filter
      fun e ↦ cubAD_torusDir N e = i).card ≤ N ^ 2 := by
  have hY : ((Fintype.piFinset fun _ : Fin 3 ↦ (Finset.univ : Finset (ZMod N))).filter
      fun y ↦ y i = ((N - 1 : ℕ) : ZMod N)).card = N ^ 2 := by
    rw [Fintype.card_filter_piFinset_const_eq_of_mem _ i (Finset.mem_univ _), Finset.card_univ,
      ZMod.card, Fintype.card_fin]
  refine le_trans (Finset.card_le_card ?_)
    ((Finset.card_image_le (f := fun y ↦ s(y, y + infraUnit N i))).trans hY.le)
  intro e he
  obtain ⟨heD, hdir⟩ := Finset.mem_filter.1 he
  obtain ⟨heT, heE⟩ := Finset.mem_sdiff.1 heD
  obtain ⟨⟨y, j⟩, -, rfl⟩ := Finset.mem_image.1 heT
  rw [cubAD_to_torusDir_bond N hN] at hdir
  subst hdir
  refine Finset.mem_image.2 ⟨y, Finset.mem_filter.2
    ⟨Fintype.mem_piFinset.2 fun _ ↦ Finset.mem_univ _, ?_⟩, rfl⟩
  by_contra hne
  apply heE
  have hφ : cubAD_to_red N (fun k ↦ ((y k).val : ℤ)) = y := by
    funext k
    simp [cubAD_to_red]
  have hlt : (y j).val + 1 < N := by
    have h1 := ZMod.val_lt (y j)
    have h2 : (y j).val ≠ N - 1 := fun h ↦ hne (by rw [← h, ZMod.natCast_zmod_val])
    omega
  have hmem : s((fun k ↦ ((y k).val : ℤ)), (fun k ↦ ((y k).val : ℤ)) + unitVec j) ∈
      latticeEdges (cubAD_cube N) := by
    rw [cubAD_mem_latticeEdges]
    refine ⟨_, j, ?_, ?_, rfl⟩
    · rw [cubAD_mem_cube]
      intro k
      exact ⟨by positivity, by exact_mod_cast ZMod.val_lt (y k)⟩
    · rw [cubAD_mem_cube]
      intro k
      simp only [Pi.add_apply, unitVec, Pi.single_apply]
      split_ifs with hk
      · subst hk
        exact ⟨by positivity, by exact_mod_cast hlt⟩
      · rw [add_zero]
        exact ⟨by positivity, by exact_mod_cast ZMod.val_lt (y k)⟩
  exact Finset.mem_image.2 ⟨_, hmem, by rw [Sym2.map_mk, cubAD_to_red_add_unitVec, hφ]⟩

/-- The torus comparison (tex 765-770): for `N ≥ 3` and `t ∈ [0, 1]³`,
`0 ≤ N⁻³ log P_{T_N}(t) - f_N(t) ≤ A(t)/N`. -/
theorem cubAD_torus_bounds (N : ℕ) [NeZero N] (hN : 3 ≤ N) {t : Fin 3 → ℝ}
    (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) :
    0 ≤ Real.log (MvPolynomial.aeval t (cubAD_torusP N)) / (N : ℝ) ^ 3 - cubAD_f N t ∧
      Real.log (MvPolynomial.aeval t (cubAD_torusP N)) / (N : ℝ) ^ 3 - cubAD_f N t ≤
        cubAD_A t / N := by
  have hN2 : 2 ≤ N := by omega
  have ht0 : ∀ i, 0 ≤ t i := fun i ↦ ht.1 i
  set Eimg := (latticeEdges (cubAD_cube N)).image (Sym2.map (cubAD_to_red N)) with hEimg
  set D := infraEdges N \ Eimg with hD
  have hunion : Eimg ∪ D = infraEdges N := Finset.union_sdiff_of_subset (cubAD_to_image_subset N)
  have hdisj : Disjoint Eimg D := Finset.disjoint_sdiff
  set x : Sym2 (InfraSite N) → ℝ := fun e ↦ t (cubAD_torusDir N e) with hx_def
  have hPT : MvPolynomial.aeval t (cubAD_torusP N) =
      MvPolynomial.aeval x (cubAA_P (infraEdges N)) := by
    rw [cubAD_torusP, MvPolynomial.aeval_rename]
    rfl
  have hPN : MvPolynomial.aeval x (cubAA_P Eimg) = MvPolynomial.aeval t (cubAD_P N) :=
    cubAD_to_aeval_P_image N hN2 t
  have hl : ∀ e ∈ Eimg ∪ D, ¬ e.IsDiag := by
    rw [hunion]
    exact fun e he ↦ (infraEdges_valid N hN2 e he).1
  have hx : ∀ e ∈ Eimg ∪ D, 0 ≤ x e ∧ x e ≤ 1 := fun e _ ↦ ⟨ht.1 _, ht.2 _⟩
  obtain ⟨hlow, hupp⟩ := cubAD_aeval_P_union_bounds hdisj hl x hx
  rw [hunion, ← hPT, hPN] at hlow hupp
  have hprod : ∏ e ∈ D, (1 + x e) ≤ ∏ i, (1 + t i) ^ (N ^ 2) := by
    rw [cubAD_prod_dir D (cubAD_torusDir N) t]
    refine Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (by linarith [ht0 i]) _) fun i _ ↦ ?_
    exact pow_le_pow_right₀ (by linarith [ht0 i]) (cubAD_to_card_extra_dir N hN2 i)
  have hP1 := cubAD_one_le_P N ht
  have hpos : 0 < ∏ i, (1 + t i) ^ (N ^ 2) :=
    Finset.prod_pos fun i _ ↦ pow_pos (by linarith [ht0 i]) _
  have hupp' : MvPolynomial.aeval t (cubAD_torusP N) ≤
      MvPolynomial.aeval t (cubAD_P N) * ∏ i, (1 + t i) ^ (N ^ 2) :=
    hupp.trans (mul_le_mul_of_nonneg_left hprod (by linarith))
  have h1 := Real.log_le_log (by linarith) hlow
  have h2 := Real.log_le_log (by linarith) hupp'
  rw [Real.log_mul (by linarith) hpos.ne', Real.log_prod
    (fun i _ ↦ (pow_pos (by linarith [ht0 i]) _).ne')] at h2
  simp only [Real.log_pow] at h2
  rw [← Finset.mul_sum] at h2
  have hN3 : (0 : ℝ) < (N : ℝ) ^ 3 := by positivity
  rw [cubAD_f, ← sub_div]
  refine ⟨div_nonneg (by linarith) hN3.le, ?_⟩
  rw [div_le_iff₀ hN3, show cubAD_A t / N * (N : ℝ) ^ 3 = ((N ^ 2 : ℕ) : ℝ) * cubAD_A t by
    have : (N : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp]
  rw [cubAD_A]
  linarith

/-- The normalised logarithms of the periodic polynomials `P_{T_N}`, `N ≥ 3`, converge to `φ₃`
uniformly on `[0, 1]³` (tex 699-700, 771-772); the sequence is indexed by `N = n + 3`. -/
theorem cubAD_torus_tendstoUniformlyOn :
    TendstoUniformlyOn (fun n : ℕ ↦ fun t : Fin 3 → ℝ ↦
        Real.log (MvPolynomial.aeval t (cubAD_torusP (n + 3))) / ((n + 3 : ℕ) : ℝ) ^ 3)
      cubAD_phi3 atTop (Set.Icc (0 : Fin 3 → ℝ) 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h1 := (tendsto_add_atTop_nat 3).eventually
    (Metric.tendstoUniformlyOn_iff.1 cubAD_tendstoUniformlyOn_f (ε / 2) (half_pos hε))
  have h2' : Tendsto (fun n : ℕ ↦ 3 * Real.log 2 / ((n + 3 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (3 * Real.log 2)).comp (tendsto_add_atTop_nat 3)
  have h2 : ∀ᶠ n : ℕ in atTop, 3 * Real.log 2 / ((n + 3 : ℕ) : ℝ) < ε / 2 :=
    h2'.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [h1, h2] with n hn hn2 t ht
  obtain ⟨b1, b2⟩ := cubAD_torus_bounds (n + 3) (by omega) ht
  have hA : cubAD_A t / ((n + 3 : ℕ) : ℝ) ≤ 3 * Real.log 2 / ((n + 3 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right (cubAD_A_le ht) (by positivity)
  have h3 := hn t ht
  rw [Real.dist_eq, abs_lt] at h3 ⊢
  constructor <;> linarith

end

end Ising3D
