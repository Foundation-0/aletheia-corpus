import Ising.Shared.HighField.Virial.MayerGas

/-!
# The Mayer bridge, steps B and C: logarithm and Möbius inversion

* Step B.  By step A and the exponential formula (`blockEq_exp_formula`) the restricted gas
  polynomial of `T' ⊆ T` in the neighbourhood of `T` is `exp` of the connected series rescaled by
  `a`, hence `[zⁿ] log Ξ_{T'} = aⁿ C_n(T')/n!` (`blockEq_mayer_coeff_subGasLog`), where
  `C_n(T') = Σ_{x ∈ T'ⁿ} φ(x)` and `φ(x) = Σ_{H connected} Π_{ij ∈ E(H)} f(x_i, x_j)`
  (`blockEq_mayer_connWeight`).
* Step C.  The bulk cluster weight is the Möbius transform of `T' ↦ log Ξ_{T'}` over `T' ⊆ T`;
  for a fixed position vector `x ∈ Tⁿ` the signs `(-1)^{|T \ T'|}` over
  `image x ⊆ T' ⊆ T` add up to `1` if `image x = T` and to `0` otherwise, so
  `[zⁿ] w(T) = (aⁿ/n!) Σ_{x ∈ Tⁿ, image x = T} φ(x)` (`blockEq_mayer_coeff_bulkWeight`).
-/

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

open Classical

/-- `φ(x) = Σ_{H connected on [n]} Π_{ij ∈ E(H)} f(x_i, x_j)`: the connected weight of a
position vector on the cubic lattice. -/
def blockEq_mayer_connWeight (β : ℝ) {n : ℕ} (x : Fin n → Site) : ℝ :=
  ∑ H ∈ blockRed_connGraphs n, blockRed_weight blockRed_cubicGraph β H x

/-- The connected sum over positions in `T` is the sum of the connected weights. -/
theorem blockEq_mayer_ursellSum_eq (β : ℝ) (T : Finset Site) (n : ℕ) :
    blockEq_ursellSum (blockRed_mayerF blockRed_cubicGraph β) T n =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ T), blockEq_mayer_connWeight β x :=
  rfl

/-- There is no connected graph on the empty label set. -/
theorem blockEq_mayer_connGraphs_zero : blockRed_connGraphs 0 = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun H _ h ↦ ?_
  obtain ⟨v⟩ := h.nonempty
  exact v.elim0

/-- The connected sum with no labels vanishes. -/
theorem blockEq_mayer_ursellSum_zero {V : Type*} (f : V → V → ℝ) (T : Finset V) :
    blockEq_ursellSum f T 0 = 0 := by
  simp [blockEq_ursellSum, blockEq_mayer_connGraphs_zero]

/-- The Mayer bond is symmetric. -/
theorem blockEq_mayer_mayerF_symm {V : Type*} (G : SimpleGraph V) (β : ℝ) (x y : V) :
    blockRed_mayerF G β x y = blockRed_mayerF G β y x := by
  unfold blockRed_mayerF
  by_cases h : x = y
  · subst h
    rfl
  · simp only [h, Ne.symm h, ↓reduceIte, SimpleGraph.adj_comm]

/-- `log (exp c) = c` for a real power series `c` without constant term. -/
theorem blockEq_mayer_log_subst_exp_subst_sub_one {c : ℝ⟦X⟧}
    (hc : PowerSeries.constantCoeff c = 0) :
    (PowerSeries.log ℝ).subst ((PowerSeries.exp ℝ).subst c - 1) = c := by
  have h1 : PowerSeries.HasSubst c := PowerSeries.HasSubst.of_constantCoeff_zero' hc
  have h2 : (PowerSeries.exp ℝ).subst c - 1 = (PowerSeries.exp ℝ - 1).subst c := by
    rw [← PowerSeries.coe_substAlgHom h1, map_sub, map_one]
  rw [h2, ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one h1,
    PowerSeries.subst_log_exp_sub_one, PowerSeries.subst_X h1]

/-- **Step B.** For `T' ⊆ T` the logarithm of the restricted gas polynomial in the neighbourhood
of `T` is the rescaled connected series: `[zⁿ] log Ξ_{T'} = aⁿ C_n(T')/n!`. -/
theorem blockEq_mayer_coeff_subGasLog (K : ℝ) {T T' : Finset Site} (hT : T' ⊆ T) (n : ℕ) :
    PowerSeries.coeff n (subGasLog (nbhd T) K T') =
      blockRed_act K ^ n *
        (blockEq_ursellSum (blockRed_mayerF blockRed_cubicGraph (blockRed_beta K)) T' n /
          n.factorial) := by
  set f := blockRed_mayerF blockRed_cubicGraph (blockRed_beta K) with hf
  set U : ℝ⟦X⟧ := PowerSeries.mk fun n ↦ blockEq_ursellSum f T' n / n.factorial with hU
  have hU0 : PowerSeries.constantCoeff U = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hU, PowerSeries.coeff_mk,
      blockEq_mayer_ursellSum_zero, zero_div]
  have hexp : PowerSeries.mk (fun n ↦ blockEq_gasSum f T' n / n.factorial) =
      (PowerSeries.exp ℝ).subst U :=
    blockEq_exp_formula f (blockEq_mayer_mayerF_symm _ _) T'
  have hgas0 : blockEq_gasSum f T' 0 / (Nat.factorial 0 : ℝ) = 1 := by
    have h := blockEq_mayer_coeff_subGasPoly K hT 0
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_subGasPoly, pow_zero,
      one_mul] at h
    exact h.symm
  have hq : PowerSeries.constantCoeff ((PowerSeries.exp ℝ).subst U - 1 : ℝ⟦X⟧) = 0 := by
    rw [← hexp, map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_mk, hgas0, sub_self]
  have hpoly : ((subGasPoly (nbhd T) K T' : ℝ[X]) : ℝ⟦X⟧) - 1 =
      PowerSeries.rescale (blockRed_act K)
        (PowerSeries.map (RingHom.id ℝ) ((PowerSeries.exp ℝ).subst U - 1 : ℝ⟦X⟧)) := by
    rw [← hexp]
    ext k
    rw [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_map, map_sub, RingHom.id_apply,
      PowerSeries.coeff_mk, blockEq_mayer_coeff_subGasPoly K hT, PowerSeries.coeff_one, mul_sub]
    congr 1
    split_ifs with hk
    · subst hk
      simp
    · simp
  rw [subGasLog, hpoly, coeff_log_subst_rescale_map (RingHom.id ℝ) _ _ hq n,
    blockEq_mayer_log_subst_exp_subst_sub_one hU0, hU, PowerSeries.coeff_mk, RingHom.id_apply]

/-- The alternating sum `Σ_{A ⊆ H ⊆ G} (-1)^{|G \ H|}` is `1` if `A = G` and `0` otherwise. -/
theorem blockEq_mayer_sum_Icc_neg_one_pow {α : Type*} [DecidableEq α] {A G : Finset α}
    (hA : A ⊆ G) :
    ∑ H ∈ Finset.Icc A G, (-1 : ℝ) ^ (G \ H).card = if A = G then 1 else 0 := by
  have h1 : ∀ H ∈ Finset.Icc A G, (-1 : ℝ) ^ (G \ H).card =
      (-1 : ℝ) ^ (G \ A).card * (-1 : ℝ) ^ (H \ A).card := by
    intro H hH
    obtain ⟨hAH, hHG⟩ := Finset.mem_Icc.1 hH
    have hc : (G \ A).card = (G \ H).card + (H \ A).card := by
      rw [Finset.card_sdiff_of_subset hA, Finset.card_sdiff_of_subset hHG,
        Finset.card_sdiff_of_subset hAH]
      have := Finset.card_le_card hAH
      have := Finset.card_le_card hHG
      omega
    rw [hc, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  have h3 : ∑ H ∈ Finset.Icc A G, (-1 : ℝ) ^ (H \ A).card = if A = G then 1 else 0 := by
    have h2 := congrArg (Rat.cast : ℚ → ℝ) (sum_Icc_neg_one_pow_card_sdiff hA)
    rw [apply_ite (Rat.cast : ℚ → ℝ)] at h2
    push_cast at h2
    exact h2
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, h3]
  split_ifs with h
  · subst h
    simp
  · simp

/-- **Step C.** The coefficient of `zⁿ` in the bulk cluster weight of `T` is `aⁿ/n!` times the
sum of the connected weights of the position vectors in `Tⁿ` whose image is exactly `T`. -/
theorem blockEq_mayer_coeff_bulkWeight (K : ℝ) (T : Finset Site) (n : ℕ) :
    PowerSeries.coeff n (bulkWeight K T) =
      blockRed_act K ^ n / n.factorial *
        ∑ x ∈ (Fintype.piFinset fun _ : Fin n ↦ T).filter (fun x ↦ Finset.univ.image x = T),
          blockEq_mayer_connWeight (blockRed_beta K) x := by
  have h1 : ∀ T' ∈ T.powerset,
      PowerSeries.coeff n ((-1 : ℚ) ^ (T \ T').card • subGasLog (nbhd T) K T') =
        blockRed_act K ^ n / n.factorial *
          ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ T'),
            (-1 : ℝ) ^ (T \ T').card * blockEq_mayer_connWeight (blockRed_beta K) x := by
    intro T' hT'
    rw [map_rat_smul, blockEq_mayer_coeff_subGasLog K (Finset.mem_powerset.1 hT'),
      blockEq_mayer_ursellSum_eq, ← Finset.mul_sum, Rat.smul_def]
    push_cast
    ring
  rw [bulkWeight, gasClusterWeight, map_sum, Finset.sum_congr rfl h1, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm' (t' := Fintype.piFinset fun _ : Fin n ↦ T)
    (s' := fun x ↦ Finset.Icc (Finset.univ.image x) T) (fun T' x ↦ by
      simp only [Finset.mem_powerset, Finset.mem_Icc, Fintype.mem_piFinset]
      constructor
      · rintro ⟨hT', hx⟩
        refine ⟨⟨fun p hp ↦ ?_, hT'⟩, fun i ↦ hT' (hx i)⟩
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp
        exact hx k
      · rintro ⟨⟨hx, hT'⟩, -⟩
        exact ⟨hT', fun i ↦ hx (Finset.mem_image_of_mem x (Finset.mem_univ i))⟩)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hsub : Finset.univ.image x ⊆ T := fun p hp ↦ by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp
    exact Fintype.mem_piFinset.1 hx k
  rw [← Finset.sum_mul, blockEq_mayer_sum_Icc_neg_one_pow hsub, ite_mul, one_mul, zero_mul]

end

end Ising3D
