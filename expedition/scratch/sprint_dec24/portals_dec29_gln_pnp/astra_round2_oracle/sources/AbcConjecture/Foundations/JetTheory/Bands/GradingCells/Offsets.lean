module

public import AbcConjecture.Foundations.JetTheory.Bands.GradingCells.LatticeComparison

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
open HarderNarasimhan
variable {K : Type} [Field K] {M N : FiniteLengthSystem.{0} K}

theorem IsCellular.exists_degen {V V' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {e : HarderNarasimhan.Cells M} (he : IsCellular V V' κ θ R e)
    (hκ : κ ≠ 0) (d : FiniteLengthSystem.Degen M N) (hd : Fil.Opp (d.fil V) (d.fil V')) :
    ∃ e' : HarderNarasimhan.Cells N, IsCellular (d.fil V) (d.fil V') κ θ R e' ∧ e'.z = d.fil e.z ∧ e'.z' = d.fil e.z' := by
  obtain ⟨e', he'⟩ := exists_isCellular hd hκ θ R
  have hz : e'.z = d.fil e.z := by
    rw [he'.z, he.z]
    exact (mapVal_intPart _ _ _ R κ θ V).symm
  obtain ⟨keeps, prod, -⟩ := degen_keeps d hd he.kept.2
  refine ⟨e', he', hz, he'.eq_z' (box_eq_zero_of_ip_le ?_ ?_) keeps⟩
  · rw [hz, degen_nrm, degen_nrm, (opp_nrm e.opp).1]
  · rw [hz, degen_nrm, ← (opp_nrm e.opp).2.1]
    exact (Fil.inner_mapVal_of_steps _ _ _ (by rw [coneInner_comm, coneInner_comm V]; exact prod.le) (he.step_cases hκ)).le

theorem gr_inf_piece {e : HarderNarasimhan.Cells M} {e' : HarderNarasimhan.Cells N} (d : FiniteLengthSystem.Degen M N) (hR : e'.R = e.R) (hz : e'.z = d.fil e.z)
    (hz' : e'.z' = d.fil e.z') {S : M.Sub Unit} (hS : Fil.KeepsSub e.z e.z' S)
    (hS' : Fil.KeepsSub e'.z e'.z' (d.gr Unit S)) {m : ℤ} (hm : m ∈ rng e') :
    d.gr Unit S ⊓ piece e' m = d.gr Unit (S ⊓ piece e m) := by
  have le : ∀ m, d.gr Unit (S ⊓ piece e m) ≤ d.gr Unit S ⊓ piece e' m := fun m => by
    rw [piece, piece, hz, hz']
    exact ((d.gr Unit).monotone.map_inf_le _ _).trans (inf_le_inf_left _ ((d.gr Unit).monotone.map_inf_le _ _))
  have sum : ∑ m ∈ rng e', val (d.gr Unit (S ⊓ piece e m)) = ∑ m ∈ rng e', val (d.gr Unit S ⊓ piece e' m) := by
    rw [← val_eq_sum_piece hS', rng, hR]
    simp only [FiniteLengthSystem.val_eq_length, d.lengthGr]
    exact (val_eq_sum_piece hS).symm
  exact (ValLat.eq_of_le_of_val_le (le m)
    ((Finset.sum_eq_sum_iff_of_le fun m _ => ValLat.val_mono (le m)).1 sum m hm).ge).symm

theorem sum_inner_eq_of_perm_on_pieces {ι : Type} [Fintype ι] {e : HarderNarasimhan.Cells M} {x y : ι → M.F} {z : M.F}
    (hx : ∀ i, Fil.Keeps e.z e.z' (x i)) (hy : ∀ i, Fil.Keeps e.z e.z' (y i)) (hz : Fil.Keeps e.z e.z' z)
    {σ : ℤ → ι → ι} (hσ : ∀ m, Function.Bijective (σ m))
    (h : ∀ i, ∀ m ∈ rng e, ∀ t, (x i).step t ⊓ piece e m = (y (σ m i)).step t ⊓ piece e m) :
    ∑ i, ip (x i) z = ∑ i, ip (y i) z := by
  rw [Finset.sum_congr rfl fun i _ => Fil.inner_eq_integral_steps₂ (x i) z,
    Finset.sum_congr rfl fun i _ => Fil.inner_eq_integral_steps₂ (y i) z,
    ← integral_finsetSum _ fun i _ => Fil.integrable_layer _ z,
    ← integral_finsetSum _ fun i _ => Fil.integrable_layer _ z]
  congr 1
  ext t
  simp only [Finset.sum_sub_distrib, inner_indicator_eq_sum_piece (hx _ t) hz, inner_indicator_eq_sum_piece (hy _ t) hz]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [h _ m hm]
  exact (hσ m).sum_comp fun i => ip (Fil.ind ((y i).step t ⊓ piece e m)) z

private theorem exists_perm {J : ℕ} (hJ : 0 < J) (m : ℤ) : ∃ σ : Fin J → Fin J, Function.Bijective σ ∧
    ∀ i : Fin J, Int.fract ((((i : ℕ) : ℝ) - m) / J) = ((σ i : ℕ) : ℝ) / J := by
  have hJ' : (0 : ℤ) < J := Nat.cast_pos.2 hJ
  have nonneg : ∀ k : ℤ, 0 ≤ k % J := fun k => Int.emod_nonneg k hJ'.ne'
  refine ⟨fun i => ⟨(((i : ℕ) - m) % J).toNat, (Int.toNat_lt (nonneg _)).2 (Int.emod_lt_of_pos _ hJ')⟩,
    Finite.injective_iff_bijective.1 fun i i' h => Fin.ext ?_, fun i => ?_⟩
  · have e : (((i : ℕ) : ℤ) - m) % J = ((i' : ℕ) - m) % J := by
      have := congrArg (fun k : Fin J => ((k : ℕ) : ℤ)) h
      simpa only [Int.toNat_of_nonneg (nonneg _)] using this
    have e' := Int.ModEq.add_right m e
    rw [sub_add_cancel, sub_add_cancel] at e'
    exact Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.1 e') i.2 i'.2
  · rw [← Int.cast_natCast (R := ℝ) (Int.toNat _), Int.toNat_of_nonneg (nonneg _),
      ← Int.fract_div_intCast_eq_div_intCast_mod]
    push_cast
    rfl

variable [Infinite K] {p : ℕ} [Fact p.Prime] {Λ : Lev K} {α α' β β' : M.F}
theorem exists_offset_inner_gradedFiber_le (hM : M.mass = 1) (H : Comm₂ α α' β β') (hβ : Fil.Opp β' β) (ξ : CurveFiltration Λ M)
    (hξ : ∀ t, Fil.Keeps (α ⊞₂ β) (α' ⊞₂ β') (ξ.fib t)) (s : OnePoint K) (d : FiniteLengthSystem.Degen M N)
    (hd : Fil.Opp (d.fil (α ⊞₂ β)) (d.fil (α' ⊞₂ β'))) (z : N.F)
    (hz : Fil.Keeps (d.fil (α ⊞₂ β)) (d.fil (α' ⊞₂ β')) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ ϱ₀ : ℕ, ∀ ϱ ≥ ϱ₀, ∀ j, ∃ θ ∈ Set.Ico (0 : ℝ) 1,
      ip (d.fil (ξ.curveFiltrationGradedFiber j s (cell₃ p hβ j θ ϱ))) z - ε ≤ ip (d.fil (ξ.curveFiltrationGradedFiber j s (cell₃ p H.opp₁ j θ ϱ))) z := by
  have hn := nrm_nonneg z
  obtain ⟨ϱ₀, J, hJ, main⟩ := exists_near_isMix (p := p) hM H hβ ξ hξ s (show 0 < ε / (nrm z + 1) by positivity)
  refine ⟨ϱ₀, fun ϱ hϱ j => ?_⟩
  obtain ⟨e, c, κ, R, hκ, he, hc, near⟩ := main ϱ hϱ j
  obtain ⟨e', he', ez, ez'⟩ := he.exists_degen hκ d hd
  have hξ' : ∀ t, Fil.Keeps e.z e.z' (ξ.fib t) := fun t => he.keeps (hξ t)
  have kc := fun i => ξ.keeps_gradedFiber_of_keeps j s (c i) e.opp hξ' (hc i).keeps.1 (hc i).keeps.2
  have ka := fun θ => ξ.keeps_gradedFiber_of_keeps j s (cell₃ p H.opp₁ j θ ϱ) e.opp hξ' (H.keeps_cells_of_isCellular_box he j θ ϱ).1
    (H.keeps_cells_of_isCellular_box he j θ ϱ).2
  have down : ∀ {x : M.F}, Fil.Keeps e.z e.z' x → Fil.Keeps e'.z e'.z' (d.fil x) := fun hx => by
    have opp := e'.opp
    rw [ez, ez'] at opp ⊢
    exact (degen_keeps d opp hx).1
  choose σ hσ fract using exists_perm hJ
  have perm : ∑ i, ip (d.fil (ξ.curveFiltrationGradedFiber j s (c i))) z =
      ∑ i : Fin J, ip (d.fil (ξ.curveFiltrationGradedFiber j s (cell₃ p H.opp₁ j ((i : ℕ) / J) ϱ))) z := by
    refine sum_inner_eq_of_perm_on_pieces (fun i => down (kc i)) (fun i => down (ka _)) (he'.keeps hz) hσ fun i m hm t => ?_
    have hR := he'.range.trans he.range.symm
    refine (gr_inf_piece d hR ez ez' (kc i t) (down (kc i) t) hm).trans
      (Eq.trans ?_ (gr_inf_piece d hR ez ez' (ka _ t) (down (ka _) t) hm).symm)
    rw [gradedFiber_step_inf_piece_eq j s ξ hξ' (hc i).keeps (H.keeps_cells_of_isCellular_box he j _ ϱ) ((hc i).eq m), fract]
  have term : ∀ i : Fin J, ip (d.fil (ξ.curveFiltrationGradedFiber j s (cell₃ p hβ j ((i : ℕ) / J) ϱ))) z - ip (d.fil (ξ.curveFiltrationGradedFiber j s (c i))) z ≤
      nrm z * dist (ξ.curveFiltrationGradedFiber j s (c i)) (ξ.curveFiltrationGradedFiber j s (cell₃ p hβ j ((i : ℕ) / J) ϱ)) := fun i => by
    rw [coneInner_comm _ z, coneInner_comm _ z, dist_comm]
    refine (product_sub_product_le _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hn)
    simpa using (degen_lip d).dist_le_mul _ _
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => term i
  rw [Finset.sum_sub_distrib, perm, ← Finset.mul_sum] at sum
  have small : nrm z * (J * (ε / (nrm z + 1))) ≤ J * ε := by
    rw [mul_left_comm, ← mul_div_assoc]
    gcongr
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
    (f := fun i : Fin J => ip (d.fil (ξ.curveFiltrationGradedFiber j s (cell₃ p hβ j ((i : ℕ) / J) ϱ))) z - ε)
    (g := fun i : Fin J => ip (d.fil (ξ.curveFiltrationGradedFiber j s (cell₃ p H.opp₁ j ((i : ℕ) / J) ϱ))) z) (by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left near hn])
  exact ⟨_, ⟨by positivity, (div_lt_one (Nat.cast_pos.2 hJ)).2 (Nat.cast_lt.2 i.2)⟩, hi⟩

end AbcFoundations.JetTheory
