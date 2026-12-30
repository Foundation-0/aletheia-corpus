module

public import AbcConjecture.Foundations.Tiling.ClosedArrays
import AbcConjecture.Foundations.Tiling.ClosingSums.Approximation

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling
variable {V : Type} {Zi Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Zi v)] [∀ v, Fintype (Wo v)]

private theorem isCompact_cut (C : LiouvilleClass) (L : List (Placed E2)) (δ : ℝ) :
    IsCompact {G ∈ C.K | ∀ l ∈ L, G.val l ≤ C.F.val l + δ} := by
  refine (C.closed.inter ?_).isCompact
  change IsClosed {G : Flat | ∀ l ∈ L, G.val l ≤ C.F.val l + δ}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_le (Flat.continuous_val l) continuous_const

omit [DecidableEq V] in
private theorem radius_pos (y : V → E2) : 0 < 1 + ∑ u, ‖y u‖ := by positivity

private theorem norm_scaled_le (y : V → E2) (m : ℕ) (s : Free V m) :
    ‖(((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖))⁻¹ • ClosingSums.freePlace y m s‖ ≤ 1 := by
  have hρ := radius_pos y
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_one₀ (by positivity)]
  exact (norm_slotPlace_le y s.1).trans (by gcongr; linarith)

private theorem moduli_le {M B φ D n₁ ν C σ γ a κ : ℝ} (hM : 0 < M) (hMB : M ≤ B) (hφ : φ * M ≤ D * B) (hφ0 : 0 ≤ φ)
    (hn : 0 ≤ n₁) (hν : 1 ≤ ν) (hσ : 0 ≤ σ) (hγ : a + γ = (1 - κ) * σ) (hm : |C| * D * n₁ + σ ≤ γ * M) :
    ν * B * a + C * (φ * (ν * n₁)) + σ ≤ (1 - κ) * (ν * B) * σ := by
  have hν0 : 0 ≤ ν := zero_le_one.trans hν
  have hB : 0 ≤ B := hM.le.trans hMB
  have h1 : C * (φ * (ν * n₁)) ≤ |C| * (φ * (ν * n₁)) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right hφ (by positivity : 0 ≤ |C| * (ν * n₁))
  have h3 := mul_le_mul_of_nonneg_right (hMB.trans (le_mul_of_one_le_left hB hν)) hσ
  have h4 := mul_le_mul_of_nonneg_left hm (mul_nonneg hν0 hB)
  have h5 : |C| * (φ * (ν * n₁)) + σ ≤ ν * B * γ := le_of_mul_le_mul_right (by linarith) hM
  rw [mul_right_comm (1 - κ), ← hγ]
  linarith

private theorem not_liouville {A f gap ε e e' : ℝ} (hA : 0 < A) (hε : 0 < ε) (hgap : 8 * ε ≤ gap) (hf : gap ≤ f)
    (he : e ≤ ε * A) (he' : e' ≤ ε * A) : ¬A * (f - 2 * ε) - e ≤ max (A * (f - gap + ε) + e') 0 := by
  have h1 := mul_le_mul_of_nonneg_left hgap hA.le
  have h2 := mul_le_mul_of_nonneg_left hf hA.le
  have h3 := mul_pos hA hε
  rw [not_le, max_lt_iff]
  constructor <;> linarith

theorem liouville_thick_oriented (C : LiouvilleClass) [Nonempty V] {T : (∀ v, Zi v × Wo v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (y : V → E2) {ord : V → ℕ} {h : ℝ} (hh : HasSequentialSubprobabilityBound T ord h) {η₀ c : ℝ} (hη₀ : 0 < η₀)
    (hth : Thick T y (C.F.val (at' T y) - η₀) c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (U : ℕ → (∀ v, Zi v × Wo v) → ℚ) (b : ℕ → ℕ) {η κ : ℝ}
    (hU : ∀ ℓ ∈ S, Integral (U ℓ) ∧ (∀ x, ∃ n : ℤ, T x - U ℓ x = ℓ ^ b ℓ * n) ∧
      (U ℓ ≠ 0 → C.F.val (at' (U ℓ) y) ≤ C.F.val (at' T y) - η))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.V1 y * Real.log 4 < κ * η) :
    (1 - κ) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ ≤ h + Real.log R := by
  have hσ : 0 ≤ ∑ ℓ ∈ S, b ℓ * Real.log ℓ :=
    sum_nonneg fun ℓ _ => mul_nonneg (b ℓ).cast_nonneg (Real.log_natCast_nonneg ℓ)
  by_cases hall : ∀ ℓ ∈ S, U ℓ = 0
  · have := ClosingSums.sum_le_of_dvd hT h0 hh hS fun ℓ hℓ x => by simpa [hall ℓ hℓ] using (hU ℓ hℓ).2.1 x
    linarith [mul_nonneg hκ.1.le hσ, Real.log_natCast_nonneg R]
  by_contra hcon
  have hg : 0 ≤ Flat.V1 y * Real.log 4 := mul_nonneg (V1_nonneg y) (Real.log_nonneg (by norm_num))
  have hη0 : 0 < η := (mul_pos_iff_of_pos_left hκ.1).1 (hg.trans_lt hη)
  have hf : κ * η - Flat.V1 y * Real.log 4 ≤ C.F.val (at' T y) := by
    obtain ⟨ℓ, hℓ, hne⟩ := by simpa only [not_forall] using hall
    linarith [(hU ℓ hℓ).2.2 hne, C.F.nonneg (at' (U ℓ) y), mul_le_of_le_one_left hη0.le hκ.2.le]
  obtain ⟨ε, hε, hεη, hgap⟩ : ∃ ε > 0, ε ≤ η₀ ∧ 8 * ε ≤ κ * η - Flat.V1 y * Real.log 4 :=
    ⟨min η₀ ((κ * η - Flat.V1 y * Real.log 4) / 8), lt_min hη₀ (by linarith), min_le_left _ _,
      by linarith [min_le_right η₀ ((κ * η - Flat.V1 y * Real.log 4) / 8)]⟩
  obtain ⟨L, δ, hL, hδ, hiso⟩ := C.isolate (at' T y) hε
  have hρ := radius_pos y
  have hn₁ := ClosingSums.one_le_tileNats (Zi := Zi) (Wo := Wo)
  have hd : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  obtain ⟨C₀, hC⟩ := C.liouville L δ (ε / (Fintype.card V ^ 2 * (1 + ∑ u, ‖y u‖) * ClosingSums.tileNats Zi Wo)) hL hδ
    (by positivity)
  have hγ := sub_pos.2 (not_le.1 hcon)
  obtain ⟨m, hm⟩ := exists_nat_ge ((|C₀| * Fintype.card V ^ 2 * ClosingSums.tileNats Zi Wo + ∑ ℓ ∈ S, b ℓ * Real.log ℓ) /
    ((1 - κ) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ - (h + Real.log R)))
  rw [div_le_iff₀' hγ] at hm
  obtain ⟨r, ν₀, hν₀, hcov⟩ := ClosingSums.exists_cover h0 y hR hc (isCompact_cut C L δ) (s := C.F.val (at' T y) - 2 * ε)
    (fun G hG => hth G (by linarith [hiso G hG.1 hG.2])) (fun G hG => by linarith [hiso G hG.1 hG.2]) m
  obtain ⟨ν, hdvd, hν, hr, hlog⟩ := ClosingSums.exists_lanes (Flat.V1 (ClosingSums.freePlace y m)) hε hν₀ r
  obtain ⟨a, ha, hval⟩ := hcov ν hdvd
  obtain ⟨i₀, -⟩ := hval C.F ⟨C.mem, fun _ _ => le_add_of_nonneg_right hδ.le⟩
  have hM : (0 : ℝ) < m + 1 := by positivity
  have hMB : (m + 1 : ℝ) ≤ (m + 1) ^ Fintype.card V := le_self_pow₀ (by simp) Fintype.card_ne_zero
  have hν1 : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have hφ : (Fintype.card (Free V m) : ℝ) * (m + 1) ≤ Fintype.card V ^ 2 * (m + 1) ^ Fintype.card V := by
    exact_mod_cast card_free_le (V := V) m
  have hφ1 : (1 : ℝ) ≤ Fintype.card (Free V m) := by exact_mod_cast Fintype.card_pos
  set t : ℝ := ((m + 1) * (1 + ∑ u, ‖y u‖))⁻¹ with ht
  have ht0 : 0 < t := by positivity
  obtain ⟨H, happ⟩ := ClosingSums.approximable_closings (C.homog _ C.mem) hT h0 y hh hR hS hU hη0.le ⟨hκ.1.le, hκ.2.le⟩
    (fun i => (ha i).1) ht0.le hlog (moduli_le (C := C₀) hM hMB hφ (by positivity) (by positivity) hν1 hσ
      (add_sub_cancel _ _) (hm.trans (mul_le_mul_of_nonneg_left (by linarith) hγ.le)))
  have key := hC _ _ (t * ν * (m + 1) ^ Fintype.card V * (C.F.val (at' T y) - 2 * ε)) _ _ S
    (Integral.integral_directSum fun i => by obtain ⟨u, θ, hθ, he⟩ := (ha i).1; exact he ▸ integral_closed hT hθ)
    ((IsIntegerRestriction.intRestriction_directSum a i₀).res.ne_zero (ha i₀).2) (norm_scaled_le y m)
    (one_le_mul_of_one_le_of_one_le hφ1 (one_le_mul_of_one_le_of_one_le hν1 hn₁)) (ClosingSums.natsLe_directSum a hr _) hS
    (fun G hG hGL => by
      obtain ⟨i, hi⟩ := hval G ⟨hG, hGL⟩
      refine le_trans ?_ (C.homog G hG (at' (tensorDirectSum a) (ClosingSums.freePlace y m)) t ht0.le).ge
      rw [mul_assoc, mul_assoc, ← mul_assoc (ν : ℝ)]
      exact mul_le_mul_of_nonneg_left (hi.trans (G.val_le_val_directSum a _ i)) ht0.le) happ
  refine not_liouville (A := t * ν * (m + 1) ^ Fintype.card V) (by positivity) hε hgap hf ?_
    (e' := t * (Flat.V1 (ClosingSums.freePlace y m) * Real.log (Fintype.card (Fin r)))) ?_ (key.trans_eq (by congr 1; ring))
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ht]
    have := mul_le_mul_of_nonneg_right hφ (by positivity : 0 ≤ ε * ν * ClosingSums.tileNats Zi Wo / (m + 1))
    refine le_trans (le_of_eq ?_) (this.trans_eq ?_) <;> field_simp
  · have h1 : Real.log (Fintype.card (Fin r)) ≤ Real.log (ν + 1) := by
      rw [Fintype.card_fin]
      exact Real.log_le_log (by exact_mod_cast i₀.pos) (by exact_mod_cast hr.trans ν.le_succ)
    have h2 := (mul_le_mul_of_nonneg_left h1 (V1_nonneg _)).trans (hlog ν le_rfl)
    have h3 := le_mul_of_one_le_right (by positivity : 0 ≤ ε * ν) (le_trans (by simp) hMB)
    exact (mul_le_mul_of_nonneg_left (h2.trans h3) ht0.le).trans_eq (by ring)

end AbcFoundations.Tiling
