import ZilberPink.SiegelEffective.PeriodMatrixEstimates.BlockDecomposition
import ZilberPink.SiegelEffective.PeriodMatrixEstimates.IndependentVectorFields
import ZilberPink.Siegel.GaloisAction.Basic

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.P
open SiegelZilberPink Matrix Complex
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace UpperTriangleIndex sym upperTriangleCoords HS)
open SymmetricMatrixEstimates

theorem thetaQuotientEstimateOfInputs_holds : ThetaQuotientEstimateOfInputs := fun mom tm es g M hM => by
  obtain ⟨Λ₁, Λ₂⟩ := half hM
  have N := (nn_real g).2
  have Λ₃ : (((M / 2 : ℕ) : ℝ))⁻¹ ≤ (nn g : ℝ) ^ (-16 : ℤ) := by
    rw [_root_.zpow_neg, zpow_ofNat]
    exact inv_anti₀ (by positivity) (by exact_mod_cast Λ₂)
  have Λ₄ : (nn g : ℝ) ^ (-16 : ℤ) ≤ 1 / 2 := (zpow_le_zpow_right₀ (by linarith) (show -16 ≤ -1 by norm_num)).trans (by
    rw [_root_.zpow_neg_one, one_div]
    exact inv_anti₀ two_pos (by linarith))
  have ke : ∀ (i i' : Option (Fin g)) j, (0 : ℝ) ≤ (ee i + ee i') j ∧ ((ee i + ee i') j : ℝ) ≤ 2 := fun i i' j => by
    have : ∀ i : Option (Fin g), 0 ≤ ee i j ∧ ee i j ≤ 1 := fun i => by
      cases i
      exacts [⟨le_rfl, zero_le_one⟩, by rw [ee, Option.elim, Pi.single_apply]; split_ifs <;> omega]
    have a := this i
    have b := this i'
    rw [Pi.add_apply]
    exact ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩
  have ne : ∀ v ∈ SiegelReducedSet g, ∀ i j c, WeightedThetaHalfLevel M (ee i + ee j) c 1 v ≠ 0 := fun v hv i j c z => by
    have a := (es g _ (fun l => (ee i + ee j) l - (c (.inr l) % 2 : ℕ) / M) (fun l => (c (.inl l) % 2 : ℕ) / M) [] Λ₁
      (fun l => by
        have : ((c (.inr l) % 2 : ℕ) : ℝ) / M ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.2 (by
          have := (Nat.two_pow_pos _).trans_le Λ₁
          omega)) M.cast_nonneg
        have : 0 ≤ ((c (.inr l) % 2 : ℕ) : ℝ) / M := by positivity
        exact abs_le.2 ⟨by linarith [ke i j l], by linarith [ke i j l]⟩) (by simp) v hv).2.1
    simp only [if_true, List.map_nil, List.prod_nil, one_div] at a
    rw [show sm _ _ _ (fun _ => 1) v = 0 from z, zero_div, zero_sub, norm_neg, norm_one] at a
    linarith
  obtain ⟨L, hL⟩ : ∃ L : (Fin g → ℤ) → SymmetricCoordinateSpace g → ℂ, ∀ k v,
    ex ((fun j => (k j : ℂ)) ⬝ᵥ sym v *ᵥ (fun j => (k j : ℂ)) / 2) = L k v := ⟨_, fun _ _ => rfl⟩
  have L0 : ∀ k v, L k v ≠ 0 := fun k v => hL k v ▸ ThetaGaloisAction.ex_ne _
  have e : ∀ i i' (l : List (Fin g)), l.length ≤ 2 → Tm (fun v => (nn g : ℝ) ^ (-16 : ℤ) * (l.map fun j =>
      (yy v j j ^ 2)⁻¹).prod) fun v => WeightedThetaHalfLevel M (ee i + ee i') 0 (fun u => (l.map fun j => u j - (ee i + ee i') j).prod) v /
        L (ee i + ee i') v - if l = [] then 1 else 0 := fun i i' l hl => by
    have a := es g _ (fun j => (ee i + ee i') j) 0 l Λ₁ (fun j => abs_le.2 ⟨by linarith [ke i i' j], by
      linarith [ke i i' j]⟩) hl
    generalize ee i + ee i' = k at a
    refine congr tm (mono tm a fun v _ => ?_) fun v _ => by simp [WeightedThetaHalfLevel, ← hL, Pi.zero_def]
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right Λ₃ (List.prod_nonneg fun x hx => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      positivity)
  have e₀ := fun i i' => ((tm g _ 0 _ 0).2.2.1 (e i i' [] (by simp))).2.2.2 fun _ _ => (mul_one _).trans_le Λ₄
  simp only [if_true, add_sub_cancel, List.map_nil, List.prod_nil, mul_one] at e₀
  have lgs : ∀ i i', Tm (fun _ => 4 * (nn g : ℝ) ^ (-16 : ℤ)) (lg M (ee i + ee i')) := fun i i' =>
    congr tm (mono tm (mul tm (e₀ i i').2 (const tm (2 * Real.pi * I)⁻¹)) fun v _ => by
      have : ‖(2 * Real.pi * I : ℂ)⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ (by simp [abs_of_pos Real.pi_pos]; linarith [Real.pi_gt_three])
      have := mul_le_of_le_one_right (show 0 ≤ (nn g : ℝ) ^ (-16 : ℤ) by positivity) this
      simp only [Pi.mul_apply, Pi.ofNat_apply]
      linarith) fun v _ => by rw [lg, hL, div_eq_mul_inv (log _)]; rfl
  have z : ee (none : Option (Fin g)) = 0 := rfl
  have ψ : ∀ p, Tm (fun _ => 16 * (nn g : ℝ) ^ (-16 : ℤ)) fun v : SymmetricCoordinateSpace g => psi M v p := fun p =>
    congr tm (mono tm (add tm (add tm (add tm (lgs (some p.1.1) (some p.1.2)) (neg (lgs (some p.1.1) none)))
      (neg (lgs (some p.1.2) none))) (lgs none none)) fun _ _ => by linarith) fun v _ => by
        simp only [psi, z, add_zero, sub_eq_add_neg]
  have Ψ : Mx (-15) 0 0 fun v : SymmetricCoordinateSpace g => sym (psi M v) := .step tm (n := -16) N fun i j => by
    simp only [sym, of_apply, zpow_zero, mul_one]
    split_ifs <;> exact ψ _
  have ψ' : ∀ p, Tm (fun _ => 1 / (nn g : ℝ) ^ 4) fun v : SymmetricCoordinateSpace g => psi M v p := fun p => by
    simpa [sym, p.2, zpow_ofNat] using (Ψ.le tm : Mx (-4) 0 0 _) p.1.1 p.1.2
  have D : Mx (-15) 0 (-1) fun v : SymmetricCoordinateSpace g => BB M v - 1 := .step tm (n := -16) (κ := 4) (by linarith) fun i j =>
    congr tm (mono tm (mul tm (e (some i) none [j] (by simp)) (e₀ (some i) none).1) fun v _ => by
      simp only [List.map, List.prod_cons, List.prod_nil, Pi.ofNat_apply, zpow_zero, _root_.zpow_neg_one]
      linarith) fun v hv => by
      have a := (f_Th mom hM (ee (some i)) 0).sub' mom (mem_HS_of_mem_Rd mom hv) (t_co mom j) (t_const mom (ee (some i) j))
      have b := (f_Th mom hM (ee (some i)) 0).const_mul₄ (v := v) (ee (some i) j) fun _ => 1
      have n := ne v hv (some i) none 0
      have l := L0 (ee (some i)) v
      simp only [z, add_zero, List.map, List.prod_cons, List.prod_nil, mul_one, Pi.one_def] at b n ⊢
      rw [a, b, if_neg (by simp), Matrix.sub_apply, show (1 : Pt g) i j = ee (some i) j by
        simp [ee, one_apply, Pi.single_apply, eq_comm], BB, of_apply, Pi.one_def]
      field
  have m : Mx (-15) (-1) (-1) (mm (g := g) M) := .step tm (n := -16) (κ := 4) (by linarith) fun i j =>
    congr tm (mono tm (mul tm (e none none [i, j] (by simp)) (e₀ none none).1) fun v _ => by
      simp only [List.map, List.prod_cons, List.prod_nil, Pi.ofNat_apply, _root_.zpow_neg_one]
      linarith) fun v hv => by
      have l := L0 0 v
      simp only [z, add_zero, List.map, List.prod_cons, List.prod_nil, mul_one, Pi.zero_apply, Int.cast_zero, sub_zero]
      rw [if_neg (by simp), mm, of_apply, T0, Pi.one_def]
      field
  obtain ⟨d, G⟩ := blocks tm D (H := fun v => (2 * Real.pi * I : ℂ) • mm M v) (.step tm (n := -15)
    (κ := 2 * ‖(2 * Real.pi * I : ℂ)‖) (by simp [abs_of_pos Real.pi_pos]; linarith [Real.pi_lt_four]) fun i j =>
      mono tm (mul tm (const tm _) (m i j)) fun _ _ => (mul_assoc _ _ _).ge) Ψ
  simp only [add_sub_cancel] at d G
  refine ⟨ψ', fun i j => congr tm (G i j) fun v _ => by rw [GG, show sym (v + _) = _ from symLinearMap₂.map_add _ _]; rfl,
    fun v hv => ⟨ne v hv, d v hv, xi_ne hv (d v hv) ψ', fun p => ?_⟩⟩
  have x : ∀ i i', WeightedThetaHalfLevel M (ee i + ee i') 0 1 v = ex (lg M (ee i + ee i') v) * L (ee i + ee i') v := fun i i' => by
    rw [lg, hL, ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log (div_ne_zero (ne v hv _ _ _) (L0 _ _)),
      div_mul_cancel₀ _ (L0 _ _)]
  have x₁ := fun i => x i none
  have n := fun i => ne v hv i none 0
  simp only [z, add_zero] at x₁ n
  have s : ∀ i : Fin g, (fun j => (ee (some i) j : ℂ)) = Pi.single i 1 := fun i => funext fun j => by
    simp [ee, Pi.single_apply]
  rw [eq_div_iff (mul_ne_zero (n _) (n _)), T0, ← z, x, x₁, x₁, x₁]
  simp only [← hL, ← ThetaGaloisAction.ex_add, Pi.add_apply, Int.cast_add]
  rw [show (fun j => (ee (some p.1.1) j : ℂ) + ee (some p.1.2) j) = _ from congrArg₂ (· + ·) (s _) (s _), s, s, psi,
    show v p = sym v p.1.1 p.1.2 by simp [sym, p.2]]
  refine congrArg _ ?_
  simp [z, mulVec_add, sym_T v p.1.1 p.1.2, ← Pi.zero_def]
  ring

end SiegelEffective.P
