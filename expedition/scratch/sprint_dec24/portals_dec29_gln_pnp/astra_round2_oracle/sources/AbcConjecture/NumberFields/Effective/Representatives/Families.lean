import AbcConjecture.NumberFields.Effective.Representatives.StatementPrerequisites

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Rep.RepresentativeProofs.RepresentativeFamilies
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E AbcNumberFields.E.Rep

theorem pow_le_exp (n : ℕ) {lP : ℝ} (P : Nat.Primes) (h : Real.log (P : ℕ) ≤ lP) :
    ((P : ℕ) : ℝ) ^ n ≤ Real.exp (n * lP) := by
  have hp : (0 : ℝ) < (P : ℕ) := by exact_mod_cast P.2.pos
  have h1 : ((P : ℕ) : ℝ) ≤ Real.exp lP := by
    rw [← Real.exp_log hp]; exact Real.exp_le_exp.mpr h
  calc ((P : ℕ) : ℝ) ^ n ≤ Real.exp lP ^ n := pow_le_pow_left₀ hp.le h1 n
    _ = Real.exp (n * lP) := by rw [← Real.exp_nat_mul]

theorem famOfConf_of : FamilyOfConfigurationOf := by
  intro hV _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hRes, hEx, -, -, -, -, -, -, -, -, -, hMono, -, -, -, -⟩ := hV
  intro A d n S σ _ _ Z z π hC
  unfold Fam
  refine ⟨∅, by simp, fun P hP _ => ?_⟩
  have hq : ∀ α : σ, 1 ≤ (fun _ : σ => (P : ℕ) ^ n) α := fun _ => Nat.one_le_pow _ _ P.2.pos
  have hR := hRes Z z π hC _ hq
  obtain ⟨E, hE⟩ := hEx ((P : ℕ) ^ n) Z _ hC.1 hR
  refine ⟨E, hMono _ Z E _ _ hE ?_⟩
  beta_reduce
  gcongr with α
  split_ifs
  · positivity
  · rw [Real.exp_sub, ← mul_div_assoc]
    gcongr
    push_cast
    exact pow_le_exp n P (S.hP P hP).2

theorem famShr_of : FamilyShearOf := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hShr, -, -, -, -, -, -, -, -, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, hMM, hMA, -, -, -, -, hND, -, -, -⟩ := hW
  intro A d n S σ _ _ Z p m α γ β χ T hF hαγ hβ hT
  unfold Fam at hF ⊢
  refine hMM S _ _ _ _ (hMA S _ _ _ _ hF (hND S β T hβ hT)) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, -, hu⟩
  exact ⟨_, hShr _ Z E p α γ β χ hE hαγ hu⟩

theorem famLin_of : FamLin_of := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hHom, -, -, -, -, -, -, -, -, -, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, hMM, hMA, -, -, -, -, -, -, -, -⟩ := hW
  intro A d n S σ _ _ τ _ _ Z p m m' M hF hM
  unfold Fam at hF ⊢
  refine hMM S _ _ _ _ (hMA S _ _ _ _ hF hM) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, hs⟩
  refine ⟨_, hHom _ Z E p _ (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVecLin.toAddMonoidHom hE (by exact hs) ?_⟩
  intro ω
  funext β
  simp [Matrix.mulVec, dotProduct]

end AbcNumberFields.E.Rep.RepresentativeProofs.RepresentativeFamilies
