module

public import AbcConjecture.Foundations.JetTheory.MeetLift.MeetOfProfiles

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.MeetLift
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {n : ℕ}

def digitEquiv (p n : ℕ) [Fact p.Prime] : ZMod (p ^ n) ≃ (Fin n → ZMod p) := Equiv.ofBijective _ (bijective_digits n)
theorem digit_digitEquiv_symm {i : ℕ} (hi : i < n) (v : Fin n → ZMod p) : dig p i ((digitEquiv p n).symm v) = v ⟨i, hi⟩ :=
  congrFun ((digitEquiv p n).apply_symm_apply v) ⟨i, hi⟩
def DigitVectorSum (D : Digits W) (γ : ℕ → ℝ → ℝ≥0) (E : NameSampleSpace → Fin n → ZMod p) : W.M.F := digitSum D n γ ((digitEquiv p n).symm ∘ E)

variable [W.IsDense] (D : Digits W) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedBorelProfile p (γ i)) (hγ' : ∀ i, IsBoundedBorelProfile p (γ' i))
  {E E' : NameSampleSpace → Fin n → ZMod p}
omit [W.IsDense] in
theorem digitVectorSum_eq_boxF {E : NameSampleSpace → Fin n → ZMod p} {u : ℕ → W.M.F}
    (h : ∀ i : Fin n, D.band (γ i) (fun ω => E ω i) = u i) : DigitVectorSum D γ E = finsetBoxSum (Finset.range n) u :=
  finsetBoxSum_congr fun i hi => (congrArg _ (funext fun ω => digit_digitEquiv_symm (Finset.mem_range.1 hi) (E ω))).trans
    (h ⟨i, Finset.mem_range.1 hi⟩)
theorem digitVectorSum_one (hE : Unif E) : DigitVectorSum D (fun _ => 1) E = FZ W E :=
  (digitSum_one (unif_equiv hE _)).trans
    (varFiltration_congr (fun _ _ e => congrArg (digitEquiv p n).symm e) fun _ _ e => (digitEquiv p n).symm.injective e)
theorem exists_flatCone_digitVectorSum (hE : Unif E) : ∃ 𝒦 : Set W.M.F, FlatCone 𝒦 ∧
    ∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, IsBoundedBorelProfile p (γ i)) → DigitVectorSum D γ E ∈ 𝒦 := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun α ω => E ω α) hE
  refine ⟨𝒦, flat, fun γ hγ => (isCone_of_flat flat).finsetBoxSum₂ fun i hi => ?_⟩
  exact (congrArg (D.band (γ i)) (funext fun ω => digit_digitEquiv_symm (Finset.mem_range.1 hi) (E ω))).symm ▸
    mem (γ i) ⟨i, Finset.mem_range.1 hi⟩ (hγ i)
include hγ
theorem isNormalPoint_digitVectorSum : IsNormalPoint (DigitVectorSum (n := n) D γ) :=
  ⟨(isNormalPoint_digitSum hγ).eqv.comp (balanced_equiv _), fun _ hE => (isNormalPoint_digitSum hγ).inN _ (unif_equiv hE _)⟩
theorem digitVectorSum_neg (hE : Unif E) : DigitVectorSum D γ (fun ω => -E ω) = DigitVectorSum D γ E := by
  refine digitVectorSum_eq_boxF D fun i => ?_
  have := D.unit (hγ i) ((unif_pi_iff (E := fun α ω => E ω α)).1 hE |>.1 i) (c := -1) (by simp)
  simp only [neg_mul, one_mul] at this
  exact this.trans (congrArg _ (funext fun ω => (digit_digitEquiv_symm i.2 (E ω)).symm))
include hγ'
theorem digitVectorSum_add (hE : Unif E) : DigitVectorSum D (γ + γ') E = DigitVectorSum D γ E ⊞₂ DigitVectorSum D γ' E :=
  (digitSum_add hγ hγ' 1 (unif_equiv hE _)).1
theorem digitVectorSum_box (hE : Unif (pair E E')) : DigitVectorSum D γ E ⊞₂ DigitVectorSum D γ' E' = finsetBoxSum (Finset.range n) fun i =>
    D.band (γ i) (dig p i ∘ (digitEquiv p n).symm ∘ E) ⊞₂ D.band (γ' i) (dig p i ∘ (digitEquiv p n).symm ∘ E') := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun (α : Fin n ⊕ Fin n) ω => Sum.elim (E ω) (E' ω) α)
    (unif_equiv hE (Equiv.sumArrowEquivProdArrow _ _ _).symm)
  refine finsetBoxSum_box flat (fun i hi => ?_) fun i hi => ?_
  · exact (congrArg (D.band (γ i)) (funext fun ω => digit_digitEquiv_symm (Finset.mem_range.1 hi) (E ω))).symm ▸
      mem (γ i) (.inl ⟨i, Finset.mem_range.1 hi⟩) (hγ i)
  · exact (congrArg (D.band (γ' i)) (funext fun ω => digit_digitEquiv_symm (Finset.mem_range.1 hi) (E' ω))).symm ▸
      mem (γ' i) (.inr ⟨i, Finset.mem_range.1 hi⟩) (hγ' i)
theorem digitVectorSum_mono (h : ∀ i μ, γ i μ ≤ γ' i μ) : ShiftLe (DigitVectorSum (n := n) D γ) (DigitVectorSum D γ') := fun E E' hE => by
  rw [digitVectorSum_box D hγ hγ' hE, digitVectorSum_box D hγ hγ' (unif_swap (unif_add' hE))]
  refine finsetBoxSum_congr fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  simp only [Function.comp_def, digit_digitEquiv_symm hi, Pi.add_apply]
  refine D.le (hγ i) (hγ' i) (fun μ _ => h i μ) _ _ (unif_pair_iff.2 ⟨?_, ?_, ?_⟩)
  · exact ((unif_pi_iff (E := fun α ω => E ω α)).1 (unif_fst hE)).1 _
  · exact ((unif_pi_iff (E := fun α ω => E' ω α)).1 (unif_snd hE)).1 _
  · exact (indep_of_unif hE).mono (fun _ _ e => congrFun e _) fun _ _ e => congrFun e _

theorem proj_digitVectorSum_box_eq_inf {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (hϱ : ∀ i μ, γ i μ ≤ ϱ) (hE : Unif (pair E E')) :
    prZ E (DigitVectorSum D γ E' ⊞₂ DigitVectorSum D γ' fun ω => E ω + E' ω) = DigitVectorSum D (γ' ⊓ γ) E := by
  have px : ∀ i, IsBoundedBorelProfile p ((γ' ⊓ γ) i) := fun i => (hγ' i).min (hγ i).1
  have pa : ∀ i, IsBoundedBorelProfile p ((ϱ⁻¹ • (γ - γ')) i) := fun i => ((hγ i).sub (hγ' i).1).smul ϱ⁻¹
  have pb : ∀ i, IsBoundedBorelProfile p ((γ' - γ) i) := fun i => (hγ' i).sub (hγ i).1
  have pc : ∀ i, IsBoundedBorelProfile p ((1 - ϱ⁻¹ • (γ - γ')) i) := fun i => (IsBoundedBorelProfile.const 1).sub (pa i).1
  have ac : ϱ⁻¹ • (γ - γ') + (1 - ϱ⁻¹ • (γ - γ')) = fun _ => 1 := by
    funext i μ
    refine add_tsub_cancel_of_le ?_
    change ϱ⁻¹ * (γ i μ - γ' i μ) ≤ 1
    rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 h0), mul_one]
    exact tsub_le_self.trans (hϱ i μ)
  have xa : γ' ⊓ γ + ϱ • ϱ⁻¹ • (γ - γ') = γ := by
    rw [smul_inv_smul₀ h0]
    funext i μ
    exact (add_comm _ _).trans ((congrArg _ (min_comm _ _)).trans tsub_add_min)
  have xb : γ' ⊓ γ + (γ' - γ) = γ' := funext₂ fun i μ => (add_comm _ _).trans tsub_add_min
  have compl : ∀ E : NameSampleSpace → Fin n → ZMod p, Unif E →
      DigitVectorSum D (ϱ⁻¹ • (γ - γ')) E ⊞₂ DigitVectorSum D (1 - ϱ⁻¹ • (γ - γ')) E = FZ W E := fun E hE => by
    rw [← digitVectorSum_add D pa pc hE, ac, digitVectorSum_one D hE]
  have add : ∀ δ : ℕ → ℝ → ℝ≥0, (∀ i, IsBoundedBorelProfile p (δ i)) → ∀ E : NameSampleSpace → Fin n → ZMod p, Unif E →
      ip (DigitVectorSum D δ E) (FZ W E) = ip (DigitVectorSum D δ E) (DigitVectorSum D (ϱ⁻¹ • (γ - γ')) E) +
        ip (DigitVectorSum D δ E) (DigitVectorSum D (1 - ϱ⁻¹ • (γ - γ')) E) := fun δ hδ E hE => by
    obtain ⟨𝒦, flat, mem⟩ := exists_flatCone_digitVectorSum D hE
    rw [← compl E hE, flat.add _ (mem _ pa) _ (mem _ pc) _ (mem _ hδ)]
  have sum : ∀ E : NameSampleSpace → Fin n → ZMod p, Unif E → DigitVectorSum D (γ' ⊓ γ) E ⊞₂ DigitVectorSum D (γ' - γ) E = DigitVectorSum D γ' E := fun E hE => by
    rw [← digitVectorSum_add D px pb hE, xb]
  have := proj_box_eq_meet₂ (isNormalPoint_digitVectorSum D pa) (isNormalPoint_digitVectorSum D pc) (isNormalPoint_digitVectorSum D px) (isNormalPoint_digitVectorSum D pb)
    ⟨fun g E hE => by rw [sum E hE, sum _ (hE.variableMap₃ g), (isNormalPoint_digitVectorSum D hγ').eqv g E hE],
      fun E hE => by rw [sum E hE]; exact (isNormalPoint_digitVectorSum D hγ').inN E hE⟩
    (digitVectorSum_mono D pc pc fun _ _ => le_rfl) (digitVectorSum_mono D px px fun _ _ => le_rfl)
    (fun E E' hE => by
      beta_reduce
      rw [sum E' (unif_snd hE)]
      exact digitVectorSum_mono D px hγ' (fun _ _ => min_le_left _ _) E E' hE)
    (fun E hE => digitVectorSum_neg D px hE) compl (fun E hE => (add _ px E hE).le) (fun E hE => ?_) ϱ hE
  · rwa [sum _ (unif_snd (unif_add hE)), DigitVectorSum, DigitVectorSum, ← (digitSum_add pa pa ϱ (unif_equiv (unif_snd hE) _)).2.1,
      ← (digitSum_add (γ' := ϱ • ϱ⁻¹ • (γ - γ')) px (fun i => (pa i).smul ϱ) 1 (unif_equiv (unif_snd hE) _)).1,
      xa] at this
  · rw [add _ pb E hE, DigitVectorSum, DigitVectorSum, (digitSum_add pb pa 1 (unif_equiv hE _)).2.2, Finset.sum_eq_zero, zero_add]
    refine fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    rcases le_total (γ i μ) (γ' i μ) with h | h <;> simp [tsub_eq_zero_of_le h]

end AbcFoundations.JetTheory.MeetLift
