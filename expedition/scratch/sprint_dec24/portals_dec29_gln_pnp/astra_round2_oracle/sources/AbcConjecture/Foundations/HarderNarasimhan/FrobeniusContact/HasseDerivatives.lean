module

public import AbcConjecture.Foundations.HarderNarasimhan.IntegerLabelInvariance
public import AbcConjecture.Foundations.Preliminaries.HarderNarasimhan.OperatorMatrices
import AbcConjecture.Foundations.HarderNarasimhan.FrobeniusContact.FrobeniusPullback

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace HarderNarasimhan
namespace FrobeniusContact
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {k : ℕ}

theorem hasseDeriv_succ_X_mul (j : ℕ) (f : K[X]) :
    hasseDeriv (j + 1) (X * f) = X * hasseDeriv (j + 1) f + hasseDeriv j f := by
  ext n
  rcases n with _ | n
  · simp [hasseDeriv_coeff]
  · rw [coeff_add, coeff_X_mul, hasseDeriv_coeff, hasseDeriv_coeff, hasseDeriv_coeff, ← add_assoc, coeff_X_mul,
      Nat.choose_succ_succ' (n + 1 + j) j, show n + (j + 1) = n + 1 + j by ring, Nat.cast_add]
    ring

theorem hasseDeriv_succ_lin_mul (α β : K) (j : ℕ) (f : K[X]) : hasseDeriv (j + 1) ((C α * X + C β) * f) =
    (C α * X + C β) * hasseDeriv (j + 1) f + C α * hasseDeriv j f := by
  rw [add_mul, mul_assoc, map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul, hasseDeriv_succ_X_mul,
    smul_eq_C_mul, smul_eq_C_mul]
  ring

theorem pow_dvd_hasseDeriv (α β : K) (i j : ℕ) (f : K[X]) :
    (C α * X + C β) ^ i ∣ (C α * X + C β) ^ j * hasseDeriv j ((C α * X + C β) ^ i * f) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rcases j with _ | j
    · simp
    rw [pow_succ' _ i, mul_assoc, hasseDeriv_succ_lin_mul, mul_add]
    refine dvd_add ?_ ?_
    · rw [mul_left_comm]
      exact mul_dvd_mul_left _ (ih (j + 1))
    · rw [pow_succ' _ j, mul_assoc, mul_left_comm _ (C α)]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (ih j) _)

def hasseOp (D : Data M k) (v₀ : Fin k) (j : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K ((∏ v ∈ Finset.univ.erase v₀, rowLinearForm (D.g v) 0) ^ j) ∘ₗ hasseDeriv j

theorem hasseOp_apply (D : Data M k) (v₀ : Fin k) (j : ℕ) (f : K[X]) :
    hasseOp D v₀ j f = (∏ v ∈ Finset.univ.erase v₀, rowLinearForm (D.g v) 0) ^ j * hasseDeriv j f := rfl

theorem low_hasseOp (D : Data M k) (hk : 2 ≤ k) (v₀ : Fin k) (j : ℕ) {f : K[X]} {e : ℕ} (hf : f.degree < e) :
    (hasseOp D v₀ j f).degree < (e + j * (k - 2) : ℕ) := low_of_ne fun hne => by
  have h₀ : hasseDeriv j f ≠ 0 := right_ne_zero_of_mul hne
  have h₁ : j ≤ f.natDegree := not_lt.1 fun h => h₀ (hasseDeriv_eq_zero_of_lt_natDegree f j h)
  have h₂ : f.natDegree < e := (natDegree_lt_iff_degree_lt (by rintro rfl; simp at h₀)).2 hf
  have h₃ : (∏ v ∈ Finset.univ.erase v₀, rowLinearForm (D.g v) 0).natDegree ≤ k - 2 + 1 := by
    refine (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun v _ => natDegree_linearPoly_le _ 0).trans ?_)
    simp only [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have h₄ := natDegree_pow_le_of_le j h₃
  have h₅ := natDegree_hasseDeriv_le f j
  refine natDegree_mul_le.trans_lt ?_
  rw [mul_add] at h₄
  omega

section Normal
variable (D : Data M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0)
include hk h₀

theorem Gam_map_hasseOp (j e : ℕ) :
    (D.Gam e).map (opMat (hasseOp D v₀ j) e (e + j * (k - 2))) ≤ D.Gam (e + j * (k - 2)) := by
  rw [Gam_eq_flag, Gam_eq_flag]
  refine le_iInf fun v => (PP.Sub.map_mono _ (iInf_le _ v)).trans (flag_map_le_flag _ (D.det v) _ id
    (fun i r h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)) fun i hi => ?_)
  rcases eq_or_ne v v₀ with rfl | hv
  · refine ⟨hasseOp D v j (rowLinearForm (D.g v) 1 ^ (e - 1 - i)),
      (low_hasseOp D hk v j (low_snd _ hi)).trans_le (Nat.cast_le.2 (by simp only [id]; omega)), ?_⟩
    rw [bas, rowLinearForm, h₀, C_0, zero_mul, zero_add, ← C_pow, id, ← smul_eq_C_mul, map_smul, smul_eq_C_mul, C_pow]
  · have ha : D.g v 0 0 ≠ 0 := fun h => D.apart hv (by rw [h, h₀, zero_mul, mul_zero])
    obtain ⟨f, hf⟩ : rowLinearForm (D.g v) 0 ^ i ∣ hasseOp D v₀ j (bas (D.g v) e i) :=
      (pow_dvd_hasseDeriv _ _ i j _).trans (mul_dvd_mul_right
        (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hv, Finset.mem_univ v⟩)) j) _)
    refine ⟨f, low_of_ne fun hne => ?_, hf⟩
    have deg : (rowLinearForm (D.g v) 0).natDegree = 1 := natDegree_linear ha
    have hl : rowLinearForm (D.g v) 0 ^ i ≠ 0 := pow_ne_zero i (by rintro h; simp [h] at deg)
    have := (natDegree_lt_iff_degree_lt (hf ▸ mul_ne_zero hl hne)).2 (low_hasseOp D hk v₀ j (low_bas (D.g v) hi))
    rw [hf, natDegree_mul hl hne, natDegree_pow, deg] at this
    simp only [id]
    omega

theorem sections_le_directSumSub (hoff : D.Off (0, 1)) (e : ℕ) :
    D.Gam e ≤ directSumSub fun j : Fin e => (D.Gam (e + j * (k - 2))).map (evRow (0, 1) _) := by
  intro x hx
  refine (mem_directSumSub _ _).2 fun j => ?_
  have hc : (∏ v ∈ Finset.univ.erase v₀, D.g v 0 1) ^ (j : ℕ) ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun v _ => by simpa [Data.lin] using hoff.2 v)
  have hpos : 0 < e + j * (k - 2) := by have := j.2; omega
  refine (Submodule.smul_mem_iff _ hc).1 ⟨_, Gam_map_hasseOp D hk h₀ j e ⟨x, hx, rfl⟩, funext fun _ => ?_⟩
  rw [act_apply, Finset.sum_eq_single ⟨0, hpos⟩ (fun r _ h => ?_) (by simp), act_apply,
    Finset.sum_eq_single j (fun i _ h => ?_) (by simp)]
  · rw [opMat, hasseOp_apply, mul_coeff_zero, hasseDeriv_coeff, coeff_zero_eq_eval_zero]
    simp [evRow, eval_prod, rowLinearForm]
  · simp [opMat, hasseOp_apply, hasseDeriv_coeff, coeff_X_pow, Fin.val_inj, h.symm]
  · have : (r : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    simp [evRow, this]
end Normal

theorem generatedSections_le_flag (D : Data M k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) {e e' : ℕ} (he : e ≤ e') (h : D.Gam e ≤ directSumSub fun j : Fin e => A j) :
    D.GeneratedSections e e' ≤ flag g A e' := by
  have hc : g 0 0 ≠ 0 := fun h0 => hg (by simp [Matrix.det_fin_two, h0, h₁])
  refine iSup_le fun i => (PP.Sub.map_mono _ (h.trans_eq (flag_one A e).symm)).trans ?_
  refine flag_map_le_flag 1 hg (LinearMap.mulLeft K (X ^ (i : ℕ))) id (fun _ _ h => hA h) fun r hr =>
    ⟨((g 0 0)⁻¹ ^ r) • X ^ (i : ℕ), (degree_smul_le _ _).trans_lt (low_X_pow ?_), ?_⟩
  · have := i.2
    simp only [id]
    omega
  · have : (C (g 0 0) : K[X]) ^ r * C (g 0 0)⁻¹ ^ r = 1 := by rw [← mul_pow, ← C_mul, mul_inv_cancel₀ hc, C_1, one_pow]
    simp only [LinearMap.mulLeft_apply, bas, rowLinearForm, h₁, id, smul_eq_C_mul, C_pow]
    simp only [Matrix.one_apply_eq, C_1, one_mul, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, C_0,
      add_zero, one_ne_zero, zero_mul, zero_add, one_pow, mul_one, mul_pow]
    linear_combination (-X ^ r * X ^ (i : ℕ)) * this

theorem flag_map_jetMat {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit) {q e : ℕ} (h : q ≤ e) :
    (flag g A e).map (jetMat g q e) ≤ directSumSub fun j : Fin q => A j := by
  have : jetMat g q e * formMat g e = trunc K q e :=
    Matrix.nonsing_inv_mul_cancel_right _ _ (formMat_det hg e).isUnit
  rw [flag, PP.Sub.map_map, this]
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_directSumSub _ _).2 fun j => ?_
  rw [act_apply, Finset.sum_eq_single (j.castLE h) (fun i _ h => ?_) (by simp)]
  · simpa [trunc] using (mem_directSumSub _ _).1 hx (j.castLE h)
  · rw [trunc, ite_eq_right fun h' => h (Fin.ext h'.symm), zero_smul]

theorem idx_sub (D : Data M k) {β : ℝ} (h : D.idx β ≠ 0) (n : ℕ) : D.idx (β - n) = D.idx β + n := by
  simp only [Data.idx, Int.ceil_sub_natCast] at h ⊢
  omega

variable [Infinite K]
theorem jet_le_normal (D : Data M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0) (hoff : D.Off (0, 1))
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0) (β : ℝ) (q : ℕ) : (D.hn.step β).jet g q ≤
      directSumSub fun j : Fin q => (D.hn.fib (0, 1)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  have hc : g 0 0 ≠ 0 := fun h0 => hg (by simp [Matrix.det_fin_two, h0, h₁])
  have hoff' : D.Off (zeroPt g) :=
    ⟨by simp [zeroPt, hc], fun v => by simpa [Data.lin, zeroPt, h₁, hc] using hoff.2 v⟩
  refine (D.jet_generatedSections hg hoff' (D.idx β) q q le_rfl).ge.trans ?_
  rcases eq_or_ne (D.idx β) 0 with h | h
  · rw [h, PP.Sub.map_le_iff]
    refine iSup_le fun i => ?_
    rintro _ ⟨x, -, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _
  have mono : Monotone fun j : ℕ => (D.Gam (D.idx β + j * (k - 2))).map (evRow (0, 1) _) := fun i j h =>
    D.ev_Gam_mono hoff.1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
  refine (PP.Sub.map_mono _ (generatedSections_le_flag D hg h₁ mono (Nat.le_add_right _ q) (sections_le_directSumSub D hk h₀ hoff _))).trans
    ((flag_map_jetMat hg _ (Nat.le_add_left q _)).trans (directSumSub_mono fun j => ?_))
  rw [Data.hnCurve_fiber_step, D.labelWordSubbundle_fib_off _ hoff, ← idx_sub D h, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_ofNat]

theorem jet_le (D : Data M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.Off (zeroPt g)) (β : ℝ) (q : ℕ) : (D.hn.step β).jet g q ≤
      directSumSub fun j : Fin q => (D.hn.fib (zeroPt g)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  let v₀ : Fin k := ⟨0, by omega⟩
  let γ : Matrix (Fin 2) (Fin 2) K := !![D.g v₀ 0 1, -g 0 1; -D.g v₀ 0 0, g 0 0]
  have row : ∀ (a : Matrix (Fin 2) (Fin 2) K) j, (a * γ) 0 j = a 0 0 * γ 0 j + a 0 1 * γ 1 j := fun a j => by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  have hγ : γ.det ≠ 0 := fun h => hoff.2 v₀ (by
    simp only [γ, Matrix.det_fin_two_of] at h
    simp only [Data.lin, zeroPt]
    linear_combination h)
  have apart : Pairwise fun v w => (D.g v * γ) 0 0 * (D.g w * γ) 0 1 ≠ (D.g v * γ) 0 1 * (D.g w * γ) 0 0 :=
    fun v w h e => D.apart h (mul_right_cancel₀ hγ (by
      simp only [row] at e
      rw [Matrix.det_fin_two]
      linear_combination e))
  let E : Data M k := ⟨fun v => D.g v * γ, fun v => by rw [Matrix.det_mul]; exact mul_ne_zero (D.det v) hγ, apart,
    D.z, D.R, D.int⟩
  have fib : E.hn.fib (0, 1) = D.hn.fib (zeroPt g) := by
    rw [hnCurve_fiber_pgl D E γ hγ (fun _ => rfl) rfl]
    simp [γ, zeroPt]
  have jet : (E.hn.step β).jet (g * γ) q = (D.hn.step β).jet g q := by
    rw [hnCurve_step_mobius D E (Matrix.GeneralLinearGroup.mkOfDetNeZero γ hγ) (fun _ => rfl) rfl]
    exact Subbundle₂.mobius_jet _ _ g q
  rw [← fib, ← jet]
  refine jet_le_normal E hk (v₀ := v₀) ?_ ⟨by simp, fun v => ?_⟩
    (by rw [Matrix.det_mul]; exact mul_ne_zero hg hγ) ?_ β q
  · simp [E, row, γ, mul_comm]
  · simpa [E, row, γ, Data.lin, zeroPt] using hoff.2 v
  · simp [row, γ, mul_comm]

end FrobeniusContact
end HarderNarasimhan
end AbcFoundations
