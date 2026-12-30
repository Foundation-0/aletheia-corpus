module

public import AbcConjecture.Foundations.HarderNarasimhan.ContactSequence.JetLengths

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}
open PP PP.Sub

section Row
variable {u : Matrix (Fin 2) (Fin 2) K}

private def corner (u : Matrix (Fin 2) (Fin 2) K) (q e : ℕ) : Matrix (Fin q) (Fin q) K := fun i j =>
  (rowLinearForm u 0 ^ (j : ℕ) * rowLinearForm u 1 ^ (e - 1 - j)).coeff i

private theorem coeff_col (hu : u 0 1 = 0) (i j n : ℕ) : (rowLinearForm u 0 ^ j * rowLinearForm u 1 ^ n).coeff i =
    if j ≤ i then u 0 0 ^ j * (rowLinearForm u 1 ^ n).coeff (i - j) else 0 := by
  rw [rowLinearForm, hu, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul', mul_ite, mul_zero]

private theorem trunc_mul_formMat (hu : u 0 1 = 0) {q e : ℕ} (h : q ≤ e) :
    trunc K q e * formMat u e = corner u q e * trunc K q e := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single ⟨i, i.2.trans_le h⟩
    (fun k _ hk => by rw [trunc, ite_eq_right fun e' => hk (Fin.ext e'.symm), zero_mul]) (by simp)]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩
      (fun k _ hk => by rw [trunc, ite_eq_right fun e' => hk (Fin.ext e'), mul_zero]) (by simp)]
    simp [trunc, formMat, corner]
  · rw [Finset.sum_eq_zero fun k _ => by
      rw [trunc, ite_eq_right fun e' : (k : ℕ) = j => hj (e' ▸ k.2), mul_zero]]
    rw [formMat, coeff_col hu, ite_eq_right (by have := i.2; simp only; omega), mul_zero]

private theorem corner_det (hu : u 0 1 = 0) (hd : u.det ≠ 0) (q e : ℕ) : (corner u q e).det ≠ 0 := by
  rw [Matrix.det_fin_two, hu, zero_mul, sub_zero] at hd
  rw [Matrix.det_of_isLowerTriangular _ fun i j hij => by
    rw [corner, coeff_col hu, ite_eq_right (not_le.2 (show (i : ℕ) < j from hij))]]
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  rw [corner, coeff_col hu, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, eval_pow]
  simpa [rowLinearForm] using ⟨fun h => absurd h (left_ne_zero_of_mul hd), fun h => absurd h (right_ne_zero_of_mul hd)⟩

private theorem map_corner_le (hu : u 0 1 = 0) (q e : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    (directSumSub fun i : Fin q => X i).map (corner u q e) ≤ directSumSub fun i : Fin q => X i := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_directSumSub _ _).2 fun i => ?_
  have sum : (fun _ : Unit => act M.W (corner u q e) x i) = ∑ j, corner u q e i j • fun _ : Unit => x j := by
    funext _
    simp [act_apply]
  rw [sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : (j : ℕ) ≤ i
  · exact Submodule.smul_mem _ _ (hX hj ((mem_directSumSub _ _).1 hx j))
  · rw [corner, coeff_col hu, ite_eq_right hj, zero_smul]
    exact Submodule.zero_mem _

private theorem jetLen_mul_le (𝔟 : Subbundle₂ M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hu : u 0 1 = 0)
    (hd : u.det ≠ 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) : 𝔟.jetLen (u * g) q X ≤ 𝔟.jetLen g q X := by
  have hg' : (u * g).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hd hg
  have mono := 𝔟.jet_seq_mono hg' q
  rw [Subbundle₂.jetLen, inf_comm, Subbundle₂.jet, RkLat.inf_iSup_of_directed mono.directed_le]
  refine (RkLat.isLUB_val_iSup (monotone_const.inf mono).directed_le).2 ?_
  rintro _ ⟨e, rfl⟩
  refine (ValLat.val_mono (inf_le_inf_left _ (mono (le_max_left e q)))).trans ?_
  have ker : PP.Sub.comap (M := M.toPP) (corner u q (max e q)) ⊥ = ⊥ :=
    ker_eq_bot (Matrix.nonsing_inv_mul _ (corner_det hu hd q _).isUnit)
  rw [FiniteLengthSystem.val_eq_length, ← FiniteLengthSystem.length_map_of_ker ker, Subbundle₂.jetLen, inf_comm (𝔟.jet g q)]
  refine ValLat.val_mono ((map_inf_le _ _ _).trans (inf_le_inf (map_corner_le hu q _ hX) ?_))
  refine le_iSup_of_le (max e q) ?_
  rw [Sub.map_map, ← trunc_mul_formMat hu (le_max_right e q), ← Sub.map_map, formMat_mul, ← Sub.comap_comap]
  exact Sub.map_mono _ (map_comap_le _ _)

private theorem jetLen_row_le (𝔟 : Subbundle₂ M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.jetLen g' q X ≤ 𝔟.jetLen g q X := by
  have e : g' = g' * g⁻¹ * g := (Matrix.nonsing_inv_mul_cancel_right _ _ hg.isUnit).symm
  have hu : (g' * g⁻¹) 0 1 = 0 := by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 0) 1
    rw [Matrix.mul_apply] at this ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, this]
    simp
  have hd : (g' * g⁻¹).det ≠ 0 := fun h0 => hg' (by rw [e, Matrix.det_mul, h0, zero_mul])
  rw [e]
  exact jetLen_mul_le 𝔟 hg hu hd q hX

theorem Subbundle₂.jetLen_row (𝔟 : Subbundle₂ M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.jetLen g' q X = 𝔟.jetLen g q X := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact hg' (Matrix.det_eq_zero_of_row_eq_zero 0 fun j => by rw [h, zero_smul, Pi.zero_apply])
  exact le_antisymm (jetLen_row_le 𝔟 hg hg' h q hX)
    (jetLen_row_le 𝔟 hg' hg (a := a⁻¹) (by rw [h, inv_smul_smul₀ ha]) q hX)
end Row

theorem app_directSumSub {N : FiniteLengthSystem.{0} K} (φ : M.toPP.Hom N.toPP) {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (directSumSub A) = directSumSub (M := N) fun j => φ.app Unit (A j) := by
  simp only [directSumSub, ← Finset.inf_univ_eq_iInf, φ.app_finsetInf]
  exact congrArg _ (funext fun j => φ.app_comap _ _)

theorem Subbundle₂.jetLen_hom (𝔟 : Subbundle₂ M) {N : FiniteLengthSystem.{0} K} (φ : M.toPP.Hom N.toPP)
    (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit A) = FiniteLengthSystem.lg A) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ)
    (X : ℕ → M.Sub Unit) : (𝔟.hom φ).jetLen g q (fun i => φ.app Unit (X i)) = 𝔟.jetLen g q X := by
  rw [Subbundle₂.jetLen, Subbundle₂.jetLen, 𝔟.hom_jet φ hφ, ← app_directSumSub φ fun i : Fin q => X i, ← φ.app_inf, length_hom φ hφ]

private theorem index_lt {p m : ℕ} (j : Fin m) (r : Fin p) : p * j + r < p * m :=
  (Nat.add_lt_add_left r.2 _).trans_le (Nat.mul_le_mul_left p j.2)

private theorem mem_pull {p m : ℕ} (a : Fam M) (x : Fin (p * m) → M.W) :
    x ∈ (a.pull p (p * m)).1 ↔ ∀ r : Fin p, (fun j : Fin m => x ⟨p * j + r, index_lt j r⟩) ∈ (a m).1 := by
  rw [Fam.pull, FiniteLengthSystem.mem_iInf_of_finite]
  refine forall_congr' fun r => ?_
  have count : (p * m + p - 1 - r) / p = m := by
    have := r.2
    rw [show p * m + p - 1 - r = p - 1 - r + p * m by omega, Nat.add_mul_div_left _ _ r.pos,
      Nat.div_eq_of_lt (by omega), zero_add]
  have cast : ∀ k (hk : k = m) (t : Matrix (Fin k) (Fin (p * m)) K),
      (∀ j i, t j i = if (i : ℕ) = p * j + r then 1 else 0) →
      (act M.W t x ∈ (a k).1 ↔ (fun j : Fin m => x ⟨p * j + r, index_lt j r⟩) ∈ (a m).1) := by
    rintro k rfl t ht
    rw [act_pick (fun j => ⟨p * j + r, index_lt j r⟩) t (fun j => by simp [ht])
      fun j i hi => by rw [ht, ite_eq_right fun e => hi (Fin.ext e)]]
  exact cast _ count _ fun _ _ => rfl

theorem Subbundle₂.jetLen_pull (𝔟 : Subbundle₂ M) (Λ : Lev K) (s : OnePoint K) (m : ℕ) (X : ℕ → M.Sub Unit) :
    (𝔟.pull Λ).jetLen (nodeMat s) (Λ.q * m) X =
      ∑ r : Fin Λ.q, 𝔟.jetLen (nodeMat (Λ.up 1 s)) m fun j => X (Λ.q * j + r) := by
  let e : Fin m × Fin Λ.q ≃ Fin (Λ.q * m) := finProdFinEquiv.trans (finCongr (mul_comm _ _))
  have he : ∀ j r, e (j, r) = ⟨Λ.q * j + r, index_lt j r⟩ := fun j r => Fin.ext (by simp [e, add_comm])
  simp only [Subbundle₂.jetLen]
  rw [← FiniteLengthSystem.length_pi₂, ← FiniteLengthSystem.length_comap_equiv e, 𝔟.pull_jet]
  congr 1
  refine ext_mem fun x => ?_
  rw [mem_comap_selection_iff, Sub.mem_pi]
  simp only [Sub.mem_inf, mem_pull, mem_directSumSub, Function.comp_apply, he, forall_and]
  refine and_congr_right fun _ => ⟨fun h r j => h ⟨_, index_lt j r⟩, fun h i => ?_⟩
  obtain ⟨⟨j, r⟩, rfl⟩ := e.surjective i
  rw [he]
  exact h r j

end HarderNarasimhan
end AbcFoundations
