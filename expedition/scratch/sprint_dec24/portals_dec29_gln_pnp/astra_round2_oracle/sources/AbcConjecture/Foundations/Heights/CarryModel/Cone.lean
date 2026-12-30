module

public import AbcConjecture.Foundations.Heights.CarryModel.FanoInequality
import AbcConjecture.Foundations.JetTheory.BlockGradings

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights.CarryModel
open HCone JetTheory

section Weights
variable {n : ℕ} {σ : Type}
def coneSumWeights (n : ℕ) (t : σ → ℝ≥0) : σ × Fin n → ℝ≥0 := fun q => top n (t q.1) q.2

theorem top_succ (t : ℝ≥0) (j : Fin (n + 1)) : top (n + 1) t j = if j = Fin.last n then t else 0 := by
  simp [top, Fin.ext_iff]
theorem tops_map_add (s t : σ → ℝ≥0) : coneSumWeights n (s + t) = coneSumWeights n s + coneSumWeights n t := by
  funext q
  simp only [coneSumWeights, top, Pi.add_apply]
  split_ifs <;> simp
theorem sum_top_le : ∑ j, top n 1 j ≤ 1 := by
  cases n <;> simp [top_succ]
theorem mass_top (κ : ℝ) : mass n κ (top n 1) = n * κ := by
  cases n <;> simp [mass, top_succ, apply_ite NNReal.toReal]
theorem gram_tops_eq [Fintype σ] [DecidableEq σ] (κ : ℝ) (s t : σ → ℝ≥0) :
    ∑ x, ∑ y, (coneSumWeights n s x : ℝ) * gram σ n κ x y * coneSumWeights n t y = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Fintype.sum_prod_type, coneSumWeights, top_succ, apply_ite NNReal.toReal, gram, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp
    ring
end Weights

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {n : ℕ} {ζ : Comb W n} {κ κ₁ : ℝ} {l : ℝ≥0}
def zeta (ζ : Comb W n) (E : NameSampleSpace → ZMod (p ^ n)) : W.M.F := ζ (fun _ : Unit => E) fun q => top n 1 q.2

omit [NeZero p] in
theorem fixX_label (c : ℝ≥0) {Δ : Type} {Z : NameSampleSpace → Δ} (h : Loc Z) : FixX W Z (lab W c Z) :=
  ⟨(stepClass_cl _).smul_step c fun t => FiniteLengthSystem.word_mem_cl (.gen ⟨_, t, plus_F h, rfl⟩),
    fun g hg => by rw [group_smul_label W g c h, hg]⟩
omit [NeZero p] in
theorem fixed_zero₂ {Δ : Type} (Z : NameSampleSpace → Δ) : FixX W Z 0 := ⟨(stepClass_cl _).zero_step, fun g _ => g_zero g⟩

variable (h : IsZeta ζ κ κ₁ l)
include h

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → NameSampleSpace → ZMod (p ^ n)} (hE : Unif fun ω α => E α ω)
include hE
theorem zeta_zero : ζ E 0 = 0 := by
  rw [← HCone.zero_smul (ζ E 0), ← h.smul E 0 0 hE, _root_.smul_zero]
theorem inner_zeta_tops (s t : σ → ℝ≥0) :
    HCone.ip (ζ E (coneSumWeights n s)) (ζ E (coneSumWeights n t)) = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  rw [h.gram E _ _ hE, gram_tops_eq]
theorem inner_zeta_add_right₂ (a b c : σ × Fin n → ℝ≥0) :
    HCone.ip (ζ E a) (ζ E (b + c)) = HCone.ip (ζ E a) (ζ E b) + HCone.ip (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]
theorem zeta_tops_single (α : σ) : ζ E (coneSumWeights n (Pi.single α 1)) = zeta ζ (E α) := by
  rw [h.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ hE fun q hq => ?_]
  · exact congrArg (ζ _) (funext fun q => congrArg (top n · q.2) (Pi.single_eq_same α 1))
  · have : q.1 ≠ α := fun e => hq ⟨(), e.symm⟩
    simp [coneSumWeights, top, this]

variable {Δ : Type} {Z : NameSampleSpace → Δ} (hi : Indep (fun ω α => E α ω) Z) {y y' : W.M.F}
include hi
theorem inner_boxAdd_eq_add (hy : FixX W Z y) (hy' : FixX W Z y') (a b : σ × Fin n → ℝ≥0) :
    HCone.ip (ζ E a ⊞₂ y) (ζ E b ⊞₂ y') = HCone.ip (ζ E a) (ζ E b) + HCone.ip y y' := by
  have norm : ∀ a {y}, FixX W Z y → HCone.nrm (ζ E a ⊞₂ y) ^ 2 = HCone.nrm (ζ E a) ^ 2 + HCone.nrm y ^ 2 := by
    intro a y hy
    have := h.prod E Z a 0 y 0 hE hi hy (fixed_zero₂ Z)
    rwa [zeta_zero h hE, box_zero] at this
  rw [HCone.ip, HCone.ip, HCone.ip, norm a hy, norm b hy', h.prod E Z a b y y' hE hi hy hy']
  ring
theorem box_prod (hy : FixX W Z y) (a b : σ × Fin n → ℝ≥0) : ζ E a ⊞₂ y ⊞₂ ζ E b = ζ E (a + b) ⊞₂ y := by
  have left := fun a => inner_boxAdd_eq_add h hE hi hy hy a
  have right := fun a b => inner_boxAdd_eq_add h hE hi hy (fixed_zero₂ Z) a b
  simp only [box_zero, coneInner_zero_right, add_zero] at right
  have add := inner_zeta_add_right₂ h hE (a + b) a b
  have sq : HCone.nrm (ζ E a ⊞₂ y ⊞₂ ζ E b) ^ 2 = HCone.nrm (ζ E (a + b) ⊞₂ y) ^ 2 := by
    rw [nrm_box_sq, ← coneInner_self, ← coneInner_self (_ ⊞₂ y), left, left, right, coneInner_self (ζ E (a + b)), h.add E a b hE,
      nrm_box_sq, coneInner_self]
    ring
  refine (eq_box ((sq_le_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 sq.ge) (le_of_eq ?_)).symm
  rw [sq, ← coneInner_self, left, left, right, add]
  ring
end Family

section One
variable {E : NameSampleSpace → ZMod (p ^ n)} (hE : Unif E)
include hE
theorem nrm_zeta_sq : HCone.nrm (zeta ζ E) ^ 2 = n * κ := by
  simpa [coneInner_self] using! inner_zeta_tops h (E := fun _ : Unit => E) (unif_unit hE) 1 1
theorem nrm_zeta : HCone.nrm (zeta ζ E) = √(n * κ) := by
  rw [← nrm_zeta_sq h hE, Real.sqrt_sq (nrm_nonneg _)]
theorem smul_zeta (g : GG) : g • zeta ζ E = zeta ζ (variableMap₂ g E) := h.equi _ _ g (unif_unit hE)
theorem fixed_zeta {Δ : Type} {Z : NameSampleSpace → Δ} (hZ : FunOf E Z) : FixX W Z (zeta ζ E) :=
  ⟨h.inX _ _ (unif_unit hE), Fix.mono (fun g hg => by rw [smul_zeta h hE, hg]) hZ⟩
theorem zeta_add_box_label {Δ : Type} {Z : NameSampleSpace → Δ} (hi : Indep E Z) (f : Δ → ZMod (p ^ n)) :
    zeta ζ (fun ω => E ω + f (Z ω)) ⊞₂ lab W l Z = zeta ζ E ⊞₂ lab W l Z := h.shift_invariant E Z f _ hE hi sum_top_le
theorem dist_zeta {E' : NameSampleSpace → ZMod (p ^ n)} (hE' : Unif E') :
    dist (zeta ζ E) (zeta ζ E') ≤ 4 * l * √(H fun ω => E ω - E' ω) := by
  refine (h.mod E E' _ hE hE').trans ?_
  have : ((∑ j, top n 1 j : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast sum_top_le
  gcongr
  exact mul_le_of_le_one_right l.2 this
theorem inner_zeta_label_pair {Δ : Type} {Z : NameSampleSpace → Δ} (hi : Indep E Z) (c : ℝ≥0) :
    HCone.ip (zeta ζ E) (lab W c (pair E Z)) = c * (n * κ₁) := by
  have := h.massF E Z (fun q => top n 1 q.2) hE hi
  rw [lab, one_smul, mass_top] at this
  rw [lab, coneInner_smul_right, ← this]
  rfl
end One

section Two
theorem box_zeta {E : Fin 2 → NameSampleSpace → ZMod (p ^ n)} (hE : Unif fun ω α => E α ω) :
    zeta ζ (E 0) ⊞₂ zeta ζ (E 1) = ζ E (coneSumWeights n 1) := by
  rw [← zeta_tops_single h hE, ← zeta_tops_single h hE, ← h.add E _ _ hE, ← tops_map_add]
  congr 2
  funext α
  fin_cases α <;> simp
theorem zeta_shear {A B : NameSampleSpace → ZMod (p ^ n)} (hu : Unif (pair A B)) :
    zeta ζ (fun ω => A ω + B ω) ⊞₂ zeta ζ B = zeta ζ A ⊞₂ zeta ζ B := by
  have h₁ : Unif fun ω α => ![A, B] α ω := unif_two.2 hu
  have h₂ : Unif fun ω α => ![fun ω => A ω + B ω, B] α ω := unif_two.2 (unif_add hu)
  refine (box_zeta h h₂).trans (Eq.trans ?_ (box_zeta h h₁).symm)
  rw [← h.shear ![A, B] (coneSumWeights n 1) 0 1 1 1 zero_ne_one isUnit_one h₁ fun _ => le_rfl]
  congr 1
  funext α
  fin_cases α <;> simp
end Two

end AbcFoundations.Heights.CarryModel
