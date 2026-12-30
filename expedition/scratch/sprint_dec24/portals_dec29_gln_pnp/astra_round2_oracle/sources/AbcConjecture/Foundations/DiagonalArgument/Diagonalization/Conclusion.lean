module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Layout
public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Balancing
public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.SimulatingNet
public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.ExponentCounting
public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.CellRewriting
import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Conclusion.Inputs
import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Conclusion.CenterLineForm

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure EndP (𝓛 : CellLayout) (V : Val) (Fr : Frame) (p : BoxParameters)
    (y k₀ k₁ r h h₀ x cψ c₁ c m mw g m₁ m₃ b w sS : ℕ) : Prop where
  hr : r = 1 + k₀ + (𝓛.H + 1) * k₁ + 1 + (𝓛.H + 1) * p.ep
  hh : h = h₀ * 2 ^ 𝓛.T + 1
  H0 : Fr.H 0 = h
  H1 : Fr.H (1 + k₀ + (𝓛.H + 1) * k₁) = h
  H2 : Fr.H (r - 1) = h
  Hw : ∀ j, Fr.H j < 2 ^ w
  ok : V.IsBoundedValues Fr.D 0 r
  b1 : card V.Tb * 2 ^ V.a ≤ 2 ^ b
  b2 : 2 * Fr.D < 2 ^ b
  cells : 𝓛.H + 1 ≤ 2 ^ 𝓛.b
  T0 : 10 ^ 8 ≤ 𝓛.T
  bT : 𝓛.b ≤ 𝓛.T
  x1 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.CellControlIndex + 1) + (cψ + 1) * (card 𝓛.StrandWordIndex + 1)) * 𝓛.T ^ 5 ≤ x
  x2 : x ≤ 2 ^ 𝓛.T
  faces : p.S ≤ card 𝓛.CellFaceIndex
  size : 20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * (p.s + card 𝓛.CellFaceIndex) +
    10 ^ 4 * 2 ^ 𝓛.l * ((cψ + 𝓛.l + 𝓛.H + 2) * card 𝓛.StrandWordIndex + (𝓛.l + 2) * card 𝓛.Bus) ≤ sS
  w1 : (10 ^ 5 * (sS + 2 ^ b) * (b + 1) ^ 3 + 1) * 2 ^ (b + 𝓛.T) + Fr.D < 2 ^ w
  net : 10 ^ 7 * (10 ^ 5 * (sS + 2 ^ b) * (b + 1) ^ 4 + r * (𝓛.T + r + 1) * (w + r + 1) + h₀ + card 𝓛.CopyInputBit + 𝓛.T) ≤ y
  adv : 3 * x * 𝓛.T ^ 2 + (𝓛.H + 1) * p.α + 𝓛.T ≤ 2 ^ (𝓛.l + 1) * 𝓛.qa
  c1 : h / Fr.D + 1 ≤ c₁
  g1 : (𝓛.k₀ + card 𝓛.Bus * 2 ^ (𝓛.l + 1) + card 𝓛.StrandWordIndex * 2 ^ 𝓛.l) * 2 ^ 𝓛.T ≤ g
  m11 : card 𝓛.Wc * (card 𝓛.Sl * 2 ^ (𝓛.l + 1) + mw) * 2 ^ 𝓛.T + m₃ ≤ m₁
  m12 : (𝓛.H + 3) * (g + m₁) ≤ c
  m31 : (m + p.cm) * 2 ^ 𝓛.T + h / Fr.D + 1 ≤ m₃
  m32 : (𝓛.H + 4) * (g + m₃) + Fr.s ≤ h
  acc : 64 * r * 2 ^ (card 𝓛.StrandWordIndex * 2 ^ 𝓛.l * 2 ^ 𝓛.T) ≤ 2 ^ Fr.s
  gain : 4 * r * (2 * (Fr.D * h) + 1) ^ r * 2 ^ ((𝓛.k₀ + card 𝓛.Bus * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) *
    (h + r + card 𝓛.StrandWordIndex * 2 ^ 𝓛.l * 2 ^ 𝓛.T + 9) < 2 ^ Fr.Δ

section
open CenterLineConclusion
variable {𝓛 : CellLayout} {V : Val} {Fr : Frame} {p : BoxParameters} {y k₀ k₁ r h h₀ x cψ c₁ c m mw g m₁ m₃ b w sS : ℕ}
  (n : EndP 𝓛 V Fr p y k₀ k₁ r h h₀ x cψ c₁ c m mw g m₁ m₃ b w sS)
include n

private lemma EndP.net_U (hψ : 𝓛.IsValidPlacement) (hn : 𝓛.PsiNet cψ)
    {Bx : Fin (𝓛.H + 1) → (Bits 𝓛.T → 𝓛.Cv ⊕ Bool × 𝓛.CellFaceIndex → F) → WeightRing}
    (hB : ∀ j, IsSingleAdviceNet (p.s + card 𝓛.CellFaceIndex) p.α (Bx j)) :
    ∃ U : (Bits 𝓛.T → 𝓛.CopyInputBit → F) → WeightRing, @HasCoverNet Val.nil _ _ y U ∧ ∀ Pr : Prog 𝓛 x, ∃ δ : AdviceBitIndex 𝓛, ∀ xl xr,
      kept Fr.H 1 (start h * U (input δ xl xr)) = ind (xl = xr) / 2 +
        kept Fr.H r (start h * Pr.form (words δ) (fun j z a b => Bx j (join z a b)) xl xr) := by
  have hSim := (sim_net hψ hn n.cells n.T0 n.bT n.x1 n.x2 Bx hB).mono n.size le_rfl fun _ _ => rfl
  obtain ⟨Ψ, hΨ, hval⟩ := counter (by rw [n.hr]; omega) (n.H0.trans n.hh) (n.H2.trans n.H0.symm) n.Hw n.w1
    (by have := n.b2; omega) (compile n.ok n.b1 n.b2 hSim)
  obtain ⟨U, hU, hδ⟩ := exists_net (h₀ := h₀) (y := y) hΨ n.adv (by
    have h1 := n.net
    have h2 := n.T0
    rw [mul_assoc _ _ (b + 1), ← pow_succ, show 3 + 1 = 4 from rfl]
    omega)
  refine ⟨U, hU, fun Pr => (hδ Pr).imp fun δ H xl xr => ?_⟩
  have h0 := kept_start (H := Fr.H) (by rw [n.H0, n.hh]; omega)
  have h1 := hval Pr (input δ xl xr)
  simp only [gatheredWords_input, half_input, ite_true, one_ne_zero, ite_false] at h1
  rw [n.H0] at h0 h1
  rw [H, start, h0, Int.cast_add, h1, n.hh, pow_succ]
  by_cases q : xl = xr
  · simp [q]; field_simp
  · simp [q]

private lemma EndP.split {E : (𝓛.WindowVariable → F) → WeightRing} (hψ : 𝓛.IsValidPlacement) {U : (Bits 𝓛.T → 𝓛.CopyInputBit → F) → WeightRing} {Pr : Prog 𝓛 x}
    (H : ∀ L : (Bits 𝓛.T → 𝓛.CopyInputBit → F) → WeightRing, (∀ z, VariablesInRange 0 1 (L z)) → ∑ z, nrm Fr.D (L z) ≤ 2 ^ c₁ →
      Cong (2 * k₀ / 2 ^ Fr.s) (kept Fr.H 1 (∑ z, L z * U z))
        (kept Fr.H (1 + k₀) (∑ z, L z * ∑ κ, ind (Pr.good κ) * (Pr.plan κ).val E (𝓛.gatheredWords z))))
    (δ : AdviceBitIndex 𝓛) (xl xr : 𝓛.StrandState) :
    Cong (2 * k₀ / 2 ^ Fr.s) (kept Fr.H 1 (start h * U (input δ xl xr))) (kept Fr.H (1 + k₀)
      (start h * Pr.form (words δ) (fun _ z a b => 𝓛.cell (allW E) z * ind (a = b)) xl xr)) := by
  have h1 := H (fun z => ind (z = input δ xl xr) * start h) (fun z => (IsSignOrZero.ind _).ep.mul (variablesInRange_start h)) (by
    rw [Fintype.sum_eq_single (input δ xl xr) fun z hz => by simp [hz]]
    simpa using nrm_le_pow_mono (start_nrm Fr.D_pos h) n.c1)
  simp only [mul_assoc, sum_ind'] at h1
  have hl := half_input δ xl xr 0
  have hr := half_input δ xl xr 1
  simp only [ite_true, one_ne_zero, ite_false] at hl hr
  rw [layout Pr hψ n.cells, gatheredWords_input] at h1
  change Cong _ _ (kept _ _ (_ * Pr.form _ _ (𝓛.half 0 _) (𝓛.half 1 _))) at h1
  rwa [hl, hr] at h1
end

open CenterLineConclusion in
theorem ending {𝓛 : CellLayout} {V : Val} {Fr : Frame} {p : BoxParameters} {y k₀ k₁ r h h₀ x cψ c₁ c m mw g m₁ m₃ b w sS : ℕ}
    (n : EndP 𝓛 V Fr p y k₀ k₁ r h h₀ x cψ c₁ c m mw g m₁ m₃ b w sS) {E : (𝓛.WindowVariable → F) → WeightRing} (hψ : 𝓛.IsValidPlacement)
    (hn : 𝓛.PsiNet cψ) (hE : ∀ z, nrm Fr.D (E z) ≤ 2 ^ mw ∧ VariablesInRange 0 (1 + k₀) (E z))
    (outer : ∀ f : (Bits 𝓛.T → 𝓛.CopyInputBit → F) → WeightRing, @HasCoverNet Val.nil _ _ y f →
      ∃ Pr : Prog 𝓛 x, ∀ L : (Bits 𝓛.T → 𝓛.CopyInputBit → F) → WeightRing, (∀ z, VariablesInRange 0 1 (L z)) → ∑ z, nrm Fr.D (L z) ≤ 2 ^ c₁ →
        Cong (2 * k₀ / 2 ^ Fr.s) (kept Fr.H 1 (∑ z, L z * f z))
          (kept Fr.H (1 + k₀) (∑ z, L z * ∑ κ, ind (Pr.good κ) * (Pr.plan κ).val E (𝓛.gatheredWords z))))
    (cells : ∀ j : Fin (𝓛.H + 1),
      IsValidCell Fr 𝓛 E h (1 + k₀ + j * k₁) k₁ c m (1 + k₀ + (𝓛.H + 1) * k₁ + 1) r p) : False := by
  choose mid hRw hmid hBox using cells
  have hj : ∀ (j : Fin (𝓛.H + 1)) (k : ℕ), j * k + k ≤ (𝓛.H + 1) * k := fun j k => by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k j.2
  have hr := n.hr
  choose Bx hB hBn hBRw using fun j : Fin (𝓛.H + 1) =>
    (hBox j (1 + k₀ + (𝓛.H + 1) * k₁ + 1 + j * p.ep) (by omega) (by have := hj j p.ep; omega)).pad 𝓛.CellFaceIndex n.faces
  obtain ⟨U, hU, hδ⟩ := n.net_U hψ hn hB
  obtain ⟨Pr, hPr⟩ := outer U hU
  obtain ⟨δ, hδ⟩ := hδ Pr
  have g1 := n.g1
  have m11 := n.m11
  have m31 := n.m31
  have m32 := n.m32
  rw [add_mul] at g1 m31
  have m33 : m * 2 ^ 𝓛.T + p.cm * 2 ^ 𝓛.T ≤ m₃ := le_of_add_le_left (le_of_add_le_left m31)
  have hΓ : card 𝓛.IndexBitsAndBus ≤ 2 ^ g := card_Gm.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hS : card 𝓛.StrandState ≤ 2 ^ g := card_strandState.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hh : (𝓛.H + 3) * (g + m₃) + m₃ + Fr.s ≤ h := by
    rw [show 𝓛.H + 4 = 𝓛.H + 3 + 1 from rfl, add_mul (𝓛.H + 3)] at m32; omega
  have midn : ∀ j z (a b : Bits 𝓛.T → 𝓛.CellFaceIndex → F), nrm Fr.D (mid j z * ind (a = b)) ≤ 2 ^ m₃ := fun j z a b =>
    nrm_mul_sign (nrm_le_pow_mono (hmid j z).1 (by omega)) (IsSignOrZero.ind _)
  have mide : ∀ j z (a b : Bits 𝓛.T → 𝓛.CellFaceIndex → F), VariablesInRange 0 (1 + k₀ + j.1 * k₁ + k₁) (mid j z * ind (a = b)) :=
    fun j z a b => (hmid j z).2.mul (IsSignOrZero.ind _).ep
  have phase₁ := form_near Pr (words δ) h (r := r) (fun j => rw_faces (hRw j)) (by omega) (by omega)
    (fun j z a b => (variablesInRange_cell (fun z => (hE z).2) z).mul (IsSignOrZero.ind _).ep) mide
    (fun j z a b => nrm_mul_sign (nrm_le_pow_mono (cell_nrm (fun z => (hE z).1) z) (by omega)) (IsSignOrZero.ind _))
    (fun j z a b => nrm_le_pow_mono (midn j z a b) (by omega)) (by omega) hΓ hS n.m12
  have pure := form_trunc Pr (words δ) h (i := 1 + k₀ + (𝓛.H + 1) * k₁) (by omega)
    (fun j z a b => (mide j z a b).mono le_rfl (by have := hj j k₁; omega)) midn (by omega) hΓ hS
    (by rw [n.H1]; omega)
  have phase₂ := form_near Pr (words δ) h (r := r) (fun j => hBRw j ((𝓛.H + 3) * (g + m₃)) (by omega)) (by omega)
    hr.ge (fun j z a b => (mide j z a b).mono le_rfl (by have := hj j k₁; omega)) (fun j z a b => (hBn j _).2) midn
    (fun j z a b => nrm_le_pow_mono (hBn j _).1 (by omega)) (by omega) hΓ hS le_rfl
  rw [← hr] at phase₂
  obtain ⟨A, hA, ha, hc⟩ := half_id_near (r := r) (fun xl xr => hδ xl xr ▸ n.split hψ hPr δ xl xr) phase₁ pure phase₂
    (by omega)
  refine not_half_id (R := 4 * r * (2 * (Fr.D * h) + 1) ^ r * card 𝓛.IndexBitsAndBus) card_strandState A (hA.trans ?_) ha hc n.acc
    (card_Gm (𝓛 := 𝓛) ▸ n.gain)
  have hk : (((𝓛.H + 1) * k₁ : ℕ) : ℝ) + ((𝓛.H + 1) * p.ep : ℕ) ≤ 2 * r := by exact_mod_cast (by omega)
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right hk (by unfold Frame.ρ; positivity)).trans_eq ?_
  unfold Frame.ρ
  push_cast
  ring

end
end AbcFoundations.Diagonal
