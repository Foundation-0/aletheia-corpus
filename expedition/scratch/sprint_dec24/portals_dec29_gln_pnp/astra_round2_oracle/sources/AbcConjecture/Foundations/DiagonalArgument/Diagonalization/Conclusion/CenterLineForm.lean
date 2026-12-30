module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Conclusion.RankBound
public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Defs

@[expose] public section

namespace AbcFoundations.Diagonal.CenterLineConclusion
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Fintype (card)
noncomputable section
variable {𝓛 : CellLayout}

lemma card_strandState : card 𝓛.StrandState = 2 ^ (card 𝓛.StrandWordIndex * 2 ^ 𝓛.l * 2 ^ 𝓛.T) := by
  simp [pow_mul]

lemma card_Gm : card 𝓛.IndexBitsAndBus = 2 ^ ((𝓛.k₀ + card 𝓛.Bus * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) := by
  simp [pow_mul]

lemma cell_nrm {D mw : ℕ} {E : (𝓛.WindowVariable → F) → WeightRing} (hE : ∀ z, nrm D (E z) ≤ 2 ^ mw) (x : Bits 𝓛.T → 𝓛.Cv → F) :
    nrm D (𝓛.cell (allW E) x) ≤ 2 ^ (card 𝓛.Wc * (card 𝓛.Sl * 2 ^ (𝓛.l + 1) + mw) * 2 ^ 𝓛.T) := by
  have hc : card (Bits 𝓛.T → (𝓛.Wc × 𝓛.Sl) × Bits (𝓛.l + 1) → F) ≤
      2 ^ (card 𝓛.Wc * card 𝓛.Sl * 2 ^ (𝓛.l + 1) * 2 ^ 𝓛.T) := by simp [pow_mul]
  refine nrm_le_pow_mono (nrm_sum_le_pow hc fun sl => nrm_mul_le_pow (a := 0) (nrm_sign_le_pow (IsSignOrZero.ind _))
    (nrm_mul_le_pow (a := 0) (nrm_sign_le_pow (IsSignOrZero.ind _))
      (nrm_prod_le_pow fun g => nrm_prod_le_pow fun j => hE _))) (le_of_eq ?_)
  simp only [Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin]
  ring

lemma variablesInRange_cell {i : ℕ} {E : (𝓛.WindowVariable → F) → WeightRing} (hE : ∀ z, VariablesInRange 0 i (E z)) (x : Bits 𝓛.T → 𝓛.Cv → F) :
    VariablesInRange 0 i (𝓛.cell (allW E) x) :=
  VariablesInRange.sum fun _ _ => (IsSignOrZero.ind _).ep.mul ((IsSignOrZero.ind _).ep.mul (VariablesInRange.prod fun _ _ => VariablesInRange.prod fun _ _ => hE _))

abbrev Cells (𝓛 : CellLayout) :=
  Fin (𝓛.H + 1) → (Bits 𝓛.T → 𝓛.Cv → F) → (Bits 𝓛.T → 𝓛.CellFaceIndex → F) → (Bits 𝓛.T → 𝓛.CellFaceIndex → F) → WeightRing

variable {x : ℕ} (P : Prog 𝓛 x) (w : Bits 𝓛.T × Fin 𝓛.qa → BitWord (𝓛.l + 1)) (h : ℕ)

def leftEnd (γ : 𝓛.IndexBitsAndBus) (x s : 𝓛.StrandState) : WeightRing := start h * (ind (P.good fun g k => γ g (.inl k)) *
  ((P.plan fun g k => γ g (.inl k)).busRemainderWeight γ w * (P.plan fun g k => γ g (.inl k)).endMover 0 γ x s))
def rightEnd (γ : 𝓛.IndexBitsAndBus) (x s : 𝓛.StrandState) : WeightRing := (P.plan fun g k => γ g (.inl k)).endMover 1 γ x s

lemma start_form (Ce : Cells 𝓛) (xl xr : 𝓛.StrandState) : start h * P.form w Ce xl xr =
    line 𝓛.cutAt (leftEnd P w h) (rightEnd P) (fun c z => Ce c ((P.plan fun g k => z.1 g (.inl k)).cv c z)) xl xr :=
  mul_line ..

lemma rightEnd_sign (γ : 𝓛.IndexBitsAndBus) (x s : 𝓛.StrandState) : IsSignOrZero (rightEnd P γ x s) := IsSignOrZero.ind _

lemma variablesInRange_leftEnd {i : ℕ} (hi : 1 ≤ i) (γ : 𝓛.IndexBitsAndBus) (x s : 𝓛.StrandState) : VariablesInRange 0 i (leftEnd P w h γ x s) :=
  ((variablesInRange_start h).mono le_rfl hi).mul ((IsSignOrZero.ind _).mul ((IsSignOrZero.ind _).mul (IsSignOrZero.ind _))).ep

lemma leftEnd_nrm {D m : ℕ} (hD : 0 < D) (hm : h / D + 1 ≤ m) (γ : 𝓛.IndexBitsAndBus) (x s : 𝓛.StrandState) :
    nrm D (leftEnd P w h γ x s) ≤ 2 ^ m :=
  nrm_mul_sign (nrm_le_pow_mono (start_nrm hD h) hm) ((IsSignOrZero.ind _).mul ((IsSignOrZero.ind _).mul (IsSignOrZero.ind _)))

variable {Fr : Frame} {i k c m g r : ℕ} {Ce Ce' : Cells 𝓛}

lemma form_near (H : ∀ j, RewritesAtCenter Fr h (i + j.1 * k) k c (Ce j) (Ce' j)) (hi : 1 ≤ i) (hr : i + (𝓛.H + 1) * k ≤ r)
    (e : ∀ j z a b, VariablesInRange 0 i (Ce j z a b)) (e' : ∀ j z a b, VariablesInRange 0 (i + j.1 * k + k) (Ce' j z a b))
    (n : ∀ j z a b, nrm Fr.D (Ce j z a b) ≤ 2 ^ m) (n' : ∀ j z a b, nrm Fr.D (Ce' j z a b) ≤ 2 ^ m)
    (hm : h / Fr.D + 1 ≤ m) (hΓ : card 𝓛.IndexBitsAndBus ≤ 2 ^ g) (hS : card 𝓛.StrandState ≤ 2 ^ g) (hc : (𝓛.H + 3) * (g + m) ≤ c) :
    Near Fr.s h ((𝓛.H + 1) * k) (((𝓛.H + 1) * k : ℕ) * (Fr.ρ h r * card 𝓛.IndexBitsAndBus * card 𝓛.StrandState / 2 ^ Fr.Δ))
      (fun xl xr => kept Fr.H i (start h * P.form w Ce xl xr))
      fun xl xr => kept Fr.H (i + (𝓛.H + 1) * k) (start h * P.form w Ce' xl xr) := by
  simp only [start_form]
  obtain ⟨Dm, d1, d2⟩ := line_near 𝓛.cutAt (leftEnd P w h) (rightEnd P) _ _
    (fun j => rw_comp (H j) fun z : 𝓛.IndexBitsAndBus × 𝓛.CellVariable × 𝓛.CellVariable => (P.plan fun g k => z.1 g (.inl k)).cv j z)
    (variablesInRange_leftEnd P w h hi) (fun _ _ _ => (rightEnd_sign ..).ep) (fun _ _ _ _ => e _ _ _ _)
    (fun _ _ _ _ => (e' _ _ _ _).mono le_rfl (le_of_eq (by ring))) (leftEnd_nrm P w h Fr.D_pos hm)
    (fun _ _ _ => nrm_sign_le_pow (rightEnd_sign ..)) (fun _ _ _ _ => n _ _ _ _) (fun _ _ _ _ => n' _ _ _ _) hΓ hS hc
  refine ⟨Dm, d1.trans ?_, d2⟩
  rw [← mul_div_assoc, ← mul_assoc, ← mul_assoc, Nat.cast_mul]
  gcongr
  exact rho_mono Fr h hr

lemma form_trunc (hi : 1 ≤ i) (e : ∀ j z a b, VariablesInRange 0 i (Ce j z a b)) (n : ∀ j z a b, nrm Fr.D (Ce j z a b) ≤ 2 ^ m)
    (hm : h / Fr.D + 1 ≤ m) (hΓ : card 𝓛.IndexBitsAndBus ≤ 2 ^ g) (hS : card 𝓛.StrandState ≤ 2 ^ g)
    (hc : (𝓛.H + 3) * (g + m) + Fr.s ≤ Fr.H i) (xl xr : 𝓛.StrandState) :
    Cong (1 / 2 ^ Fr.s) (kept Fr.H i (start h * P.form w Ce xl xr))
      (kept Fr.H (i + 1) (start h * P.form w Ce xl xr)) := by
  rw [start_form]
  exact trunc ((variablesInRange_line _ (variablesInRange_leftEnd P w h hi) (fun _ _ _ => (rightEnd_sign ..).ep) (fun _ _ _ _ => e _ _ _ _)
    xl xr).mono le_rfl i.le_succ) (line_nrm _ (leftEnd_nrm P w h Fr.D_pos hm)
    (fun _ _ _ => nrm_sign_le_pow (rightEnd_sign ..)) (fun _ _ _ _ => n _ _ _ _) hΓ hS xl xr) hc

end
end AbcFoundations.Diagonal.CenterLineConclusion
