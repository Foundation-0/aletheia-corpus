module

public import AbcConjecture.Foundations.Preliminaries.Chains.Lattice
import AbcConjecture.Foundations.HadamardValuedLattices.ChainGeodesics.Analysis

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace AbcFoundations.ChainGeodesics
open Chain ShiftLat ValLat
variable {L : Type*} [Lattice L] [ShiftLat L] (F G H : Chain L)

def cell (β γ : ℝ) : Chain L := (F.shift β).inf (G.shift γ)
def term (τ s : ℝ) : Chain L := cell F G (τ * s) (-(1 - τ) * s)
def stair (τ a δ : ℝ) : ℕ → Chain L
  | 0 => term F G τ a
  | k + 1 => (stair τ a δ k).sup (term F G τ (a + (k + 1) * δ))
def cut (s : ℝ) : ℝ := ((F.shift s).inf G).vol
def pot (τ s : ℝ) : ℝ :=
  dist H ((F.shift s).inf G) ^ 2 - 2 * (1 - τ) * (s * cut F G s - ∫ r in (0:ℝ)..s, cut F G r)

theorem cell_pt (β γ : ℝ) : (cell F G β γ).pt = ShiftLat.shift β F.pt ⊓ ShiftLat.shift γ G.pt := rfl

theorem cell_eq_shift (β γ : ℝ) : cell F G β γ = ((F.shift (β - γ)).inf G).shift γ :=
  Chain.ext (by simp only [cell_pt, shift_pt, inf_pt, OrderIso.map_inf, ← shift_add, add_sub_cancel])

theorem dist_cell_sq (β γ : ℝ) : dist H (cell F G β γ) ^ 2 = dist H ((F.shift (β - γ)).inf G) ^ 2 +
    2 * γ * (cut F G (β - γ) - H.vol) + γ ^ 2 * rank L := by
  rw [cell_eq_shift, dist_comm, dist_shift_sq, dist_comm, cut]

theorem dist_term_sq (τ s : ℝ) : dist H (term F G τ s) ^ 2 = dist H ((F.shift s).inf G) ^ 2 -
    2 * (1 - τ) * s * (cut F G s - H.vol) + ((1 - τ) * s) ^ 2 * rank L := by
  rw [term, dist_cell_sq, show τ * s - -(1 - τ) * s = s by ring]; ring

theorem cut_eq (s : ℝ) : cut F G s = G.vol - ell G F s := by
  simp only [cut, vol, ell, rel, inf_pt, shift_pt, inf_comm G.pt, sub_sub_cancel]

theorem shift_neg_inf (r : ℝ) : (F.shift (-r)).inf G = ((G.shift r).inf F).shift (-r) :=
  Chain.ext (by simp only [shift_pt, inf_pt, OrderIso.map_inf, shift_neg_shift, inf_comm])

theorem cut_neg (r : ℝ) : cut F G (-r) = cut G F r - r * rank L := by
  rw [cut, shift_neg_inf, vol_shift, cut]; ring

theorem monotone_cut : Monotone (cut F G) := fun _ _ h => val_mono (inf_le_inf_right _ (F.shift_mono h))

theorem continuous_cut : Continuous (cut F G) := continuous_vol.comp (continuous_shift_inf F G)

theorem continuous_staircase_pot (τ : ℝ) : Continuous (pot F G H τ) := by
  have h₁ := continuous_shift_inf F G
  have h₂ := continuous_cut F G
  have h₃ : Continuous fun s => ∫ r in (0:ℝ)..s, cut F G r :=
    continuous_iff_continuousAt.2 fun s => (h₂.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt
  unfold pot
  fun_prop

theorem continuous_dist_term_sq (τ : ℝ) : Continuous fun s => dist H (term F G τ s) ^ 2 := by
  have h₁ := continuous_shift_inf F G
  have h₂ := continuous_cut F G
  simp only [dist_term_sq]
  fun_prop

variable {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)

theorem term_le_stair (τ a δ : ℝ) {j k : ℕ} (h : j ≤ k) : (term F G τ (a + j * δ)).pt ≤ (stair F G τ a δ k).pt := by
  induction k, h using Nat.le_induction with
  | base =>
    rcases j with _ | j
    · simp [stair]
    · rw [Nat.cast_succ]; exact le_sup_right
  | succ k _ ih => exact ih.trans le_sup_left

theorem stair_le {τ a δ : ℝ} {k : ℕ} {x : L} (h : ∀ j ≤ k, (term F G τ (a + j * δ)).pt ≤ x) :
    (stair F G τ a δ k).pt ≤ x := by
  induction k with
  | zero => simpa [stair] using h 0 le_rfl
  | succ k ih => exact sup_le (ih fun j hj => h j (hj.trans k.le_succ)) (by simpa using h (k + 1) le_rfl)

include hτ

theorem stair_inf_term (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    (stair F G τ a δ k).inf (term F G τ (a + (k + 1) * δ)) =
      cell F G (τ * (a + k * δ)) (-(1 - τ) * (a + (k + 1) * δ)) := by
  have upper : (stair F G τ a δ k).pt ≤ ShiftLat.shift (τ * (a + k * δ)) F.pt := stair_le F G fun j hj =>
    inf_le_left.trans (F.shift_mono (by have := hτ.1; gcongr))
  refine Chain.ext (le_antisymm (inf_le_inf upper inf_le_right)
    (le_inf (le_trans ?_ (term_le_stair F G τ a δ le_rfl)) ?_))
  · exact inf_le_inf_left _ (G.shift_mono (by nlinarith [mul_nonneg (sub_nonneg.2 hτ.2) hδ]))
  · exact inf_le_inf_right _ (F.shift_mono (by nlinarith [mul_nonneg hτ.1 hδ]))

theorem step_le (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : dist H (term F G τ s) ^ 2 -
    dist H (cell F G (τ * (s - δ)) (-(1 - τ) * s)) ^ 2 ≤ pot F G H τ s - pot F G H τ (s - τ * δ) := by
  have t₀ : 0 ≤ τ * δ := mul_nonneg hτ.1 hδ
  have int := fun a b => (monotone_cut F G).intervalIntegrable (μ := volume) (a := a) (b := b)
  have low : ∫ _ in (s - τ * δ)..s, cut F G (s - τ * δ) ≤ ∫ r in (s - τ * δ)..s, cut F G r :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (int ..) fun r hr => monotone_cut F G hr.1
  rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul,
    ← intervalIntegral.integral_interval_sub_left (int 0 s) (int 0 _)] at low
  rw [dist_term_sq, dist_cell_sq, show τ * (s - δ) - -(1 - τ) * s = s - τ * δ by ring, pot, pot]
  nlinarith [mul_le_mul_of_nonneg_left low (sub_nonneg.2 hτ.2)]

theorem dist_stair_sq_le (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    dist H (stair F G τ a δ k) ^ 2 ≤ dist H (term F G τ a) ^ 2 +
      ∑ j ∈ Finset.range k, (pot F G H τ (a + (j + 1) * δ) - pot F G H τ (a + (j + 1) * δ - τ * δ)) := by
  induction k with
  | zero => simp [stair]
  | succ k ih =>
    have sub := dist_sq_submodular H (stair F G τ a δ k) (term F G τ (a + (k + 1) * δ))
    have step := step_le F G H hτ (a + (k + 1) * δ) hδ
    rw [show a + (k + 1) * δ - δ = a + k * δ by ring] at step
    rw [stair_inf_term F G hτ a hδ] at sub
    rw [Finset.sum_range_succ, stair]
    linarith

theorem rel_term_le (s t : ℝ) : rel (term F G τ s).pt (term F G τ t).pt ≤ |s - t| * rank L := by
  have h₁ := (rel_mono_left (inf_le_left : (term F G τ s).pt ≤ _) _).trans (rel_shift_shift_le F (τ * s) (τ * t))
  have h₂ := (rel_mono_left (inf_le_right : (term F G τ s).pt ≤ _) _).trans
    (rel_shift_shift_le G (-(1 - τ) * s) (-(1 - τ) * t))
  rw [← mul_sub, abs_mul, abs_of_nonneg hτ.1] at h₁
  rw [← mul_sub, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.2 hτ.2)] at h₂
  exact (rel_inf_right_le ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))

omit hτ

theorem bound_eq (τ c : ℝ) : dist H (term F G τ (-c)) ^ 2 + τ * (pot F G H τ c - pot F G H τ (-c)) =
    (1 - τ) * dist H ((G.shift c).inf F) ^ 2 + τ * dist H ((F.shift c).inf G) ^ 2 - τ * (1 - τ) *
      (2 * (((∫ r in (0:ℝ)..c, ell F G r) - c * ell F G c) + ((∫ r in (0:ℝ)..c, ell G F r) - c * ell G F c))) := by
  have right : ∀ F G : Chain L, ∫ r in (0:ℝ)..c, cut F G r = c * G.vol - ∫ r in (0:ℝ)..c, ell G F r := fun F G => by
    simp only [cut_eq]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (antitone_ell G F).intervalIntegrable]
    simp
  have left : ∫ r in (0:ℝ)..(-c), cut F G r = c ^ 2 / 2 * rank L - ∫ r in (0:ℝ)..c, cut G F r := by
    have flip := intervalIntegral.integral_comp_neg (a := 0) (b := c) (cut F G)
    simp only [cut_neg] at flip
    rw [intervalIntegral.integral_sub (monotone_cut G F).intervalIntegrable
      ((continuous_mul_const (rank L)).intervalIntegrable ..), intervalIntegral.integral_mul_const,
      integral_id, neg_zero, intervalIntegral.integral_symm 0 (-c)] at flip
    linarith
  have far : dist H ((F.shift (-c)).inf G) ^ 2 =
      dist H ((G.shift c).inf F) ^ 2 - 2 * c * (cut G F c - H.vol) + c ^ 2 * rank L := by
    rw [shift_neg_inf, dist_comm, dist_shift_sq, dist_comm, cut]; ring
  rw [dist_term_sq, pot, pot, far, left, right, right, cut_neg, cut_eq, cut_eq]
  ring

theorem tendsto_bound (τ : ℝ) :
    Tendsto (fun c => dist H (term F G τ (-c)) ^ 2 + τ * (pot F G H τ c - pot F G H τ (-c))) atTop
      (𝓝 ((1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2)) := by
  have tail := fun F G : Chain L => tendsto_integral_sub_mul (antitone_ell F G) (ell_nonneg F G) (integrableOn_ell F G)
  have near := fun F G : Chain L => (tendsto_const_nhds (x := H).dist (tendsto_shift_inf F G)).pow 2
  simp only [bound_eq]
  rw [dist_sq F G, integral_add (integrableOn_ell F G) (integrableOn_ell G F)]
  exact (((near G F).const_mul _).add ((near F G).const_mul _)).sub
    ((((tail F G).add (tail G F)).const_mul 2).const_mul _)

end AbcFoundations.ChainGeodesics
