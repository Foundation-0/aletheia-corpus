module

public import AbcConjecture.Foundations.HadamardValuedLattices.LatticeChains
import AbcConjecture.Foundations.Preliminaries.Probability.Antitone
import AbcConjecture.Foundations.Preliminaries.Convex.MidpointConvex

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace AbcFoundations
namespace Chain
open ValLat ShiftLat
variable {L : Type*} [Lattice L] [ShiftLat L] (F G H : Chain L)

theorem zero_le_ell (r : ℝ) : 0 ≤ ell F G r := rel_nonneg _ _

theorem ell_anti : Antitone (ell F G) := fun _ _ h => rel_anti_right _ (G.shift_mono h)

theorem ell_add_le (r r' : ℝ) : ell F H (r + r') ≤ ell F G r + ell G H r' := by
  have := rel_triangle F.pt (ShiftLat.shift r G.pt) (ShiftLat.shift (r + r') H.pt)
  rwa [shift_add, rel_shift, ← shift_add] at this

theorem ell_neg (r : ℝ) : ell F G (-r) = ell G F r + (F.vol - G.vol) + r * rank L := by
  have h := val_sub_val F.pt (ShiftLat.shift (-r) G.pt)
  have back : ShiftLat.shift r (ShiftLat.shift (-r) G.pt) = G.pt := by rw [shift_comm, shift_neg_shift]
  rw [val_shift, ← rel_shift r (ShiftLat.shift (-r) G.pt), back] at h
  simp only [ell, vol]
  linarith

theorem ell_self_of_nonneg {r : ℝ} (hr : 0 ≤ r) : ell F F r = 0 := rel_of_le (F.chain r hr)

theorem ell_sub_le {r r' : ℝ} (h : r ≤ r') : ell F G r - ell F G r' ≤ (r' - r) * rank L := by
  have h₁ := ell_add_le F G G r' (-(r' - r))
  rw [ell_neg, ell_self_of_nonneg G (sub_nonneg.2 h), show r' + -(r' - r) = r by ring] at h₁
  linarith

theorem continuous_ell : Continuous (ell F G) := by
  refine (LipschitzWith.of_le_add_mul' (rank L) fun r r' => ?_).continuous
  have pos : 0 ≤ rank L * dist r r' := mul_nonneg rank_nonneg dist_nonneg
  rcases le_total r r' with h | h
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h)]
    linarith [ell_sub_le F G h]
  · linarith [ell_anti F G h]

theorem two_increasing {β β' γ γ' : ℝ} (hβ : β ≤ β') (hγ : γ ≤ γ') :
    val (ShiftLat.shift β F.pt ⊓ ShiftLat.shift γ' G.pt) + val (ShiftLat.shift β' F.pt ⊓ ShiftLat.shift γ G.pt) ≤
    val (ShiftLat.shift β' F.pt ⊓ ShiftLat.shift γ' G.pt) + val (ShiftLat.shift β F.pt ⊓ ShiftLat.shift γ G.pt) := by
  have hF := F.shift_mono hβ
  have hG := G.shift_mono hγ
  rw [← modular, inf_inf_inf_comm, inf_eq_left.2 hF, inf_eq_right.2 hG]
  exact add_le_add_left (val_mono (sup_le (inf_le_inf_right _ hF) (inf_le_inf_left _ hG))) _

theorem val_shift_inf_shift (β γ : ℝ) : val (ShiftLat.shift β F.pt ⊓ ShiftLat.shift γ G.pt) =
    F.vol + β * rank L - ell F G (γ - β) := by
  rw [ell, ← rel_shift β, ← shift_add, add_sub_cancel, rel, val_shift, vol, sub_sub_cancel]

theorem convexOn_ell : ConvexOn ℝ univ (ell F G) := by
  refine convexOn_univ_of_midpoint (continuous_ell F G) fun r h pos => ?_
  have := two_increasing F G pos (le_add_of_nonneg_right pos : r ≤ r + h)
  simp only [val_shift_inf_shift, sub_zero, add_sub_cancel_right] at this
  linarith

theorem integrableOn_ell_mul {φ : ℝ → ℝ} (h : IntegrableOn φ (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r => φ (t * r)) (Ioi 0) :=
  (integrableOn_Ioi_comp_mul_left_iff φ 0 ht).2 (by rwa [mul_zero])

theorem integrableOn_ell_Ioi : IntegrableOn (ell F G) (Ioi 0) := by
  have half : (0:ℝ) < 1 / 2 := one_half_pos
  refine ((integrableOn_ell_mul F.fin₁ half).add (integrableOn_ell_mul G.fin₂ half)).mono_nonneg
    (continuous_ell F G).aestronglyMeasurable (.of_forall (zero_le_ell F G)) (.of_forall fun r => ?_)
  have := ell_add_le F o G (1 / 2 * r) (1 / 2 * r)
  rwa [← add_mul, add_halves, one_mul] at this

theorem tendsto_ell_atTop : Tendsto (ell F G) atTop (𝓝 0) :=
  tendsto_zero_of_antitone (ell_anti F G) (zero_le_ell F G) (integrableOn_ell_Ioi F G)

theorem tendsto_ell_atBot : Tendsto (fun r => ell F G r + r * rank L) atBot (𝓝 (F.vol - G.vol)) := by
  have := ((tendsto_ell_atTop G F).comp tendsto_neg_atBot_atTop).add_const (F.vol - G.vol)
  rw [zero_add] at this
  refine this.congr fun r => ?_
  have h := ell_neg F G (-r)
  rw [neg_neg] at h
  simp only [Function.comp, h]
  ring

theorem chainDist_nonneg : 0 ≤ cdist F G := Real.sqrt_nonneg _

theorem chainDist_sq : cdist F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (ell F G r + ell G F r) :=
  Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg (zero_le_ell F G r) (zero_le_ell G F r)))

theorem chainDist_sq_le {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (sum : t + t' = 1) :
    cdist F H ^ 2 ≤ cdist F G ^ 2 / t + cdist G H ^ 2 / t' := by
  have int : ∀ F G : Chain L, IntegrableOn (fun r => ell F G r + ell G F r) (Ioi 0) := fun F G =>
    (integrableOn_ell_Ioi F G).add (integrableOn_ell_Ioi G F)
  have scale : ∀ (F G : Chain L) {t : ℝ}, 0 < t →
      cdist F G ^ 2 / t = 2 * ∫ r in Ioi 0, (ell F G (t * r) + ell G F (t * r)) := fun F G t ht => by
    rw [integral_comp_mul_left_Ioi (fun r => ell F G r + ell G F r) 0 ht, mul_zero, chainDist_sq, smul_eq_mul]
    ring
  have i₁ := integrableOn_ell_mul (int F G) ht
  have i₂ := integrableOn_ell_mul (int G H) ht'
  rw [scale F G ht, scale G H ht', chainDist_sq, ← mul_add, ← integral_add i₁ i₂]
  refine mul_le_mul_of_nonneg_left (integral_mono (int F H) (i₁.add i₂) fun r => ?_) zero_le_two
  have h₁ := ell_add_le F G H (t * r) (t' * r)
  have h₂ := ell_add_le H G F (t' * r) (t * r)
  rw [← add_mul, sum, one_mul] at h₁
  rw [← add_mul, add_comm t', sum, one_mul] at h₂
  dsimp only
  linarith

theorem le_add_of_pos (h₁ : 0 < cdist F G) (h₂ : 0 < cdist G H) : cdist F H ≤ cdist F G + cdist G H := by
  have pos := add_pos h₁ h₂
  have := chainDist_sq_le F G H (div_pos h₁ pos) (div_pos h₂ pos) (by rw [← add_div, div_self pos.ne'])
  refine le_of_sq_le_sq (this.trans_eq ?_) pos.le
  field_simp

end Chain
end AbcFoundations
