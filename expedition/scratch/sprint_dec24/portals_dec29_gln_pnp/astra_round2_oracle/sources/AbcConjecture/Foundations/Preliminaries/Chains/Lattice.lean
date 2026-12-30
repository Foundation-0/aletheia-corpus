module

public import AbcConjecture.Foundations.HadamardValuedLattices.ChainMetric
public import AbcConjecture.Foundations.Preliminaries.ValuedLattices.Inequalities

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace AbcFoundations
namespace Chain
open ShiftLat ValLat
variable {L : Type*} [Lattice L] [ShiftLat L]

theorem ell_nonneg (F G : Chain L) (r : ℝ) : 0 ≤ ell F G r := rel_nonneg ..

theorem antitone_ell (F G : Chain L) : Antitone (ell F G) := fun _ _ h => rel_anti_right _ (G.shift_mono h)

theorem dist_sq (F G : Chain L) : dist F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (ell F G r + ell G F r) := by
  rw [dist_def, Real.sq_sqrt]
  exact mul_nonneg two_pos.le (integral_nonneg fun r => add_nonneg (ell_nonneg ..) (ell_nonneg ..))

theorem shift_mono_of_chain {a : L} (ha : ∀ s, 0 ≤ s → a ≤ ShiftLat.shift s a) :
    Monotone fun s => ShiftLat.shift s a := fun s t h => by
  have := (ShiftLat.shift s).monotone (ha (t - s) (sub_nonneg.2 h))
  rwa [← shift_add, add_sub_cancel] at this

theorem integrableOn_rel_of_le (x : L) {a : L} (ha : ∀ s, 0 ≤ s → a ≤ ShiftLat.shift s a) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (h : ∀ r, rel x (ShiftLat.shift r a) ≤ f r) :
    IntegrableOn (fun r => rel x (ShiftLat.shift r a)) (Ioi 0) := by
  have anti : Antitone fun r => rel x (ShiftLat.shift r a) := fun _ _ h => rel_anti_right _ (shift_mono_of_chain ha h)
  exact Integrable.mono' hf anti.measurable.aestronglyMeasurable
    (ae_of_all _ fun r => by rw [Real.norm_of_nonneg (rel_nonneg ..)]; exact h r)

theorem inf_chain (F G : Chain L) (s : ℝ) (hs : 0 ≤ s) : F.pt ⊓ G.pt ≤ ShiftLat.shift s (F.pt ⊓ G.pt) := by
  rw [OrderIso.map_inf]; exact inf_le_inf (F.chain s hs) (G.chain s hs)

theorem sup_chain (F G : Chain L) (s : ℝ) (hs : 0 ≤ s) : F.pt ⊔ G.pt ≤ ShiftLat.shift s (F.pt ⊔ G.pt) := by
  rw [OrderIso.map_sup]; exact sup_le_sup (F.chain s hs) (G.chain s hs)

def inf (F G : Chain L) : Chain L where
  pt := F.pt ⊓ G.pt
  chain := inf_chain F G
  fin₁ := integrableOn_rel_of_le _ base_chain F.fin₁ fun _ => rel_mono_left inf_le_left _
  fin₂ := integrableOn_rel_of_le _ (inf_chain F G) (F.fin₂.add G.fin₂) fun _ => by
    rw [OrderIso.map_inf]; exact rel_inf_right_le ..

def sup (F G : Chain L) : Chain L where
  pt := F.pt ⊔ G.pt
  chain := sup_chain F G
  fin₁ := integrableOn_rel_of_le _ base_chain (F.fin₁.add G.fin₁) fun _ => rel_sup_left_le ..
  fin₂ := integrableOn_rel_of_le _ (sup_chain F G) F.fin₂ fun r =>
    rel_anti_right _ ((ShiftLat.shift r).monotone le_sup_left)

@[simp] theorem inf_pt (F G : Chain L) : (F.inf G).pt = F.pt ⊓ G.pt := rfl
@[simp] theorem sup_pt (F G : Chain L) : (F.sup G).pt = F.pt ⊔ G.pt := rfl

theorem dist_sq_submodular (H A B : Chain L) :
    dist H (A.sup B) ^ 2 + dist H (A.inf B) ^ 2 ≤ dist H A ^ 2 + dist H B ^ 2 := by
  have int : ∀ C : Chain L, IntegrableOn (fun r => ell H C r + ell C H r) (Ioi 0) :=
    fun C => (integrableOn_ell H C).add (integrableOn_ell C H)
  simp only [dist_sq, ← mul_add]
  rw [← integral_add (int _) (int _), ← integral_add (int _) (int _)]
  refine mul_le_mul_of_nonneg_left (integral_mono ((int _).add (int _)) ((int _).add (int _)) fun r => ?_) two_pos.le
  have h₁ := val_inf_supermodular H.pt (ShiftLat.shift r A.pt) (ShiftLat.shift r B.pt)
  have h₂ := val_inf_supermodular (ShiftLat.shift r H.pt) A.pt B.pt
  have h₃ := modular A.pt B.pt
  simp only [inf_comm (ShiftLat.shift r H.pt)] at h₂
  simp only [ell, rel, sup_pt, inf_pt, OrderIso.map_inf, OrderIso.map_sup]
  linarith

theorem rel_shift_shift_le (F : Chain L) (s t : ℝ) :
    rel (ShiftLat.shift s F.pt) (ShiftLat.shift t F.pt) ≤ |s - t| * rank L := by
  rcases le_total s t with h | h
  · rw [rel_of_le (F.shift_mono h)]; exact mul_nonneg (abs_nonneg _) rank_nonneg
  · rw [rel, inf_eq_right.2 (F.shift_mono h), val_shift, val_shift, abs_of_nonneg (sub_nonneg.2 h)]
    exact le_of_eq (by ring)

theorem dist_shift_inf_le (F G : Chain L) (s t : ℝ) :
    dist ((F.shift s).inf G) ((F.shift t).inf G) ≤ |s - t| * √(rank L) := by
  have key : ∀ s t : ℝ, ((F.shift s).inf G).pt ≤ ShiftLat.shift |s - t| ((F.shift t).inf G).pt := fun s t => by
    simp only [inf_pt, shift_pt, OrderIso.map_inf, ← shift_add]
    exact inf_le_inf (F.shift_mono (by linarith [le_abs_self (s - t)])) (G.chain _ (abs_nonneg _))
  exact dist_le_of_shift (abs_nonneg _) (key s t) (by rw [abs_sub_comm]; exact key t s)

theorem continuous_shift_inf (F G : Chain L) : Continuous fun s => (F.shift s).inf G :=
  (LipschitzWith.of_dist_le' (K := √(rank L)) fun s t => by
    rw [Real.dist_eq, mul_comm]; exact dist_shift_inf_le F G s t).continuous

theorem tendsto_shift_inf (F G : Chain L) : Tendsto (fun s => (F.shift s).inf G) atTop (𝓝 G) := by
  have sq : ∀ s, dist ((F.shift s).inf G) G ^ 2 = 2 * ∫ r in Ioi s, ell G F r := fun s => by
    have e : EqOn (fun r => ell ((F.shift s).inf G) G r + ell G ((F.shift s).inf G) r) (fun r => ell G F (r + s))
        (Ioi 0) := fun r hr => by
      have le := G.chain r (le_of_lt hr)
      simp only [ell, inf_pt, shift_pt, OrderIso.map_inf, ← shift_add]
      rw [rel_of_le (inf_le_right.trans le), zero_add, rel, rel, inf_left_comm, inf_eq_left.2 le, inf_comm]
    have move := (measurePreserving_add_right volume s).setIntegral_preimage_emb
      (measurableEmbedding_addRight s) (ell G F) (Ioi s)
    rw [preimage_add_const_Ioi, sub_self] at move
    rw [dist_sq, setIntegral_congr_fun measurableSet_Ioi e, move]
  have lim := ((tendsto_integral_Ioi_zero (f := ell G F) (μ := volume) tendsto_id).const_mul 2).sqrt
  rw [mul_zero, Real.sqrt_zero] at lim
  exact tendsto_iff_dist_tendsto_zero.2 (lim.congr fun s => by rw [id, ← sq, Real.sqrt_sq dist_nonneg])

end Chain
end AbcFoundations
