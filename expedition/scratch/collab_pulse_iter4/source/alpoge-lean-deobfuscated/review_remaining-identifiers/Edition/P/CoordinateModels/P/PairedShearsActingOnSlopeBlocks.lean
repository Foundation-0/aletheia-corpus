/- Reading edition
Studies transvections over ℤ/p^{m+1}ℤ acting on submodules, showing when they fix spans
and preserve homogeneity, and computes how a paired shear on four distinct indices
transforms slope blocks modulo coordinate planes.
-/

module

public import P.CoordinateModels.C.CoordinateGradingsAndEquivariance
public import P.CoordinateModels.L.LowBlocksTamenessAndLogIndices
import P.CoordinateModels.F.FinitaryTransvectionsAndLevelSets

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.PairedCoordinateShears
open AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {a b c d i : ℕ} {k : ℕ →₀ ℤ} {N N' : Condition p m} {u v : LevelVector p m}
  {s q : ZMod (p ^ (m + 1))}

theorem mul_apply2 (g g' : LinearGroup p m) (v : LevelVector p m) : (g * g').1 v = g.1 (g'.1 v) := rfl

theorem modularAction_span_singleton (g : LinearGroup p m) (v : LevelVector p m) : modularAction g (toFamily2 v) = toFamily2 (g.1 v) := CoordinateModels.modularAction_span_singleton g v

private theorem transvection_fixes_of_erase_mem (h : ∀ v ∈ N, v a • u.erase a ∈ N) : modularAction (transvectionElem a u) N = N :=
  modularAction_eq_of_mem_iff fun v => ⟨fun hWitness => by simpa [transvectionElem_apply] using N.sub_mem hWitness (h _ hWitness),
    fun hWitness => N.add_mem hWitness (h v hWitness)⟩

theorem shear_fix_of_le_hyp (u : LevelVector p m) (h : N ≤ hyp 1 a) : modularAction (transvectionElem a u) N = N :=
  transvection_fixes_of_erase_mem fun v hWitness => by simp [mem_hyp_one_iff.1 (h hWitness)]

theorem shear_fix_of_increment_mem (h : ∀ v ∈ N, v a • u.erase a ∈ N) : modularAction (transvectionElem a u) N = N := transvection_fixes_of_erase_mem h

theorem shear_preserves_grading (h : k b = k a) (q : ZMod (p ^ (m + 1))) :
    mapsLevels (transvectionElem a (q • basisVector b : LevelVector p m)) k k :=
  CoordinateModels.shear_preserves_grading (mem_grade_iff.2 fun l hl => by
    rcases eq_or_ne l b with rfl | hb
    · exact absurd h hl
    · simp [Finsupp.erase_apply, Finsupp.single_apply, hb.symm])

theorem homogeneous_of_le_grade {w : ℤ} (h : N ≤ levelSet p m k w) : PositivelyHomogeneous k N := CoordinateModels.homogeneous_of_le_grade h

theorem homogeneous_sup (h : PositivelyHomogeneous k N) (h' : PositivelyHomogeneous k N') : PositivelyHomogeneous k (N ⊔ N') :=
  le_antisymm (sup_le (h.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_left))
    (h'.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_right)))
    (iSup_le fun _ => inf_le_left)

theorem homogeneous_single_of_le_hyp (h : N ≤ hyp 1 a) : PositivelyHomogeneous (Finsupp.single a 1) N :=
  homogeneous_of_le_grade (w := 0) fun v hWitness => mem_grade_iff.2 fun l hl => by
    have := mem_hyp_one_iff.1 (h hWitness)
    by_cases e : a = l <;> simp_all [Finsupp.single_apply]

theorem homogeneous_scaled_basisLine (k : ℕ →₀ ℤ) (q : ZMod (p ^ (m + 1))) (a : ℕ) :
    PositivelyHomogeneous k (toFamily2 (q • basisVector a : LevelVector p m)) :=
  homogeneous_of_le_grade ((Submodule.span_singleton_le_iff_mem _ _).2
    (Submodule.smul_mem _ q (Finsupp.single_mem_supported _ _ (rfl : k a = k a))))

theorem slopeBlock_eq_sup_lines (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : twistedBlock i a b s =
    toFamily2 ((p : ZMod (p ^ (m + 1))) ^ i • (basisVector a + s • basisVector b)) ⊔
      toFamily2 ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • basisVector b) := by
  simp only [twistedBlock, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem span_singleton_fg (v : LevelVector p m) : (toFamily2 v).FG := Submodule.fg_span_singleton v
theorem slopeBlock_fg (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : (twistedBlock i a b s).FG := (span_singleton_fg _).sup (span_singleton_fg _)
theorem basisLine_le_hyp_of_ne (h : v c = 0) : toFamily2 v ≤ hyp 1 c :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (mem_hyp_one_iff.2 h)
theorem slopeBlock_le_hyp (ha : c ≠ a) (hb : c ≠ b) : twistedBlock i a b s ≤ hyp 1 c :=
  sup_le (basisLine_le_hyp_of_ne (by simp [Finsupp.single_apply, ha.symm, hb.symm]))
    (basisLine_le_hyp_of_ne (by simp [Finsupp.single_apply, hb.symm]))

theorem homogeneous_slopeBlock_zero (k : ℕ →₀ ℤ) : PositivelyHomogeneous k (twistedBlock i a b (0 : ZMod (p ^ (m + 1)))) := by
  rw [slopeBlock_eq_sup_lines, zero_smul, add_zero]
  exact homogeneous_sup (homogeneous_scaled_basisLine _ _ _) (homogeneous_scaled_basisLine _ _ _)

theorem shear_slopeBlock (h : a ≠ b) (s q : ZMod (p ^ (m + 1))) :
    modularAction (transvectionElem a (q • basisVector b)) (twistedBlock i a b s) = twistedBlock i a b (s + q) := by
  rw [slopeBlock_eq_sup_lines, slopeBlock_eq_sup_lines, act_sup, modularAction_span_singleton, modularAction_span_singleton]
  congr 2 <;> simp [transvectionElem_apply, Finsupp.erase_single_ne h, Finsupp.single_apply, h, h.symm] <;>
    module

def bracket2 (q : ZMod (p ^ (m + 1))) (c d : ℕ) : Condition p m := toFamily2 (q • basisVector c) ⊔ toFamily2 (q • basisVector d)

theorem scaledPlane_fg : (bracket2 q c d).FG := (span_singleton_fg _).sup (span_singleton_fg _)
theorem homogeneous_scaledPlane (k : ℕ →₀ ℤ) : PositivelyHomogeneous k (bracket2 q c d) :=
  homogeneous_sup (homogeneous_scaled_basisLine _ _ _) (homogeneous_scaled_basisLine _ _ _)
theorem scaledPlane_le_hyp (hc : a ≠ c) (hd : a ≠ d) : bracket2 q c d ≤ hyp 1 a :=
  sup_le (basisLine_le_hyp_of_ne (by simp [Finsupp.single_apply, hc.symm]))
    (basisLine_le_hyp_of_ne (by simp [Finsupp.single_apply, hd.symm]))
theorem mem_sup_lines_iff {w : LevelVector p m} :
    w ∈ toFamily2 u ⊔ toFamily2 v ↔ ∃ x y : ZMod (p ^ (m + 1)), x • u + y • v = w := by
  rw [← Submodule.mem_span_pair, Submodule.span_insert]
theorem scaledPlane_le_plane : bracket2 q c d ≤ bracket2 1 c d := by
  simp only [bracket2, one_smul]
  exact sup_le_sup (Submodule.span_singleton_smul_le _ _ _) (Submodule.span_singleton_smul_le _ _ _)

theorem mem_plane_iff_coord_sum (h : c ≠ d) : v ∈ bracket2 1 c d ↔ v c • basisVector c + v d • basisVector d = v := by
  rw [bracket2, mem_sup_lines_iff]
  refine ⟨?_, fun e => ⟨_, _, by simpa using e⟩⟩
  rintro ⟨x, y, rfl⟩
  simp [Finsupp.single_apply, h, h.symm]

theorem isCompl_plane_inf_hyp (h : c ≠ d) : IsCompl (bracket2 1 c d : Condition p m) (hyp 1 c ⊓ hyp 1 d) := by
  refine ⟨Submodule.disjoint_def.2 fun v hWitness hv' => ?_,
    codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun v => ?_)⟩
  · obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hv'
    rw [← (mem_plane_iff_coord_sum h).1 hWitness, mem_hyp_one_iff.1 h1, mem_hyp_one_iff.1 h2]
    simp
  · refine Submodule.mem_sup.2 ⟨v c • basisVector c + v d • basisVector d, (mem_plane_iff_coord_sum h).2 ?_,
      v - (v c • basisVector c + v d • basisVector d), Submodule.mem_inf.2 ⟨mem_hyp_one_iff.2 ?_, mem_hyp_one_iff.2 ?_⟩,
      add_sub_cancel _ _⟩ <;> simp [Finsupp.single_apply, h, h.symm]

theorem scaledPlane_eq_iSup_linePoint (c d i : ℕ) : (bracket2 ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d : Condition p m) =
    ⨆ l ∈ ({c, d} : Finset ℕ), linearCombo (PrimeCoordinates.survives 1 l) i := by
  rw [Finset.iSup_insert, Finset.iSup_singleton]
  rfl

theorem shear_fix_scaledPlane (h : c ≠ d) : modularAction (transvectionElem c (basisVector d)) (bracket2 q c d) = bracket2 q c d :=
  shear_fix_of_increment_mem fun v hWitness => by
    obtain ⟨x, y, rfl⟩ := mem_sup_lines_iff.1 hWitness
    refine Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨x, ?_⟩)
    simp [Finsupp.erase_single_ne h, Finsupp.single_apply, h.symm]

structure FourPointHypotheses (a b c d : ℕ) : Prop where
  selectedCoordinates : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  quarterMin : b ≠ c
  rowSchedule : b ≠ d
  cd : c ≠ d

theorem FourPointHypotheses.symm (h : FourPointHypotheses a b c d) : FourPointHypotheses c d a b :=
  ⟨h.cd, h.ac.symm, h.quarterMin.symm, h.ad.symm, h.rowSchedule.symm, h.selectedCoordinates⟩
theorem exists_four_distinct (h : a ≠ b) : ∃ c d, FourPointHypotheses a b c d :=
  ⟨a + b + 1, a + b + 2, by constructor <;> omega⟩

private theorem FourPointHypotheses.all_pairwise_ne (h : FourPointHypotheses a b c d) : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    b ≠ a ∧ c ≠ a ∧ d ≠ a ∧ c ≠ b ∧ d ≠ b ∧ d ≠ c := by
  obtain ⟨_, _, _, _, _, _⟩ := h
  omega

def pairedShear (q : ZMod (p ^ (m + 1))) (a b c d : ℕ) : LinearGroup p m := transvectionElem c (q • basisVector a) * transvectionElem d (q • basisVector b)

theorem pairedShear_apply (h : FourPointHypotheses a b c d) (v : LevelVector p m) :
    (pairedShear q a b c d).1 v = v + (v c * q) • basisVector a + (v d * q) • basisVector b := by
  simp [pairedShear, mul_apply2, transvectionElem_apply, Finsupp.erase_single_ne, Finsupp.single_apply, h.all_pairwise_ne]
  module

theorem simultaneous_shears_commute (h : FourPointHypotheses a b c d) :
    transvectionElem a (basisVector b) * transvectionElem c (basisVector d) * pairedShear q a b c d =
      pairedShear q a b c d * (transvectionElem a (basisVector b) * transvectionElem c (basisVector d)) := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  simp only [mul_apply2, pairedShear_apply h, transvectionElem_apply, Finsupp.erase_single_ne, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne, smul_eq_mul, mul_one,
    mul_zero, add_zero, h.all_pairwise_ne, ne_eq, not_false_eq_true]
  module

theorem pairedShear_slopeBlock (h : FourPointHypotheses a b c d) :
    modularAction (pairedShear ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (twistedBlock 0 c d s) =
    toFamily2 ((p : ZMod (p ^ (m + 1))) ^ i • (basisVector a + s • basisVector b) + (basisVector c + s • basisVector d)) ⊔
      toFamily2 ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • basisVector b + (p : ZMod (p ^ (m + 1))) • basisVector d) := by
  rw [slopeBlock_eq_sup_lines, act_sup, modularAction_span_singleton, modularAction_span_singleton, pairedShear_apply h, pairedShear_apply h]
  congr 2 <;> simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, h.all_pairwise_ne, ne_eq,
    not_false_eq_true] <;> module

theorem erase_pair_pairedShear_slopeBlock (h : FourPointHypotheses a b c d) :
    ((modularAction (pairedShear ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (twistedBlock 0 c d s)).map (eraseCoordinate c)).map (eraseCoordinate d) =
      twistedBlock i a b s := by
  rw [pairedShear_slopeBlock h, slopeBlock_eq_sup_lines]
  simp only [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  congr 3 <;> simp [eraseCoordinate, Finsupp.single_apply, h.all_pairwise_ne] <;> module

theorem span_add_sup_eq_of_mem (h : v ∈ N) : toFamily2 (u + v) ⊔ N = toFamily2 u ⊔ N :=
  le_antisymm
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.add_mem_sup (Submodule.mem_span_singleton_self u) h)) le_sup_right)
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (by
      simpa using Submodule.sub_mem_sup (Submodule.mem_span_singleton_self (u + v)) h))
      le_sup_right)

theorem pairedShear_slopeBlock_sup_plane (h : FourPointHypotheses a b c d) :
    modularAction (pairedShear ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (twistedBlock 0 c d s) ⊔ bracket2 1 c d =
      twistedBlock i a b s ⊔ bracket2 1 c d := by
  have h1 : basisVector c + s • basisVector d ∈ bracket2 1 c d := mem_sup_lines_iff.2 ⟨1, s, by simp⟩
  have h2 : (p : ZMod (p ^ (m + 1))) • basisVector d ∈ bracket2 1 c d :=
    mem_sup_lines_iff.2 ⟨0, p, by rw [zero_smul, zero_add]; exact congrArg _ (one_smul _ _)⟩
  rw [pairedShear_slopeBlock h, slopeBlock_eq_sup_lines, sup_assoc, span_add_sup_eq_of_mem h2, sup_left_comm, span_add_sup_eq_of_mem h1, sup_left_comm,
    ← sup_assoc]

theorem prime_pow_dvd_of_mul_eq_zero (hi : i ≤ m + 1) (h : q * (p : ZMod (p ^ (m + 1))) ^ i = 0) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) ∣ q := by
  have : p ^ (m + 1 - i) * p ^ i ∣ q.val * p ^ i := by
    rw [pow_sub_mul_pow p hi]
    exact (ZMod.natCast_eq_zero_iff _ _).1 (by push_cast [ZMod.natCast_zmod_val]; exact h)
  obtain ⟨t, ht⟩ := Nat.dvd_of_mul_dvd_mul_right (pow_pos (Fact.out : p.Prime).pos i) this
  exact ⟨t, by rw [← ZMod.natCast_zmod_val q, ht]; push_cast; rfl⟩

theorem pairedShear_slopeBlock_inf_plane (h : FourPointHypotheses a b c d) (hi : i ≤ m) :
    modularAction (pairedShear ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (twistedBlock 0 c d s) ⊓ bracket2 1 c d =
      bracket2 ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d := by
  have hP : (p : ZMod (p ^ (m + 1))) ^ (m + 1) = 0 := by
    exact_mod_cast ZMod.natCast_self (p ^ (m + 1))
  have hQP : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * (p : ZMod (p ^ (m + 1))) ^ i = 0 := by
    rw [pow_sub_mul_pow _ (by omega), hP]
  have hQ : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) = (p : ZMod (p ^ (m + 1))) ^ (m - i) * p := by
    rw [← pow_succ]; congr 1; omega
  have h2 : (p : ZMod (p ^ (m + 1))) ^ (m - i) * (p : ZMod (p ^ (m + 1))) ^ (i + 1) = 0 := by
    rw [← pow_add, show m - i + (i + 1) = m + 1 by omega, hP]
  rw [pairedShear_slopeBlock h]
  refine le_antisymm ?_ (le_inf (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
    (mem_sup_lines_iff.2 ⟨p ^ (m + 1 - i), -(s * p ^ (m - i)), by
      linear_combination (norm := module) hQP • (basisVector a + s • basisVector b) - h2 • (s • basisVector b) +
        hQ • (s • basisVector d)⟩))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (mem_sup_lines_iff.2 ⟨0, p ^ (m - i), by
      linear_combination (norm := module) h2 • basisVector b - hQ • basisVector d⟩))) scaledPlane_le_plane)
  rintro w ⟨hw, hw'⟩
  obtain ⟨x, y, rfl⟩ := mem_sup_lines_iff.1 hw
  have ha := congrArg (· a) ((mem_plane_iff_coord_sum h.cd).1 hw')
  have hb := congrArg (· b) ((mem_plane_iff_coord_sum h.cd).1 hw')
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, h.all_pairwise_ne, ne_eq,
    not_false_eq_true] at ha hb
  obtain ⟨x', rfl⟩ := prime_pow_dvd_of_mul_eq_zero (by omega) ha.symm
  obtain ⟨z, hz⟩ := prime_pow_dvd_of_mul_eq_zero (i := i)
    (q := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * x' * s + y * (p : ZMod (p ^ (m + 1))))
    (by omega) (by linear_combination -hb)
  exact mem_sup_lines_iff.2 ⟨x', z, by linear_combination (norm := module) -(hz • basisVector d) -
    hz • ((p : ZMod (p ^ (m + 1))) ^ i • basisVector b) - hQP • (z • basisVector b + x' • basisVector a)⟩

theorem slopeBlock_sup_scaledPlane_inf_plane (h : FourPointHypotheses a b c d) : (twistedBlock i a b s ⊔ bracket2 q c d) ⊓ bracket2 1 c d = bracket2 q c d := by
  rw [sup_comm, sup_inf_assoc_of_le _ scaledPlane_le_plane, disjoint_iff.1
    ((isCompl_plane_inf_hyp h.cd).disjoint.symm.mono_left
      (le_inf (slopeBlock_le_hyp h.ac.symm h.quarterMin.symm) (slopeBlock_le_hyp h.ad.symm h.rowSchedule.symm))), sup_bot_eq]

end AuxiliaryTheory.CoordinateModels.PairedCoordinateShears
