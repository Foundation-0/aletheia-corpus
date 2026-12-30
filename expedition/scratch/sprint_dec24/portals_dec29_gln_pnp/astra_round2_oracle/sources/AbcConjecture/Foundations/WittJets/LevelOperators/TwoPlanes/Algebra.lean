module

public import AbcConjecture.Foundations.WittJets.LevelOperators.WeightedLevels
public import AbcConjecture.Foundations.WittJets.ExactJets.Submodules

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace AbcFoundations.WittJets.TwoPlanes
open AbcFoundations.JetTheory
variable {p m : ℕ} [Fact p.Prime] {a b c d i : ℕ} {k : ℕ →₀ ℤ} {N N' : Sm p m} {u v : AA p m}
  {s q : ZMod (p ^ (m + 1))}

theorem mul_apply (g g' : FinitaryGLZModPow p m) (v : AA p m) : (g * g').1 v = g.1 (g'.1 v) := rfl

theorem map_span_eq_span_apply (g : FinitaryGLZModPow p m) (v : AA p m) : mv g (sp v) = sp (g.1 v) := by
  rw [sp, mv_span, Set.image_singleton]

theorem shear_apply_of_coord_eq_zero (u : AA p m) (h : v a = 0) : (basisShear a u).1 v = v := by rw [basisShear_apply, h, zero_smul, add_zero]

theorem mv_shear_of_le_hyperplane (u : AA p m) (h : N ≤ hyp 1 a) : mv (basisShear a u) N = N := by
  ext v
  refine ⟨?_, fun hv => ⟨v, hv, shear_apply_of_coord_eq_zero u (mem_hyp.1 (h hv))⟩⟩
  rintro ⟨w, hw, rfl⟩
  exact (shear_apply_of_coord_eq_zero u (mem_hyp.1 (h hw))).symm ▸ hw

theorem shear_neg_eq_inv (a : ℕ) (u : AA p m) : basisShear a (-u) = (basisShear a u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← basisShear_add, neg_add_cancel, basisShear_zero])

theorem mv_shear_eq_of_smul_erase_mem (h : ∀ v ∈ N, v a • u.erase a ∈ N) : mv (basisShear a u) N = N := by
  refine le_antisymm ?_ fun v hv => ⟨(basisShear a (-u)).1 v, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact N.add_mem hw (h w hw)
  · rw [basisShear_apply, Finsupp.erase_neg, smul_neg]
    exact N.add_mem hv (N.neg_mem (h v hv))
  · change (basisShear a u * basisShear a (-u)).1 v = v
    rw [shear_neg_eq_inv, mul_inv_cancel]; rfl

theorem mem_weightSpace_iff {w : ℤ} : v ∈ onW p m k w ↔ ∀ l, k l ≠ w → v l = 0 := Finsupp.mem_supported' _ _

theorem grMap_basisShear_smul_basis (h : k b = k a) (q : ZMod (p ^ (m + 1))) :
    GrMap (basisShear a (q • eA b : AA p m)) k k := fun w => by
  refine mv_shear_eq_of_smul_erase_mem fun v hv => mem_weightSpace_iff.2 fun l hl => ?_
  by_cases ha : k a = w
  · have : l ≠ b := fun e => hl (by rw [e, h, ha])
    simp [Finsupp.erase_apply, this]
  · simp [mem_weightSpace_iff.1 hv a ha]

theorem homog_of_le {w : ℤ} (h : N ≤ onW p m k w) : Homog k N :=
  le_antisymm (le_iSup_of_le w (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem homog_sup (h : Homog k N) (h' : Homog k N') : Homog k (N ⊔ N') := by
  refine le_antisymm (sup_le ?_ ?_) (iSup_le fun _ => inf_le_left)
  · exact h.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_left)
  · exact h'.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_right)

theorem homog_of_le_hyp (h : N ≤ hyp 1 a) : Homog (Finsupp.single a 1) N := by
  refine homog_of_le (w := 0) fun v hv => mem_weightSpace_iff.2 fun l hl => ?_
  obtain rfl : a = l := by_contra fun e => hl (Finsupp.single_eq_of_ne (Ne.symm e))
  exact mem_hyp.1 (h hv)

theorem homog_span_smul_basis (k : ℕ →₀ ℤ) (q : ZMod (p ^ (m + 1))) (a : ℕ) : Homog k (sp (q • eA a : AA p m)) := by
  refine homog_of_le (w := k a) ((Submodule.span_singleton_le_iff_mem _ _).2 (mem_weightSpace_iff.2 fun l hl => ?_))
  have : l ≠ a := fun e => hl (by rw [e])
  simp [this]

theorem planeModule_eq (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : ph i a b s =
    sp ((p : ZMod (p ^ (m + 1))) ^ i • (eA a + s • eA b)) ⊔ sp ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • eA b) := by
  simp only [ph, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem fg_span_singleton₂ (v : AA p m) : (sp v).FG := Submodule.fg_span_singleton v
theorem planeModule_fg (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : (ph i a b s).FG := (fg_span_singleton₂ _).sup (fg_span_singleton₂ _)
theorem span_le_hyperplane (h : v c = 0) : sp v ≤ hyp 1 c := (Submodule.span_singleton_le_iff_mem _ _).2 (mem_hyp.2 h)
theorem ph_le_hyperplane_of_ne (ha : c ≠ a) (hb : c ≠ b) : ph i a b s ≤ hyp 1 c :=
  sup_le (span_le_hyperplane (by simp [ha, hb])) (span_le_hyperplane (by simp [hb]))

theorem homog_planeModule_zero (k : ℕ →₀ ℤ) : Homog k (ph i a b (0 : ZMod (p ^ (m + 1)))) := by
  rw [planeModule_eq, zero_smul, add_zero]
  exact homog_sup (homog_span_smul_basis _ _ _) (homog_span_smul_basis _ _ _)

theorem mv_shear_ph_eq_ph_add (h : a ≠ b) (s q : ZMod (p ^ (m + 1))) :
    mv (basisShear a (q • eA b)) (ph i a b s) = ph i a b (s + q) := by
  have e : (eA a + s • eA b : AA p m) a = 1 := by simp [h]
  rw [planeModule_eq, planeModule_eq, mv_sup, map_span_eq_span_apply, map_span_eq_span_apply, map_smul, map_smul, shear_apply_of_coord_eq_zero (v := eA b) _ (by simp [h]), basisShear_apply, e,
    one_smul, Finsupp.erase_of_notMem_support (by simp [h]), add_smul, add_assoc]

def pl (q : ZMod (p ^ (m + 1))) (c d : ℕ) : Sm p m := sp (q • eA c) ⊔ sp (q • eA d)

theorem fg_scaledPlane : (pl q c d).FG := (fg_span_singleton₂ _).sup (fg_span_singleton₂ _)
theorem homog_plane (k : ℕ →₀ ℤ) : Homog k (pl q c d) := homog_sup (homog_span_smul_basis _ _ _) (homog_span_smul_basis _ _ _)
theorem plane_le_hyperplane_of_ne (hc : a ≠ c) (hd : a ≠ d) : pl q c d ≤ hyp 1 a :=
  sup_le (span_le_hyperplane (by simp [hc])) (span_le_hyperplane (by simp [hd]))
theorem mem_span_sup_span_iff {w : AA p m} : w ∈ sp u ⊔ sp v ↔ ∃ x y : ZMod (p ^ (m + 1)), x • u + y • v = w := by
  rw [← Submodule.span_insert, Submodule.mem_span_pair]
theorem plane_le_plane_one : pl q c d ≤ pl 1 c d := by
  simp only [pl, one_smul]
  exact sup_le_sup (Submodule.span_singleton_smul_le _ _ _) (Submodule.span_singleton_smul_le _ _ _)

theorem mem_plane_one_iff (h : c ≠ d) : v ∈ pl 1 c d ↔ v c • eA c + v d • eA d = v := by
  simp only [pl, one_smul, mem_span_sup_span_iff]
  refine ⟨?_, fun e => ⟨_, _, e⟩⟩
  rintro ⟨x, y, rfl⟩
  simp [h, h.symm]

theorem isCompl_plane_hyp_inf_hyp (h : c ≠ d) : IsCompl (pl 1 c d : Sm p m) (hyp 1 c ⊓ hyp 1 d) := by
  refine ⟨Submodule.disjoint_def.2 fun v hv hv' => ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩
  · rw [← (mem_plane_one_iff h).1 hv, mem_hyp.1 hv'.1, mem_hyp.1 hv'.2, zero_smul, zero_smul, add_zero]
  · refine Submodule.mem_sup.2 ⟨v c • eA c + v d • eA d, ?_, v - (v c • eA c + v d • eA d), ⟨?_, ?_⟩, by abel⟩
    · exact (mem_plane_one_iff h).2 (by simp [h, h.symm])
    · exact mem_hyp.2 (by simp [h])
    · exact mem_hyp.2 (by simp [h.symm])

theorem plane_pow_eq_iSup_ln (c d i : ℕ) : (pl ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d : Sm p m) =
    ⨆ l ∈ ({c, d} : Finset ℕ), ln (JetTheory.fr 1 l) i := by
  rw [Finset.iSup_insert, Finset.iSup_singleton]; rfl

theorem mv_shear_plane (h : c ≠ d) : mv (basisShear c (eA d)) (pl q c d) = pl q c d := by
  refine mv_shear_eq_of_smul_erase_mem fun v hv => ?_
  obtain ⟨x, y, rfl⟩ := mem_span_sup_span_iff.1 hv
  exact mem_span_sup_span_iff.2 ⟨0, x, by simp [h]⟩

structure Four (a b c d : ℕ) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d

theorem Four.symm (h : Four a b c d) : Four c d a b := ⟨h.cd, h.ac.symm, h.bc.symm, h.ad.symm, h.bd.symm, h.ab⟩
theorem exists_four (h : a ≠ b) : ∃ c d, Four a b c d :=
  ⟨a + b + 1, a + b + 2, h, by omega, by omega, by omega, by omega, by omega⟩

def tilt (q : ZMod (p ^ (m + 1))) (a b c d : ℕ) : FinitaryGLZModPow p m := basisShear c (q • eA a) * basisShear d (q • eA b)

theorem tilt_apply (h : Four a b c d) (v : AA p m) :
    (tilt q a b c d).1 v = v + (v c * q) • eA a + (v d * q) • eA b := by
  obtain ⟨ab, ac, ad, bc, bd, cd⟩ := h
  rw [tilt, mul_apply, basisShear_apply, basisShear_apply, Finsupp.erase_of_notMem_support (by simp [bd.symm]),
    Finsupp.erase_of_notMem_support (by simp [ac.symm])]
  have e : (v + v d • q • eA b : AA p m) c = v c := by simp [bc.symm]
  rw [e, mul_smul, mul_smul, add_right_comm]

theorem tilt_comm (h : Four a b c d) :
    basisShear a (eA b) * basisShear c (eA d) * tilt q a b c d = tilt q a b c d * (basisShear a (eA b) * basisShear c (eA d)) := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  simp only [mul_apply, tilt_apply h, basisShear_apply]
  obtain ⟨ab, ac, ad, bc, bd, cd⟩ := h
  rw [Finsupp.erase_of_notMem_support (f := eA b) (by simp [ab]),
    Finsupp.erase_of_notMem_support (f := eA d) (by simp [cd])]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, ac, bc, bd, ab.symm,
    ad.symm, cd.symm, ite_true, ite_false, smul_eq_mul]
  module

theorem map_tilt_planeModule (h : Four a b c d) : mv (tilt ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (ph 0 c d s) =
    sp ((p : ZMod (p ^ (m + 1))) ^ i • (eA a + s • eA b) + (eA c + s • eA d)) ⊔
      sp ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • eA b + (p : ZMod (p ^ (m + 1))) • eA d) := by
  rw [planeModule_eq, mv_sup, map_span_eq_span_apply, map_span_eq_span_apply, tilt_apply h, tilt_apply h]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, h.cd, h.cd.symm, ite_true, ite_false,
    smul_eq_mul]
  congr 2 <;> module

theorem map_prj_tilt (h : Four a b c d) :
    ((mv (tilt ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (ph 0 c d s)).map (prj c)).map (prj d) = ph i a b s := by
  rw [map_tilt_planeModule h, planeModule_eq]
  simp only [Submodule.map_sup, sp, Submodule.map_span, Set.image_singleton]
  obtain ⟨ab, ac, ad, bc, bd, cd⟩ := h
  congr 3 <;> simp [prj, ac.symm, ad.symm, bc.symm, bd.symm, cd, cd.symm]
  abel

theorem span_add_sup_of_mem (h : v ∈ N) : sp (u + v) ⊔ N = sp u ⊔ N := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
    rw [Submodule.span_singleton_le_iff_mem]
  · exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) h
  · simpa using Submodule.add_mem_sup (Submodule.mem_span_singleton_self (u + v)) (N.neg_mem h)

theorem tilt_sup (h : Four a b c d) :
    mv (tilt ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (ph 0 c d s) ⊔ pl 1 c d = ph i a b s ⊔ pl 1 c d := by
  rw [map_tilt_planeModule h, planeModule_eq, sup_sup_distrib_right, sup_sup_distrib_right (c := pl 1 c d), span_add_sup_of_mem, span_add_sup_of_mem]
  · exact mem_span_sup_span_iff.2 ⟨0, p, by simp⟩
  · exact mem_span_sup_span_iff.2 ⟨1, s, by simp⟩

theorem dvd_of_mul_pow (hi : i ≤ m + 1) (h : q * (p : ZMod (p ^ (m + 1))) ^ i = 0) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) ∣ q := by
  have hp : p.Prime := Fact.out
  obtain ⟨x, rfl⟩ := ZMod.natCast_zmod_surjective q
  rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← Nat.sub_add_cancel hi, pow_add,
    Nat.mul_dvd_mul_iff_right (pow_pos hp.pos i)] at h
  exact_mod_cast Nat.cast_dvd_cast (α := ZMod (p ^ (m + 1))) h

theorem pow_mul_pow_eq_zero (hi : i ≤ m + 1) : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * p ^ i = 0 := by
  rw [← pow_add, Nat.sub_add_cancel hi, ← Nat.cast_pow, ZMod.natCast_self]

theorem tilt_inf (h : Four a b c d) (hi : i ≤ m) :
    mv (tilt ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (ph 0 c d s) ⊓ pl 1 c d =
      pl ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d := by
  have z := pow_mul_pow_eq_zero (p := p) (hi.trans m.le_succ)
  have e : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) = p ^ (m - i) * p := by rw [← pow_succ, Nat.sub_add_comm hi]
  rw [map_tilt_planeModule h]
  refine le_antisymm ?_ (le_inf (sup_le ?_ ?_) plane_le_plane_one)
  · rintro v ⟨hv, hC⟩
    obtain ⟨x, y, rfl⟩ := mem_span_sup_span_iff.1 hv
    have ha := mem_hyp.1 (plane_le_hyperplane_of_ne h.ac h.ad hC)
    have hb := mem_hyp.1 (plane_le_hyperplane_of_ne h.bc h.bd hC)
    obtain ⟨ab, ac, ad, bc, bd, cd⟩ := h
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, ab, ab.symm, ac.symm,
      ad.symm, bc.symm, bd.symm, ite_true, ite_false, smul_eq_mul] at ha hb
    have ha' : x * p ^ i = 0 := by linear_combination ha
    have hb' : (x * s + y * p) * p ^ i = 0 := by linear_combination hb
    obtain ⟨x', hx⟩ := dvd_of_mul_pow (hi.trans m.le_succ) ha'
    obtain ⟨y', hy⟩ := dvd_of_mul_pow (hi.trans m.le_succ) hb'
    refine mem_span_sup_span_iff.2 ⟨x', y', ?_⟩
    linear_combination (norm := module) -hx • eA c - hy • eA d - ha' • eA a - hb' • eA b
  · refine (Submodule.span_singleton_le_iff_mem _ _).2 (mem_span_sup_span_iff.2 ⟨p ^ (m + 1 - i), -(s * p ^ (m - i)), ?_⟩)
    rw [e] at z ⊢
    linear_combination (norm := module) z • eA a
  · refine (Submodule.span_singleton_le_iff_mem _ _).2 (mem_span_sup_span_iff.2 ⟨0, p ^ (m - i), ?_⟩)
    rw [e] at z ⊢
    linear_combination (norm := module) z • eA b

theorem ph_sup_plane_inf_plane_one (h : Four a b c d) : (ph i a b s ⊔ pl q c d) ⊓ pl 1 c d = pl q c d := by
  have e : ph i a b s ⊓ pl 1 c d = ⊥ := ((isCompl_plane_hyp_inf_hyp h.cd).disjoint.symm.mono_left
    (le_inf (ph_le_hyperplane_of_ne h.ac.symm h.bc.symm) (ph_le_hyperplane_of_ne h.ad.symm h.bd.symm))).eq_bot
  rw [sup_comm, sup_inf_assoc_of_le _ plane_le_plane_one, e, sup_bot_eq]

end AbcFoundations.WittJets.TwoPlanes
