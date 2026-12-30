module

public import AbcConjecture.Foundations.WittJets.LevelOperators.BaseRelationDepthZero
public import AbcConjecture.Foundations.WittJets.LevelOperators.TwoPlanes.Algebra
import AbcConjecture.Foundations.WittJets.ExactJets.Gradings

@[expose] public section

open Filter
noncomputable section
namespace AbcFoundations.WittJets.TwoPlanes
open HCone AbcFoundations.JetTheory
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} (X : ExactModuleSystem m Ω κ) {ι : Type}
  {a b c d i D : ℕ} {k : ℕ →₀ ℤ} {N : Sm p m} {s q : ZMod (p ^ (m + 1))}

theorem tor_fix {n : Lvl Ω} {y : Ω.F} (h : n.Keeps y) (D : ℕ) (t : (Kb p)ˣ) : ofUnit (n.tor p D t) • y = y :=
  unit_smul_eq fun a => Lvl.stab_fn (h a) _

theorem tor_inv_fix {n : Lvl Ω} {y : Ω.F} (h : n.Keeps y) (D : ℕ) (t : (Kb p)ˣ) : ofUnit (n.tor p D t)⁻¹ • y = y := by
  rw [← map_inv, tor_fix h]

theorem a_tor_inv (g : FinitaryGLZModPow p m) (n : Lvl Ω) (D : ℕ) (t : (Kb p)ˣ) (y : Ω.F) :
    X.a g • ofUnit (n.tor p D t)⁻¹ • y = ofUnit ((X.mvL g n).tor p D t)⁻¹ • X.a g • y := by
  rw [← map_inv, ← map_inv, smul_smul, X.a_mul_tor, mul_smul]

theorem a_tor_inv_of_gr {g : FinitaryGLZModPow p m} (h : GrMap g k k) (D : ℕ) (t : (Kb p)ˣ) (y : Ω.F) :
    X.a g • ofUnit ((X.wl k).tor p D t)⁻¹ • y = ofUnit ((X.wl k).tor p D t)⁻¹ • X.a g • y := by
  rw [a_tor_inv, X.moveLevel_weightLevel h]

theorem grMap_mul {g g' : FinitaryGLZModPow p m} (h : GrMap g k k) (h' : GrMap g' k k) : GrMap (g * g') k k := fun w => by
  rw [mv_mul, h' w, h w]

abbrev two (a c : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single c 1

theorem grMap_tilt (h : Four a b c d) : GrMap (tilt q a b c d) (two a c) (two a c) :=
  grMap_mul (grMap_basisShear_smul_basis (by simp [h.ac, h.ac.symm]) q)
    (grMap_basisShear_smul_basis (by simp [h.ab.symm, h.bc, h.ad.symm, h.cd.symm]) q)

theorem moduleWeightFixedProperty_ph_of_isUnit (h : a ≠ b) (hs : IsUnit s) : X.ModuleWeightFixedProperty (Finsupp.single a 1) (ph i a b s) := by
  obtain ⟨c, d, h⟩ := exists_four h
  have f₀ : X.ModuleWeightFixedProperty (two a c) (ph 0 c d s) := .add
    (.of_homog (.inl (planeModule_fg _ _ _ _)) (homog_of_le_hyp (ph_le_hyperplane_of_ne h.ac h.ad))) (X.moduleWeightFixedProperty_ph_zero h.cd hs)
  have f₁ := f₀.map (grMap_tilt (q := (p : ZMod (p ^ (m + 1))) ^ i) h) (.inl (planeModule_fg _ _ _ _))
  have fg := (fg_mv (g := tilt ((p : ZMod (p ^ (m + 1))) ^ i) a b c d)).2 (planeModule_fg 0 c d s)
  have f₂ := (f₁.proj fg c).proj (fg.map _) d
  have e : ((two a c).erase c).erase d = Finsupp.single a 1 := by simp [h.ac.symm, h.ad.symm]
  rwa [map_prj_tilt h, e] at f₂

def tT (a c : ℕ) (N : Sm p m) (D : ℕ) (t : (Kb p)ˣ) : Ω.F := ofUnit ((X.wl (two a c)).tor p D t)⁻¹ • X.ζ N

theorem tT_sim (h : Four a b c d) (hs : IsUnit s) (t : ι → (Kb p)ˣ) :
    Sim p (fun D x => tT X a c (ph i a b s) D (t x)) fun D x => X.phT i a b s D (t x) := by
  have k : (X.wl (Finsupp.single c 1)).Keeps (X.ζ (ph i a b s)) :=
    X.weightedLevel_keeps_zeta_of_homog (.inl (planeModule_fg _ _ _ _)) (homog_of_le_hyp (ph_le_hyperplane_of_ne h.ac.symm h.bc.symm))
  have := ExactModuleSystem.sim_tor_add ((moduleWeightFixedProperty_ph_of_isUnit X (i := i) h.ab hs).fam ι) (FamilyLevelFixedProperty.of_keeps fun _ _ => k) fun x => (t x)⁻¹
  simp only [map_mul, mul_smul, tor_fix k] at this
  simp only [map_inv (Lvl.tor _ _ _)] at this
  exact this

theorem shear_mul_shear_smul_phT (h : Four a b c d) (t : (Kb p)ˣ) :
    X.a (basisShear a (eA b) * basisShear c (eA d)) • X.phT i a b s D t = X.a (basisShear a (eA b)) • X.phT i a b s D t := by
  have g : GrMap (basisShear c (eA d : AA p m)) (Finsupp.single a 1) (Finsupp.single a 1) := by
    simpa using grMap_basisShear_smul_basis (k := Finsupp.single a 1) (a := c) (b := d) (by simp [h.ac.symm, h.ad.symm])
      (1 : ZMod (p ^ (m + 1)))
  rw [map_mul, mul_smul, ExactModuleSystem.phT, ExactModuleSystem.nl, a_tor_inv_of_gr X g, X.a_zeta _ (.inl (planeModule_fg _ _ _ _)),
    mv_shear_of_le_hyperplane _ (ph_le_hyperplane_of_ne h.ac.symm h.bc.symm)]

abbrev Pairs (p : ℕ) [Fact p.Prime] : Type := {q : (Kb p)ˣ × (Kb p)ˣ // (q.1 : Kb p) + q.2 = 1}

theorem rel_tilt (h : Four a b c d) : Sim p (ι := Pairs p)
    (fun D x => X.a (basisShear a (eA b) * basisShear c (eA d)) • tT X a c (mv (tilt q a b c d) (ph 0 c d (-1))) D x.1.1)
    fun D x => tT X a c (mv (tilt q a b c d) (ph 0 c d 1)) D x.1.2 := by
  have comm : basisShear a (eA b) * basisShear c (eA d) = basisShear c (eA d) * basisShear a (eA b : AA p m) := by
    refine Subtype.ext (LinearEquiv.ext fun v => ?_)
    simp only [mul_apply, basisShear_apply, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.erase_ne h.ac, Finsupp.erase_ne h.ac.symm, Finsupp.single_eq_of_ne h.ad,
      Finsupp.single_eq_of_ne h.bc.symm, smul_eq_mul, mul_zero, add_zero]
    abel
  have base : Sim p (ι := Pairs p)
      (fun D x => X.a (basisShear c (eA d) * basisShear a (eA b)) • tT X c a (ph 0 c d (-1)) D x.1.1)
      fun D x => tT X c a (ph 0 c d 1) D x.1.2 := by
    refine ((tT_sim X h.symm isUnit_one.neg _).smul _).trans ?_
    simp only [shear_mul_shear_smul_phT X h.symm]
    exact (X.baseRel_zero h.cd).trans (tT_sim X h.symm isUnit_one _).symm
  have move : ∀ s D t, tT X a c (mv (tilt q a b c d) (ph 0 c d s)) D t =
      X.a (tilt q a b c d) • tT X c a (ph 0 c d s) D t := fun s D t => by
    rw [tT, tT, show two c a = two a c from add_comm _ _, a_tor_inv_of_gr X (grMap_tilt h),
      X.a_zeta _ (.inl (planeModule_fg _ _ _ _))]
  simp only [move, smul_smul, ← map_mul, tilt_comm h]
  simp only [map_mul X.a (tilt q a b c d), mul_smul, comm]
  exact base.smul fun _ _ => X.a (tilt q a b c d)

theorem tT_box (h : Four a b c d) (hi : i ≤ m) (t : (Kb p)ˣ) :
    tT X a c (mv (tilt ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (ph 0 c d s)) D t ⊞₂ X.ζ (pl 1 c d) =
      tT X a c (ph i a b s) D t ⊞₂ X.ζ (pl (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (pl 1 c d) := by
  have fix : ∀ q, ofUnit ((X.wl (two a c)).tor p D t)⁻¹ • X.ζ (pl q c d) = X.ζ (pl q c d) := fun q =>
    tor_inv_fix (X.weightedLevel_keeps_zeta_of_homog (.inl fg_scaledPlane) (homog_plane _)) D t
  have dis : Disjoint (ph i a b s) (pl ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d) :=
    (isCompl_plane_hyp_inf_hyp h.cd).disjoint.symm.mono
      (le_inf (ph_le_hyperplane_of_ne h.ac.symm h.bc.symm) (ph_le_hyperplane_of_ne h.ad.symm h.bd.symm)) plane_le_plane_one
  rw [← fix 1, ← fix (p ^ (m + 1 - i)), tT, tT, ← ValuePreservingAut.smul_box, ← ValuePreservingAut.smul_box, ← ValuePreservingAut.smul_box,
    ← X.zeta_sup (.inl (planeModule_fg _ _ _ _)) (.inl fg_scaledPlane) dis,
    X.laws.mod _ _ (.inl (fg_mv.2 (planeModule_fg _ _ _ _))) (.inl fg_scaledPlane),
    X.laws.mod (_ ⊔ _) _ (.inl ((planeModule_fg _ _ _ _).sup fg_scaledPlane)) (.inl fg_scaledPlane), tilt_sup h, tilt_inf h hi, ph_sup_plane_inf_plane_one h,
    sup_assoc, sup_eq_right.2 plane_le_plane_one]

theorem shear_mul_shear_smul_zeta_plane (h : Four a b c d) : X.a (basisShear a (eA b) * basisShear c (eA d)) • X.ζ (pl q c d) = X.ζ (pl q c d) := by
  rw [X.a_zeta _ (.inl fg_scaledPlane), mv_mul, mv_shear_plane h.cd, mv_shear_of_le_hyperplane _ (plane_le_hyperplane_of_ne h.ac h.ad)]

theorem rel_box (h : Four a b c d) (hi : i ≤ m) : Sim p (ι := Pairs p)
    (fun D x => X.a (basisShear a (eA b)) • X.phT i a b (-1) D x.1.1 ⊞₂ X.ζ (pl (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (pl 1 c d))
    fun D x => X.phT i a b 1 D x.1.2 ⊞₂ X.ζ (pl (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (pl 1 c d) := by
  have r := (rel_tilt X (q := p ^ i) h).box (Sim.refl fun _ _ => X.ζ (pl 1 c d))
  conv at r => enter [2, D, x]; rw [← shear_mul_shear_smul_zeta_plane X h, ← ValuePreservingAut.smul_box]
  simp only [tT_box X h hi, ValuePreservingAut.smul_box, shear_mul_shear_smul_zeta_plane X h] at r
  have l := (tT_sim X (i := i) h isUnit_one.neg fun x : Pairs p => x.1.1).smul
    fun _ _ => X.a (basisShear a (eA b) * basisShear c (eA d))
  simp only [shear_mul_shear_smul_phT X h] at l
  exact ((l.symm.box (.refl _)).box (.refl _)).trans
    (r.trans (((tT_sim X h isUnit_one _).box (.refl _)).box (.refl _)))

def IsTorusOffPlane (a c d : ℕ) (x : Ω.F) : Prop := ∃ (A B : Sm p m) (n : Lvl Ω) (D : ℕ) (t : (Kb p)ˣ),
  (A.FG ∧ A ≤ hyp 1 c ⊓ hyp 1 d) ∧ (B.FG ∧ B ≤ hyp 1 c ⊓ hyp 1 d) ∧ n.up = X.ζ A ∧ n.dn = X.ζ (hyp 1 a) ∧
    x = ofUnit (n.tor p D t)⁻¹ • X.ζ B

theorem isTorusOffPlane_phT (h : Four a b c d) (t : (Kb p)ˣ) : IsTorusOffPlane X a c d (X.phT i a b s D t) :=
  ⟨_, _, X.nl a, D, t, ⟨fg_span_singleton₂ _, le_inf (span_le_hyperplane (by simp [h.ac.symm])) (span_le_hyperplane (by simp [h.ad.symm]))⟩,
    ⟨planeModule_fg _ _ _ _, le_inf (ph_le_hyperplane_of_ne h.ac.symm h.bc.symm) (ph_le_hyperplane_of_ne h.ad.symm h.bd.symm)⟩,
    X.nl_up_eq_zeta_span_eA a, X.nameLevel_down a, rfl⟩

theorem isTorusOffPlane_shear_smul_phT (h : Four a b c d) (t : (Kb p)ˣ) : IsTorusOffPlane X a c d (X.a (basisShear a (eA b)) • X.phT i a b s D t) := by
  refine ⟨mv (basisShear a (eA b)) (sp (eA a)), ph i a b (s + 1), X.mvL (basisShear a (eA b)) (X.nl a), D, t,
    ⟨fg_mv.2 (fg_span_singleton₂ _), ?_⟩,
    ⟨planeModule_fg _ _ _ _, le_inf (ph_le_hyperplane_of_ne h.ac.symm h.bc.symm) (ph_le_hyperplane_of_ne h.ad.symm h.bd.symm)⟩, ?_, ?_, ?_⟩
  · rw [map_span_eq_span_apply, basisShear_apply]
    exact le_inf (span_le_hyperplane (by simp [h.ac.symm, h.bc.symm]))
      (span_le_hyperplane (by simp [h.ad.symm, h.bd.symm]))
  · rw [← X.a_zeta _ (.inl (fg_span_singleton₂ _)), ← X.nl_up_eq_zeta_span_eA]; rfl
  · rw [← mv_shear_of_le_hyperplane (eA b) (le_refl (hyp 1 a)), ← X.a_zeta _ (.inr (cof_hyp _ _)), ← X.nameLevel_down]; rfl
  · rw [ExactModuleSystem.phT, a_tor_inv, X.a_zeta _ (.inl (planeModule_fg _ _ _ _)), ← mv_shear_ph_eq_ph_add h.ab, one_smul]

variable {X} {x : Ω.F}

theorem cof_hyp_inf : Cof (hyp 1 c ⊓ hyp 1 d : Sm p m) := (cof_hyp _ _).inf (cof_hyp _ _)

theorem IsTorusOffPlane.keeps (h : Four a b c d) (hx : IsTorusOffPlane X a c d x) :
    (X.spl fg_scaledPlane cof_hyp_inf (isCompl_plane_hyp_inf_hyp h.cd)).Keeps x := by
  obtain ⟨A, B, n, D, t, hA, hB, up, dn, rfl⟩ := hx
  have le := fun {N} => X.laws.toExactModuleModularLaw.keeps_of_le (N := N) fg_scaledPlane cof_hyp_inf (isCompl_plane_hyp_inf_hyp h.cd)
  refine Lvl.CommutesWithLevel₂.keeps (Lvl.CommutesWithLevel₂.inv (Lvl.com_fn_of_keeps ?_ ?_ _)) (le (.inl hB.1) (.inr hB.2))
  · exact up ▸ le (.inl hA.1) (.inr hA.2)
  · exact dn ▸ X.laws.toExactModuleModularLaw.keeps_of_ge fg_scaledPlane cof_hyp_inf (isCompl_plane_hyp_inf_hyp h.cd) (.inr (cof_hyp _ _))
      (.inl (plane_le_hyperplane_of_ne h.ac h.ad))

theorem IsTorusOffPlane.over (h : Four a b c d) (hx : IsTorusOffPlane X a c d x) :
    ∀ l ∈ ({c, d} : Finset ℕ), X.Over {N | LivesOffFrameVector 1 l N} x := fun l hl => by
  obtain ⟨A, B, n, D, t, hA, hB, up, dn, rfl⟩ := hx
  obtain ⟨le, ne⟩ : (hyp 1 c ⊓ hyp 1 d : Sm p m) ≤ hyp 1 l ∧ a ≠ l := by
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact ⟨inf_le_left, h.ac⟩
    · obtain rfl := Finset.mem_singleton.1 hl
      exact ⟨inf_le_right, h.ad⟩
  refine .unit (.inv (.fn ?_ ?_ _)) (.zeta (.inl ⟨hB.1, hB.2.trans le⟩))
  · exact up ▸ .zeta (.inl ⟨hA.1, hA.2.trans le⟩)
  · exact dn ▸ .zeta (.inr ⟨cof_hyp _ _, mem_hyp.2 (Finsupp.single_eq_of_ne ne)⟩)

theorem sim_of_sim_box_zeta_plane (h : Four a b c d) (hi : i ≤ m) {x y : ℕ → ι → Ω.F} (hx : ∀ D l, IsTorusOffPlane X a c d (x D l))
    (hy : ∀ D l, IsTorusOffPlane X a c d (y D l))
    (r : Sim p (fun D l => x D l ⊞₂ X.ζ (pl (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (pl 1 c d))
      fun D l => y D l ⊞₂ X.ζ (pl (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (pl 1 c d)) : Sim p x y := by
  let n := X.spl fg_scaledPlane cof_hyp_inf (isCompl_plane_hyp_inf_hyp h.cd)
  have z : n.Keeps (X.ζ (pl (p ^ (m + 1 - i)) c d)) :=
    X.laws.toExactModuleModularLaw.keeps_of_le fg_scaledPlane cof_hyp_inf (isCompl_plane_hyp_inf_hyp h.cd) (.inl fg_scaledPlane) (.inl plane_le_plane_one)
  obtain ⟨e, he⟩ := Sim.cancel n.opp (fun D l => n.opp.keeps_box ((hx D l).keeps h) z)
    (fun D l => n.opp.keeps_box ((hy D l).keeps h) z) r
  refine ⟨e, he.mono fun D hD l => ?_⟩
  refine ExactModuleSystem.near_of_near_box_zeta_iSup_ln 1 {c, d} (j := fun _ => i) (fun _ _ => hi.trans m.le_succ) ((hx D l).over h) ((hy D l).over h) ?_
  exact plane_pow_eq_iSup_ln (p := p) (m := m) c d i ▸ hD l

variable (X) in
theorem baseRel (hi : i ≤ m) (h : a ≠ b) : X.BaseRel i a b := by
  obtain ⟨c, d, h⟩ := exists_four h
  exact sim_of_sim_box_zeta_plane h hi (fun _ _ => isTorusOffPlane_shear_smul_phT X h _) (fun _ _ => isTorusOffPlane_phT X h _) (rel_box X h hi)

end AbcFoundations.WittJets.TwoPlanes
