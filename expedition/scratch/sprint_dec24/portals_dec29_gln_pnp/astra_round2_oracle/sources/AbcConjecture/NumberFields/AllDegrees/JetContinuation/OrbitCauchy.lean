import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Statement
import AbcConjecture.Foundations.WittJets.LevelOperators.Specialization
import AbcConjecture.Foundations.WittJets.LevelOperators.FineFunctions

open Filter
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcNumberFields.DegreeFree AbcFoundations AbcFoundations.HCone AbcFoundations.WittJets AbcFoundations.WittJets.ExactModuleSystem
open AbcFoundations.JetTheory (Kb AA)

variable {p : ℕ} [Fact p.Prime]

private theorem rootLetter_add_pow (D e : ℕ) (t : Kb p) : rootLetter (D + e) t ^ p ^ e = rootLetter D t := by
  apply (iterateFrobeniusEquiv (Kb p) p D).injective
  conv_rhs => rw [rootLetter, RingEquiv.apply_symm_apply,
    ← (iterateFrobeniusEquiv (Kb p) p (D + e)).apply_symm_apply t]
  simp only [rootLetter, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← pow_mul, ← pow_add, add_comm e D]

private theorem meshFloor_add_period (D e : ℕ) (a : ℝ) :
    flr p (D + e) (a + 1 / (p : ℝ) ^ D) = flr p (D + e) a + ((p ^ e : ℕ) : ℤ) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  unfold flr
  rw [← Int.floor_add_natCast]
  congr 1
  rw [pow_add]
  push_cast
  field_simp

private def PeriodicUnit {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (N : Lvl M) (p D : ℕ) (u : (End M)ˣ) : Prop :=
  ∃ φ : ℝ → Kˣ, IsSimp φ ∧ Per p D φ ∧ u.1 = N.fn fun a => (φ a : K)

section Periodic
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {N : Lvl M} {D : ℕ}

omit [Fact p.Prime] in
private theorem PeriodicUnit.inv {u : (End M)ˣ} (h : PeriodicUnit N p D u) : PeriodicUnit N p D u⁻¹ := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  refine ⟨fun a => (φ a)⁻¹, hs.map _, fun a => by simp only [hper a], Units.inv_eq_of_mul_eq_one_right ?_⟩
  beta_reduce
  rw [hu, Lvl.fn, Lvl.fn, ← cellCalculus_mul (hs.map Units.val) (hs.map fun x : Kˣ => ((x⁻¹ : Kˣ) : K)),
    ← cellFunction_one (C := N.cells)]
  congr 1
  funext a
  simp

omit [Fact p.Prime] in
private theorem PeriodicUnit.near {u : (End M)ˣ} (h : PeriodicUnit N p D u) {c : ℝ} {y : M.F} (hy : N.IsFinePeriodic p D c y) :
    Near (ofUnit u • y) y (c / (p : ℝ) ^ D) := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  obtain ⟨ψ, hs', hper', hu'⟩ := PeriodicUnit.inv ⟨φ, hs, hper, hu⟩
  refine near_unit_iff.2 ⟨?_, ?_⟩
  · rw [hu]
    exact hy _ (hs.map _) fun a => by simp only [hper a]
  · rw [hu']
    exact hy _ (hs'.map _) fun a => by simp only [hper' a]
end Periodic

section Words
variable {m : ℕ} {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} (X : ExactModuleSystem m Ω κ)

private theorem tor_add_eq (D e : ℕ) (s : (Kb p)ˣ) :
    PeriodicUnit (X.nl 0) p D (((X.nl 0).tor p D (s ^ p ^ e))⁻¹ * (X.nl 0).tor p (D + e) s) := by
  refine ⟨fun a => s ^ (flr p (D + e) a - ((p ^ e : ℕ) : ℤ) * flr p D a),
    ((IsSimp.of_int (measurable_id.mul_const _).floor).map₂ (IsSimp.of_int (measurable_id.mul_const _).floor)
      fun k k' : ℤ => s ^ (k - ((p ^ e : ℕ) : ℤ) * k')), fun a => ?_, ?_⟩
  · have h0 := meshFloor_add_period (p := p) D 0 a
    rw [add_zero, pow_zero, Nat.cast_one] at h0
    simp only
    rw [meshFloor_add_period, h0]
    congr 1
    ring
  · rw [Units.val_mul, ← map_inv, Lvl.tor_val, Lvl.tor_val, Lvl.fn, Lvl.fn, ← cellCalculus_mul]
    · congr 1
      funext a
      simp only [Pi.mul_apply]
      rw [← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul]
      congr 1
      rw [inv_zpow', ← zpow_natCast, ← zpow_mul, ← zpow_add]
      congr 1
      push_cast
      ring
    · exact (IsSimp.of_int (measurable_id.mul_const _).floor).map _
    · exact (IsSimp.of_int (measurable_id.mul_const _).floor).map _

private theorem gam_root_add (D e : ℕ) (w : AA p m) (t : Kb p) : ∃ u : (End Ω)ˣ, PeriodicUnit (X.nl 0) p D u ∧
    X.gam 0 w (D + e) (rootLetter (D + e) t) = ofUnit u⁻¹ * X.gam 0 w D (rootLetter D t) * ofUnit u := by
  by_cases ht : rootLetter (D + e) t = 0
  · have ht' : rootLetter D t = 0 := by rw [← rootLetter_add_pow D e, ht, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    refine ⟨1, ⟨fun _ => 1, IsSimp.const _, fun _ => rfl, ?_⟩, ?_⟩
    · simp only [Units.val_one]
      exact (cellFunction_one (C := (X.nl 0).cells)).symm
    · rw [ht, ht', gam_zero, gam_zero, inv_one, map_one, one_mul, one_mul]
  · set s := Units.mk0 _ ht
    have hr : rootLetter D t ≠ 0 := by
      rw [← rootLetter_add_pow D e]
      exact pow_ne_zero _ ht
    have hrs : Units.mk0 _ hr = s ^ p ^ e := Units.ext (by simp [s, rootLetter_add_pow])
    refine ⟨_, tor_add_eq X D e s, ?_⟩
    simp only [ExactModuleSystem.gam, ht, hr, ↓reduceDIte, hrs, map_mul, map_inv]
    group
    rfl

private theorem wordPoint_rootWord_cons (D : ℕ) (l : AA p m × Kb p) (u : List (AA p m × Kb p)) :
    X.pw D (rootWord D (l :: u)) = X.gam 0 l.1 D (rootLetter D l.2) • X.pw D (rootWord D u) := by
  simp only [pw, gw, rootWord, List.map_cons, List.prod_cons, mul_smul]

private theorem fine_wordPoint_rootWord (u : List (AA p m × Kb p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, (X.nl 0).IsFinePeriodic p D c (X.pw D (rootWord D u)) := by
  obtain ⟨c, hc⟩ := X.wordProduct_levelFixed (u.map fun l => (l.1, fun k : ℕ => rootLetter k l.2))
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have e : X.pf (u.map fun l => (l.1, fun k : ℕ => rootLetter k l.2)) D D = X.pw D (rootWord D u) := by
    simp only [pf, WittWord.at, rootWord, List.map_map]
    rfl
  exact e ▸ hD D

private theorem orbitCauchy : OrbitCauchy X := by
  intro u
  induction u with
  | nil =>
    refine ⟨0, Eventually.of_forall fun D D' _ => ?_⟩
    rw [zero_div]
    exact Near.refl _ le_rfl
  | cons l u ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨c₁, h₁⟩ := fine_wordPoint_rootWord X u
    obtain ⟨c₂, h₂⟩ := fine_wordPoint_rootWord X (l :: u)
    refine ⟨c₂ + 3 * (c₁ + 3 * C), ?_⟩
    filter_upwards [hC, h₁, h₂] with D hC h₁ h₂ D' hD'
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hD'
    obtain ⟨v, hv, hg⟩ := gam_root_add X D e l.1 l.2
    rw [wordPoint_rootWord_cons] at h₂ ⊢
    rw [wordPoint_rootWord_cons, hg, mul_smul, mul_smul]
    have hxy := hC (D + e) hD'
    have n₁ := (hv.near (h₁.near hxy)).trans hxy.symm
    have n₃ : Near (X.gam 0 l.1 D (rootLetter D l.2) • ofUnit v • X.pw (D + e) (rootWord (D + e) u))
        (X.gam 0 l.1 D (rootLetter D l.2) • X.pw D (rootWord D u)) ((c₁ + 3 * C) / (p : ℝ) ^ D) :=
      (n₁.smul _).mono (le_of_eq (by ring))
    have n₄ := hv.inv.near (h₂.near n₃.symm)
    exact (n₃.symm.trans n₄.symm).mono (le_of_eq (by ring))
end Words

theorem orbitCauchyAll : OrbitCauchyAll := fun _ _ _ _ _ X _ => orbitCauchy X

end AbcNumberFields.DegreeFree.Continued
