import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.LawsStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcNumberFields.DegreeFree AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private def residue (v : WittVec p) : ℕ →₀ Kb p := v.mapRange WittVector.constantCoeff (map_zero _)

private def reduction (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* Kb p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (Kb p)

private def reducedMap (g : FinitaryGLZModPow p m) : (ℕ →₀ Kb p) →ₗ[Kb p] (ℕ →₀ Kb p) :=
  Finsupp.linearCombination (Kb p) fun l => (g.1 (eA l)).mapRange (reduction p m) (map_zero _)

private theorem reduction_natCast (x : ZMod (p ^ (m + 1))) : reduction p m x = (x.val : Kb p) := by
  rw [reduction, ZMod.castHom_apply, ZMod.cast_eq_val]

private theorem reducedMap_mapRange (g : FinitaryGLZModPow p m) (a : AA p m) :
    reducedMap g (a.mapRange (reduction p m) (map_zero _)) = (g.1 a).mapRange (reduction p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [Finsupp.mapRange_add (map_add _), map_add, hx, hy, map_add, Finsupp.mapRange_add (map_add _)]
  | single l c =>
    rw [Finsupp.mapRange_single, reducedMap, Finsupp.linearCombination_single]
    have : (Finsupp.single l c : AA p m) = c • eA l := by simp
    rw [this, map_smul]
    ext k
    simp [map_mul]

private theorem reducedMap_inv (g : FinitaryGLZModPow p m) (x : ℕ →₀ Kb p) : reducedMap g⁻¹ (reducedMap g x) = x := by
  have : (reducedMap g⁻¹).comp (reducedMap g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l c => ?_
    have e : reducedMap g (Finsupp.single l c) = c • (g.1 (eA l)).mapRange (reduction p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, LinearMap.id_apply, e, map_smul, reducedMap_mapRange]
    have : (g⁻¹).1 (g.1 (eA l)) = eA l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    rw [this]
    ext k
    simp [Finsupp.single_apply]
  exact congrArg (fun f : (ℕ →₀ Kb p) →ₗ[Kb p] (ℕ →₀ Kb p) => f x) this

private theorem residue_moveVec (g : FinitaryGLZModPow p m) (v : WittVec p) : residue (moveVec g v) = reducedMap g (residue v) := by
  unfold residue
  rw [reducedMap, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by intros; simp),
    moveVec]
  ext k
  simp only [Finsupp.mapRange_apply, Finsupp.sum_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun l _ => ?_
  rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, liftVec, Finsupp.mapRange_apply,
    Finsupp.mapRange_apply, map_mul, map_natCast, reduction_natCast]

private theorem unimodular_iff (v : WittVec p) : v.Unimodular ↔ residue v ≠ 0 := by
  constructor
  · rintro ⟨l, hl⟩ h
    have := (hl.map (WittVector.constantCoeff : Witt p →+* Kb p)).ne_zero
    exact this (by simpa [residue] using DFunLike.congr_fun h l)
  · intro h
    obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 h
    exact ⟨l, WittVector.isUnit_of_coeff_zero_ne_zero _ (by simpa [residue] using hl)⟩

private theorem unimodular_moveVec (g : FinitaryGLZModPow p m) {v : WittVec p} (hv : v.Unimodular) : (moveVec g v).Unimodular := by
  rw [unimodular_iff] at hv ⊢
  intro h
  rw [residue_moveVec] at h
  exact hv (by rw [← reducedMap_inv g (residue v), h, map_zero])

private theorem nameOf_ne_zero {A : Type} [Fintype A] (k : A) : nameOf A k ≠ 0 := Nat.succ_ne_zero _

private theorem rowVec_name {A : Type} [Fintype A] (r : A → Witt p) (k : A) : rowVec r (nameOf A k) = r k := by
  classical
  simp [rowVec, Finsupp.finsetSum_apply, Finsupp.single_apply, (nameOf A).injective.eq_iff]

private theorem rowVec_off {A : Type} [Fintype A] (r : A → Witt p) {l : ℕ} (hl : ∀ k, nameOf A k ≠ l) :
    rowVec r l = 0 := by
  classical
  simp [rowVec, Finsupp.finsetSum_apply, hl]

private theorem rowVec_unimodular {A σ : Type} [Fintype A] {w : Matrix σ A (Witt p)} (hw : IsFrame w) (α : σ) :
    (rowVec (w α)).Unimodular := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 (hw.ne_zero α)
  exact ⟨nameOf A k, by rw [rowVec_name]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hk⟩

private theorem val_intCast_sub (n : ℤ) :
    (p : Witt p) ^ (m + 1) ∣ (((n : ZMod (p ^ (m + 1))).val : ℕ) : Witt p) - (n : Witt p) := by
  have e : (((n : ZMod (p ^ (m + 1))).val : ℕ) : Witt p) = (((n : ZMod (p ^ (m + 1))).val : ℤ) : Witt p) := by
    norm_cast
  refine ⟨-((n / ((p ^ (m + 1) : ℕ) : ℤ) : ℤ) : Witt p), ?_⟩
  rw [e, ZMod.val_intCast, Int.emod_def]
  push_cast
  ring

omit [Fact p.Prime] in
private theorem sum_smul_basisVector_apply_nameOf {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) (β : A) :
    (∑ γ, c γ • (eA (nameOf A γ) : AA p m)) (nameOf A β) = c β := by
  classical
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply, (nameOf A).injective.eq_iff]

omit [Fact p.Prime] in
private theorem sum_smul_basisVector_apply_eq_zero {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) {l : ℕ} (hl : ∀ β, nameOf A β ≠ l) :
    (∑ γ, c γ • (eA (nameOf A γ) : AA p m)) l = 0 := by
  classical
  simp [Finsupp.finsetSum_apply, hl]

private theorem moveVec_rowVec (g : FinitaryGLZModPow p m) {A : Type} [Fintype A] (r : A → Witt p) :
    moveVec g (rowVec r) = ∑ k, r k • liftVec (g.1 (eA (nameOf A k))) := by
  rw [moveVec, rowVec, ← Finsupp.sum_finsetSum_index (h := fun l x => x • liftVec (g.1 (eA l))) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  exact Finset.sum_congr rfl fun k _ => Finsupp.sum_single_index (zero_smul _ _)

section Move
variable {A A' σ : Type} [Fintype A] [Fintype A'] (g : FinitaryGLZModPow p m) (L : Matrix A A' ℤ)
  (hg : ∀ k, g.1 (eA (nameOf A k)) = ∑ β, (L k β : ZMod (p ^ (m + 1))) • (eA (nameOf A' β) : AA p m))
include hg

private theorem moveVec_rowVec_off (r : A → Witt p) {l : ℕ} (hl : ∀ β, nameOf A' β ≠ l) : moveVec g (rowVec r) l = 0 := by
  rw [moveVec_rowVec, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finsupp.smul_apply, liftVec, Finsupp.mapRange_apply, hg, sum_smul_basisVector_apply_eq_zero _ hl]
  simp

private theorem moveVec_rowVec_congr (w : Matrix σ A (Witt p)) (α : σ) :
    (moveVec g (rowVec (w α))).Congr (m + 1) (rowVec ((w * L.map (Int.cast : ℤ → Witt p)) α)) := by
  intro l
  by_cases hl : ∃ β, nameOf A' β = l
  · obtain ⟨β, rfl⟩ := hl
    rw [rowVec_name, Matrix.mul_apply, moveVec_rowVec, Finsupp.finsetSum_apply, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, liftVec, Finsupp.mapRange_apply, hg, sum_smul_basisVector_apply_nameOf, Matrix.map_apply, ← mul_sub]
    exact Dvd.dvd.mul_left (val_intCast_sub _) _
  · simp only [not_exists] at hl
    rw [moveVec_rowVec_off g L hg _ hl, rowVec_off _ hl, sub_zero]
    exact dvd_zero _
end Move

theorem rulePull : RulePull := by
  intro spec move names p _ _ W _ D S U lam m hU hI ok R A A' σ _ _ _ _ _ Z L w a hZ hLZ hw
  obtain ⟨g, g0, gh, hg⟩ := names p m Z L hZ hLZ
  have image : ∀ k, variableMap₂ (carrier m Z) (fm (Function.Embedding.refl ℕ) (g.1 (eA (nameOf A k)))) =
      fun ω => ∑ β, (L k β : ZMod (p ^ (m + 1))) * Z β ω := by
    intro k
    rw [hg k, fm, JetTheory.SubspacePoints.form_sum]
    funext ω
    simp only [variableMap₂, Function.comp_apply, JetTheory.lin]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← spec p m Z hZ β]
    rfl
  unfold ruleOf
  rw [JetTheory.renaming_smul_finsetBoxSum, JetTheory.renaming_smul_finsetBoxSum]
  refine congrArg _ (funext fun α => ?_)
  rw [JetTheory.renaming_smul_finsetBoxSum, JetTheory.renaming_smul_finsetBoxSum]
  refine congrArg _ (funext fun j => ?_)
  rw [smul_comm _ (a (α, j)), smul_comm _ (a (α, j))]
  congr 1
  have hv0 : rowVec (w α) 0 = 0 := rowVec_off _ nameOf_ne_zero
  have hvU := rowVec_unimodular hw α
  have hj : (j : ℕ) + 1 ≤ m + 1 := by omega
  have compat : ∀ l, rowVec (w α) l ≠ 0 →
      variableMap₂ (carrier m fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω)
                   (fm (Function.Embedding.refl ℕ) (eA l : AA p m)) =
        variableMap₂ (carrier m Z) (fm (Function.Embedding.refl ℕ) (g.1 (eA l))) := by
    intro l hl
    obtain ⟨k, rfl⟩ : ∃ k, nameOf A k = l := by
      by_contra hn
      exact hl (rowVec_off _ fun k hk => hn ⟨k, hk⟩)
    rw [spec p m _ hLZ k, image k]
  rw [move p W D S U lam m hU hI ok R (carrier m Z) _ g (rowVec (w α)) _ hv0 hvU hj g0 gh compat,
    R.Λ.congr _ _ _ (moveVec_rowVec_off g L hg _ nameOf_ne_zero) (rowVec_off _ nameOf_ne_zero)
      (unimodular_moveVec g hvU) hj (moveVec_rowVec_congr g L hg w α)]

end AbcNumberFields.DegreeFree.Continued
