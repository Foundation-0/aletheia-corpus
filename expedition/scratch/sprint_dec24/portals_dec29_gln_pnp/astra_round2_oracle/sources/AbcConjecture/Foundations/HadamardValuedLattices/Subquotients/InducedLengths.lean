module

public import AbcConjecture.Foundations.HadamardValuedLattices.Subquotients.KroneckerProduct

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.TateTwistSubquotients
universe u
open PP PP.Sub
variable {R : Type} [CommRing R]

theorem isPreLen_rescale (M : PreLen.{u} R) (c : ℝ≥0) : IsPreLen M.toPP fun A B => c * M.rel A B where
  rel_of_le h := by rw [M.rel_of_le h, mul_zero]
  rel_inf A B := by rw [M.rel_inf]
  rel_add h h' := by rw [M.rel_add h h', mul_add]
  rel_map t A B := by rw [M.rel_map]

private theorem iSup_ne_top_of_mul {c : ℝ≥0} (hc : c ≠ 0) {f : ℕ → ℝ≥0∞} (h : (⨆ n, c * f n) ≠ ∞) :
    (⨆ n, f n) ≠ ∞ := fun e => h (by rw [← ENNReal.mul_iSup, e, ENNReal.mul_top (by simpa using hc)])

private theorem tendsto_mul_zero (c : ℝ≥0) {f : ℕ → ℝ≥0∞} (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => c * f n) atTop (𝓝 0) := by
  simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.coe_ne_top (r := c)))

theorem isFLen_rescale (M : FiniteLengthSystem.{u} R) (c : ℝ≥0) (hc : c ≠ 0) (h) :
    IsFLen (PreLen.of M.toPP (fun A B => c * M.rel A B) h) where
  strict e := M.strict ((mul_eq_zero.1 e).resolve_left (by simpa using hc))
  complete :=
    { up A hA hb := by
        obtain ⟨B, h₀, lim⟩ := M.complete.up A hA (iSup_ne_top_of_mul hc hb)
        exact ⟨B, fun n => mul_eq_zero_of_right _ (h₀ n), tendsto_mul_zero c lim⟩
      down A hA hb := by
        obtain ⟨B, h₀, lim⟩ := M.complete.down A hA (iSup_ne_top_of_mul hc hb)
        exact ⟨B, fun n => mul_eq_zero_of_right _ (h₀ n), tendsto_mul_zero c lim⟩ }
  fin := ENNReal.mul_ne_top ENNReal.coe_ne_top M.fin

section Sq
variable {κ : Type} [Fintype κ]

theorem isPreLen_sq (M : PreLen.{u} R) (A B : M.toPP.Sub κ) (hBA : B ≤ A) :
    IsPreLen (PP.sq A B hBA) fun S T => M.rel (sqLift S) (sqLift T) where
  rel_of_le h := M.rel_of_le (sqLift_le.2 h)
  rel_inf S T := by rw [sqLift_inf, M.rel_inf]
  rel_add h h' := M.rel_add (sqLift_le.2 h) (sqLift_le.2 h')
  rel_map t S T := by
    rw [sqLift_sup, sqLift_map, sqLift_comap, sup_assoc, sup_eq_right.2 (rows_le_sqLift T), M.rel_map]
    refine M.rel_congr ?_
    rw [inf_comm (Sub.comap _ _), ← inf_assoc, inf_eq_left.2 (sqLift_le_rows S)]

theorem isFLen_sq (M : Len.{u} R) (A B : M.toPP.Sub κ) (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (h') :
    IsFLen (PreLen.of (PP.sq A B hBA) (fun S T => M.rel (sqLift S) (sqLift T)) h') where
  strict e := sqLift_le.1 (M.strict e)
  complete :=
    { up S hS hb := by
        obtain ⟨X, h₀, lim⟩ := M.complete.up (fun n => sqLift (S n)) (fun _ _ l => sqLift_le.2 (hS l)) hb
        have low : B.rows _ ≤ X := (rows_le_sqLift (S 0)).trans (M.strict (h₀ 0))
        have high : X ≤ A.rows _ := M.strict <| le_zero_iff.1 <|
          ge_of_tendsto' lim fun n => M.rel_anti_right X (sqLift_le_rows (S n))
        refine ⟨sqRes hBA X, ?_⟩
        change (∀ n, M.rel _ (sqLift _) = 0) ∧ Tendsto (fun n => M.rel (sqLift _) _) _ _
        rw [sqLift_sqRes_of_le low high]
        exact ⟨h₀, lim⟩
      down S hS hb := by
        obtain ⟨X, h₀, lim⟩ := M.complete.down (fun n => sqLift (S n)) (fun _ _ l => sqLift_le.2 (hS l)) hb
        have high : X ≤ A.rows _ := (M.strict (h₀ 0)).trans (sqLift_le_rows (S 0))
        have low : B.rows _ ≤ X := M.strict <| le_zero_iff.1 <|
          ge_of_tendsto' lim fun n => M.rel_mono_left (rows_le_sqLift (S n)) X
        refine ⟨sqRes hBA X, ?_⟩
        change (∀ n, M.rel (sqLift _) _ = 0) ∧ Tendsto (fun n => M.rel _ (sqLift _)) _ _
        rw [sqLift_sqRes_of_le low high]
        exact ⟨h₀, lim⟩ }
  fin := by
    change M.rel (sqLift _) (sqLift _) ≠ ∞
    rw [sqLift_top, sqLift_bot, M.rel_rows]
    simpa using h
end Sq

section Pi
variable {J : Type} {ι κ : Type} [Fintype ι] [Fintype κ]
section Comp
variable {N : J → PP.{u} R}
def piIso (N : J → PP.{u} R) (ι : Type) [Fintype ι] : (∀ j, (N j).Sub ι) ≃o (PP.pi N).Sub ι where
  toFun := piSub
  invFun := piComp
  left_inv := piComp_piSub
  right_inv := piSub_piComp
  map_rel_iff' := piSub_le
theorem piComp_mono {A B : (PP.pi N).Sub ι} (h : A ≤ B) (j : J) : piComp A j ≤ piComp B j :=
  (piIso N ι).symm.monotone h j
theorem piComp_inf (A B : (PP.pi N).Sub ι) (j : J) : piComp (A ⊓ B) j = piComp A j ⊓ piComp B j :=
  congrFun ((piIso N ι).symm.map_inf A B) j
theorem piComp_sup (A B : (PP.pi N).Sub ι) (j : J) : piComp (A ⊔ B) j = piComp A j ⊔ piComp B j :=
  congrFun ((piIso N ι).symm.map_sup A B) j
theorem piComp_map (t : Matrix κ ι R) (A : (PP.pi N).Sub ι) (j : J) : piComp (A.map t) j = (piComp A j).map t := by
  conv_lhs => rw [← piSub_piComp A, ← piSub_map, piComp_piSub]
theorem piComp_comap (t : Matrix κ ι R) (A : (PP.pi N).Sub κ) (j : J) :
    piComp (A.comap t) j = (piComp A j).comap t := by
  conv_lhs => rw [← piSub_piComp A, ← piSub_comap, piComp_piSub]
end Comp

variable [Fintype J]
theorem isPreLen_pi (M : J → FiniteLengthSystem.{u} R) : IsPreLen (PP.pi fun j => (M j).toPP)
    fun A B => ∑ j, (M j).rel (piComp A j) (piComp B j) where
  rel_of_le h := Finset.sum_eq_zero fun j _ => (M j).rel_of_le (piComp_mono h j)
  rel_inf A B := by simp only [piComp_inf, PreLen.rel_inf]
  rel_add h h' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (M j).rel_add (piComp_mono h j) (piComp_mono h' j)
  rel_map t A B := by simp only [piComp_sup, piComp_map, piComp_comap, PreLen.rel_map]

private theorem iSup_ne_top_of_sum {f : ℕ → J → ℝ≥0∞} (h : (⨆ n, ∑ j, f n j) ≠ ∞) (j : J) : (⨆ n, f n j) ≠ ∞ :=
  ne_top_of_le_ne_top h (iSup_mono fun _ => Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))

private theorem tendsto_sum_zero {f : ℕ → J → ℝ≥0∞} (h : ∀ j, Tendsto (fun n => f n j) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ j, f n j) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum Finset.univ fun j _ => h j

theorem isFLen_pi (M : J → FiniteLengthSystem.{u} R) (h) : IsFLen (PreLen.of (PP.pi fun j => (M j).toPP)
    (fun A B => ∑ j, (M j).rel (piComp A j) (piComp B j)) h) where
  strict {_ _ A B} e := (piIso _ _).symm.le_iff_le.1 fun j =>
    (M j).strict (Finset.sum_eq_zero_iff.1 e j (Finset.mem_univ j))
  complete :=
    { up A hA hb := by
        choose B h₀ lim using fun j => (M j).complete.up (fun n => piComp (A n) j)
          (fun _ _ l => piComp_mono (hA l) j) (iSup_ne_top_of_sum hb j)
        refine ⟨piSub B, fun n => ?_, ?_⟩
        · exact Finset.sum_eq_zero fun j _ => by rw [piComp_piSub, h₀]
        · exact tendsto_sum_zero fun j => by simpa only [piComp_piSub] using lim j
      down A hA hb := by
        choose B h₀ lim using fun j => (M j).complete.down (fun n => piComp (A n) j)
          (fun _ _ l => piComp_mono (hA l) j) (iSup_ne_top_of_sum hb j)
        refine ⟨piSub B, fun n => ?_, ?_⟩
        · exact Finset.sum_eq_zero fun j _ => by rw [piComp_piSub, h₀]
        · exact tendsto_sum_zero fun j => by simpa only [piComp_piSub] using lim j }
  fin := ENNReal.sum_ne_top.2 fun j _ => FiniteLengthSystem.rel_ne_top _ _

end Pi

end AbcFoundations.TateTwistSubquotients
