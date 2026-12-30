import PCurvature.KatzTheorems.BoundedPoles
import PCurvature.KatzTheorems.LargePrimes
namespace PCurvatureTheory.Katz
open Polynomial Filter IsLocalRing
open HahnSeries (single)
open scoped LaurentSeries
variable {K ι : Type*} [Field K] [Fintype ι] {R : Subring K} {f : K⸨X⸩} {C : Matrix ι ι K⸨X⸩} {w : ι → K⸨X⸩}

theorem mem_range_lmap : f ∈ (lmap R.subtype).range ↔ ∀ k, f.coeff k ∈ R :=
  ⟨by rintro ⟨g, rfl⟩ k; exact (g.coeff k).2,
    fun h => ⟨⟨fun k => ⟨_, h k⟩, f.isPWO_support.mono fun _ h e => h (Subtype.ext e)⟩, rfl⟩⟩

noncomputable def seriesOver (R : Subring K) : Subring K⸨X⸩ :=
  (lmap R.subtype).range.copy {f | ∀ k, f.coeff k ∈ R} (Set.ext fun _ => mem_range_lmap.symm)

theorem inv_mem_over (h : f ∈ seriesOver R) (hi : (f.coeff f.order)⁻¹ ∈ R) : f⁻¹ ∈ seriesOver R := by
  by_cases h0 : f = 0
  · simp [h0]
  obtain ⟨g, rfl⟩ := mem_range_lmap.2 h
  have hg : g ≠ 0 := by rintro rfl; simp at h0
  have h1 := mt HahnSeries.coeff_order_eq_zero.1 h0
  have e : g.order = (lmap R.subtype g).order :=
    le_antisymm (HahnSeries.order_le_of_coeff_ne_zero fun e => h1 (congrArg Subtype.val e))
      (HahnSeries.order_le_of_coeff_ne_zero (by simpa))
  obtain ⟨u, rfl⟩ : IsUnit g := HahnSeries.isUnit_iff.2 <| isUnit_iff_exists_inv.2
    ⟨⟨_, hi⟩, by rw [HahnSeries.leadingCoeff_eq, e]; exact Subtype.ext (mul_inv_cancel₀ h1)⟩
  exact mem_range_lmap.1 ⟨_, map_units_inv _ u⟩

theorem single_mem_over {a : K} (h : a ∈ R) (n : ℤ) : single n a ∈ seriesOver R := fun k => by
  by_cases e : k = n <;> simp [e, h]

theorem pow_mem_over (hC : ∀ i j, C i j ∈ seriesOver R) (hw : ∀ j, w j ∈ seriesOver R) (n : ℕ) (j : ι) : (nabla C ^ n) w j ∈ seriesOver R := by
  induction n generalizing j with
  | zero => exact hw j
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, nabla_apply]
    exact add_mem (fun k => mul_mem (intCast_mem R k) (ih j k)) (sum_mem fun i _ => mul_mem (ih i) (hC i j))

variable [CharZero K]

noncomputable def global (K : Type*) [Field K] [CharZero K] : Subfield K⸨X⸩ where
  carrier := {f | f ∈ seriesOver (Subalgebra.algebraicClosure ℤ K).toSubring ∧ ∀ᶠ v in large K, f ∈ seriesOver v.toSubring}
  zero_mem' := ⟨zero_mem _, .of_forall fun _ => zero_mem _⟩
  one_mem' := ⟨one_mem _, .of_forall fun _ => one_mem _⟩
  neg_mem' h := ⟨neg_mem h.1, by filter_upwards [h.2] with v h using neg_mem h⟩
  add_mem' h h' := ⟨add_mem h.1 h'.1, by filter_upwards [h.2, h'.2] with v h h' using add_mem h h'⟩
  mul_mem' h h' := ⟨mul_mem h.1 h'.1, by filter_upwards [h.2, h'.2] with v h h' using mul_mem h h'⟩
  inv_mem' f h := have ha : IsAlgebraic ℤ (f.coeff f.order) := h.1 _
    ⟨inv_mem_over h.1 ha.inv, by filter_upwards [h.2, eventually_mem ha.inv] with v h h' using inv_mem_over h h'⟩

theorem single_mem_global {a : K} (h : IsAlgebraic ℤ a) (n : ℤ) : single n a ∈ global K :=
  ⟨single_mem_over (R := (Subalgebra.algebraicClosure ℤ K).toSubring) h n, by
    filter_upwards [eventually_mem h] with v h using single_mem_over (R := v.toSubring) h n⟩

variable (hC : ∀ i j, C i j ∈ global K) (hw : ∀ j, w j ∈ global K)
include hC hw

theorem isAlgebraic_pow (n : ℕ) (j : ι) (k : ℤ) : IsAlgebraic ℤ (((nabla C ^ n) w j).coeff k) :=
  pow_mem_over (fun i j => (hC i j).1) (fun j => (hw j).1) n j k

theorem exists_reduction : ∀ᶠ v : ValuationSubring K in large K, ∃ (C' : Matrix ι ι (ResidueField v)⸨X⸩) (w' : _), ∀ (P : ℤ[X]) j k,
    (aeval (nabla C') P w' j).coeff k = 0 ↔ v.valuation ((aeval (nabla C) P w j).coeff k) < 1 := by
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => (hC i j).2, eventually_all.2 fun j => (hw j).2] with v h h'
  have lift {f : K⸨X⸩} (h : f ∈ seriesOver v.toSubring) : ∃ g : v⸨X⸩, lmap v.subtype g = f := mem_range_lmap.2 h
  obtain ⟨C, rfl⟩ : ∃ D : Matrix ι ι v⸨X⸩, D.map (lmap v.subtype) = C := by
    choose D e using fun i j => lift (h i j)
    exact ⟨.of D, Matrix.ext e⟩
  obtain ⟨w, rfl⟩ : ∃ u : ι → v⸨X⸩, lmap v.subtype ∘ u = w := by
    choose u e using fun j => lift (h' j)
    exact ⟨u, funext e⟩
  refine ⟨C.map (lmap (residue v)), lmap (residue v) ∘ w, fun P j k => ?_⟩
  rw [aeval_nabla_map, aeval_nabla_map]
  exact residue_eq_zero _

theorem stable_of_nilpotent
    (h : ∃ᶠ v in large K, ∃ P : ℤ[X], P.Monic ∧ ∀ j k, v.valuation ((aeval (nabla C) P w j).coeff k) < 1) : ∃ m, w ∈ stable C m := by
  obtain ⟨m, -, hm⟩ := exists_deep fun x : Fin (Fintype.card ι + 1) × ι => (nabla C ^ x.1.1) w x.2
  refine ⟨m, fun n j k hk => eq_zero_of_frequently (isAlgebraic_pow hC hw n j k) ((h.and_eventually (exists_reduction hC hw)).mono ?_)⟩
  rintro v ⟨⟨P, hP, h⟩, C', w', e⟩
  obtain ⟨a, ha⟩ := exists_stable (C := C') (w := w') (hP.map (Int.castRingHom _)).ne_zero
    (by rw [aeval_int]; ext j k; exact (e P j k).2 (h j k))
  have e := fun n : ℕ => e (X ^ n)
  simp only [aeval_X_pow] at e
  refine (e n j k).1 (stable_of_first ha (m := m) (fun n hn j k hk => (e n j k).2 ?_) n j k hk)
  rw [hm (⟨n, by omega⟩, j) k hk]; simp

end PCurvatureTheory.Katz
