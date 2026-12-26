/- Reading edition
Derives the irreducibility criterion for defect ideals from the direction hypotheses using
scalar rigidity, primality over algebraically closed fields, and compatibility with field
extensions.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.D.DeterminantPolynomialsUnderMatrixActions
import P.Varieties.L.LocalizationNearProjectiveCones

set_option autoImplicit false
noncomputable section

open MvPolynomial SmoothHypersurfaces2

namespace ProjectiveVarieties2.DefectIdealIrreducibility
variable {s N n d a b : ℕ}

theorem exists_linear_coeffs_of_isHomogeneous_one {k : Type} [Field k] {f : Poly2 N k} (p : f.IsHomogeneous 1) : ∃ c : Fin N → k, f = ∑ j, C (c j) * X j := by
  have p : f ∈ homogeneousSubmodule (Fin N) k 1 := p
  rw [homogeneousSubmodule_one_eq_span_X] at p
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 p
  exact ⟨c, by simp only [smul_eq_C_mul]⟩

theorem eq_scalar_of_preserves_defectIdeal (o : DirectionsIncluded) {k : Type} [Field k] [CharZero k] {F : MultiForm s N k} (interp : IsNiceForm n d a b F) (Y : Matrix (Fin N) (Fin N) k)
    (h : ∀ f ∈ defectIdeal d F, f.IsHomogeneous d → act2 Y f ∈ defectIdeal d F) : ∃ μ : k, Y = μ • (1 : Matrix (Fin N) (Fin N) k) := by
  obtain ⟨G, hGSpec, hG⟩ := o.tangentInput s N n d a b k F interp
  have hh := fun j => (hG _).1 (Submodule.subset_span ⟨j, rfl⟩)
  have hY2 := (o.determinantForm s N d k G fun j => (hh j).2).2.2.2.2.2.2.2.1 Y
  choose c hc using fun j => Wronskian2.det_update_add_mem_span G j (G j) (sub_mem ((hG _).2 ⟨h _ (hh j).1 (hh j).2, Wronskian2.matrix_action_isHomogeneous Y (hh j).2 interp.pos⟩) (Submodule.subset_span ⟨j, rfl⟩))
  simp only [add_sub_cancel, Function.update_eq_self] at hc
  simp only [hc, ← hGSpec] at hY2
  have z : matrixAction2 (Y + (-((∑ j, (1 + c j)) / (((s + 1) * d : ℕ) : k))) • 1) F = 0 := by
    rw [Wronskian2.matrix_action_add_smul, ((o.linearSubst4 s N k F).2.2.2.1 d interp.isMultihomogeneous_action).2.2.1, ← mul_assoc, ← map_mul, neg_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.mul_pos s.succ_pos interp.pos).ne'), hY2,
      map_neg, neg_mul, map_sum, Finset.sum_mul, add_neg_eq_zero]
    exact Finset.sum_congr rfl fun j _ => by rw [map_add, map_one, add_mul, one_mul]
  generalize (∑ j, (1 + c j)) / (((s + 1) * d : ℕ) : k) = μ at z
  obtain ⟨I, hI⟩ := interp.trans
  have := Matrix.eq_zero_of_mulVec_eq_zero hI (v := fun r => (Y + (-μ) • (1 : Matrix (Fin N) (Fin N) k)) r.1 r.2) (funext fun q =>
    ((o.linearSubst4 s N k F).2.2.2.2.2.2.1 _ I q).symm.trans (by rw [z]; rfl))
  refine ⟨μ, ?_⟩
  rw [← add_neg_eq_zero, ← neg_smul]
  exact Matrix.ext fun i j => congrFun this (i, j)

theorem defectIdeal_isPrime (o : DirectionsIncluded) {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : MultiForm s N k} (interp : IsNiceForm n d a b F) : (defectIdeal d F).IsPrime := by
  obtain ⟨⟨hG, hNice, -⟩, sp, ln, -⟩ := interp.nice
  have sc := eq_scalar_of_preserves_defectIdeal o interp
  have st := o.sat N k (gen (components3 d F))
  have hGen := (o.gen N k _ (components3 d F)).1 k (RingHom.id k)
  have hRadical := fun f => o.radical N _ k _ (components3 d F) hNice f k (RingHom.id k)
  have hI : ∀ f ∈ defectIdeal d F, ∀ x, On2 (gen (components3 d F)) (RingHom.id k) x → eval x f = 0 := fun f hf x hx => ((st.2.2.2.1 k _ x).1.2 hx).2 f hf
  obtain ⟨x₀, h₀⟩ : ∃ x, On2 (gen (components3 d F)) (RingHom.id k) x := by
    by_contra hn
    obtain ⟨α, hα⟩ := support_nonempty.2 interp.ne
    have := (Finset.mem_filter.1 (interp.isMultihomogeneous_action hα)).2 0
    obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (this.trans_ne interp.pos.ne')
    exact one_ne_zero (congrFun (sp k (RingHom.id k) (fun _ => 1) fun x hx => (hn ⟨x, hx⟩).elim) i)
  obtain ⟨P, e, u, hSplitData3, le, hu, u₀, hs⟩ := split {x | On2 (gen (components3 d F)) (RingHom.id k) x} (defectIdeal d F) hI (fun x x0 h => ⟨x0, fun f hf => h f (st.1 hf)⟩)
    (fun x hx c c0 => (hGen _).1.2 ⟨smul_ne_zero c0 hx.1, fun j => (eval_smul_of_isHomogeneous31 (hG j) c x).trans (mul_eq_zero_of_left (((hGen x).1.1 hx).2 j) _)⟩) (fun x hx => by
      obtain ⟨ι, κ, h, h1, h2⟩ := hNice k _ x hx
      have h3 : eval x h * eval x (jacobianMinor (components3 d F) ι κ) ≠ 0 := (map_mul (eval x) _ _).symm.trans_ne h2
      obtain ⟨P, hSplitData3, hP⟩ := o.hCramerAux N _ k (components3 d F ∘ ι) κ x (fun i => ((hGen x).1.1 hx).2 _) (right_ne_zero_of_mul h3)
      refine ⟨P, hSplitData3, fun f => (hP f).trans ⟨fun ⟨g, g1, g2⟩ => ⟨g, g1, st.1 (Ideal.span_mono (Set.range_comp_subset_range _ _) g2)⟩, fun ⟨g, g1, g2⟩ => ?_⟩⟩
      obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
      obtain ⟨e, he⟩ := g2 l
      refine ⟨h * (X l ^ e * g), ?_, ?_⟩
      · rw [map_mul, map_mul, map_pow, eval_X]
        exact mul_ne_zero (left_ne_zero_of_mul h3) (mul_ne_zero (pow_ne_zero _ hl) g1)
      · rw [mul_assoc, mul_assoc]
        exact (Submodule.span_le (p := Submodule.comap (LinearMap.mulLeft _ h) (gen (components3 d F ∘ ι)))).2 (Set.forall_mem_range.2 h1) he) h₀
  have : ∀ i, ∃ c : Fin N → k, ∀ x, On2 (gen (components3 d F)) (RingHom.id k) x → ∀ l, eval x (u l) * x i = x l ^ e * ∑ j, c j * x j := fun i => by
    obtain ⟨f, p, q⟩ := ln e (fun l => u l * X i) (fun l => (hu l).mul (isHomogeneous_X _ _)) fun l l' => hRadical _ fun x hx => by
      show eval x _ = 0
      rcases hs x hx with h | h
      · simp [h.2]
      · simp only [map_sub, map_mul, map_pow, eval_X, h]
        ring
    obtain ⟨c, rfl⟩ := exists_linear_coeffs_of_isHomogeneous_one p
    exact ⟨c, fun x hx l => by simpa [sub_eq_zero] using hI _ (q l) x hx⟩
  choose Y hY using this
  have hKernel : ∀ x, On2 (gen (components3 d F)) (RingHom.id k) x → (∀ l, eval x (u l) = 0) → ∀ i, ∑ j, Y i j * x j = 0 := fun x hx h i => by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
    exact (mul_eq_zero.1 ((hY i x hx l).symm.trans (by rw [h, zero_mul]))).resolve_left (pow_ne_zero _ hl)
  have hFixed : ∀ x, On2 (gen (components3 d F)) (RingHom.id k) x → (∀ l, eval x (u l) = x l ^ e) → ∀ i, ∑ j, Y i j * x j = x i := fun x hx h i => by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
    exact mul_left_cancel₀ (pow_ne_zero e hl) ((hY i x hx l).symm.trans (by rw [h]))
  obtain ⟨μ, hμ⟩ := sc (.of Y) fun f hf hd => hRadical _ fun x hx => by
    have ev : eval x (act2 (.of Y) f) = ∑ i, (∑ j, Y i j * x j) * eval x (pderiv i f) := by
      simp only [act2, map_sum, map_mul, eval_C, eval_X, Matrix.of_apply, Finset.sum_mul, mul_assoc]
    refine ev.trans ?_
    rcases hs x hx with h | h
    · simp [hKernel x hx h.2]
    · have := congrArg (eval x) hd.sum_X_mul_pderiv
      simpa [hFixed x hx h, hI f hf x hx] using this
  have hEigen : ∀ (x : Fin N → k) i, ∑ j, Y i j * x j = μ * x i := fun x i => by
    have : ∀ j, Y i j = (μ • (1 : Matrix (Fin N) (Fin N) k)) i j := fun j => congrFun (congrFun hμ i) j
    simp [this, Matrix.one_apply]
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h₀.1
  have m0 : μ = 0 := (mul_eq_zero.1 ((hEigen x₀ l).symm.trans (hKernel x₀ h₀ u₀ l))).resolve_right hl
  have : defectIdeal d F = P := le_antisymm le fun p hp => hRadical p fun x hx => (hs x hx).elim (fun h => h.1 p hp) fun h =>
    (hx.1 (funext fun i => (hFixed x hx h i).symm.trans ((hEigen x i).trans (by rw [m0, zero_mul]; rfl)))).elim
  exact this ▸ hSplitData3

theorem up (o : DirectionsIncluded) {K L : Type} [Field K] [Field L] (ψ : K →+* L) (F : MultiForm s N K) : defectIdeal d (map ψ F) = (defectIdeal d F).map (map ψ) := by
  letI := ψ.toAlgebra
  obtain ⟨⟨ε, -, hε⟩, -⟩ := o.components3 s N d
  have e : components3 d (map ψ F) = quarterMin ψ (components3 d F) := funext fun β => MvPolynomial.ext _ _ fun α => by rw [hε, quarterMin, coeff_map, coeff_map, hε]
  rw [defectIdeal, e, ((o.gen N K _ (components3 d F)).2.2.2 L ψ).1]
  exact (o.field N K L _).2.1
end ProjectiveVarieties2.DefectIdealIrreducibility

namespace ProjectiveVarieties2
open DefectIdealIrreducibility
theorem irred_of_directions_included : DirectionsIncluded → Irred2 := by
  intro o s N n d a b K _ _ F interp
  have st := o.sat N K (gen (components3 d F))
  refine ⟨fun f => ⟨fun h => st.2.2.1 _ (Ideal.span_mono ?_) h, fun h => st.2.1.le ((o.sat N K _).2.2.1 _ (Ideal.span_le.2 fun g hg => hg.1) h)⟩, fun k _ φ => ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨st.1 (Ideal.subset_span ⟨j, rfl⟩), interp.nice.1.1 j⟩
  · haveI : CharZero k := charZero_of_injective_ringHom φ.injective
    have g1 := ((o.combineInputs s N n d a b K F).2 k φ).2 interp
    have g2 := ((o.combineInputs s N n d a b k _).2 _ (algebraMap k (AlgebraicClosure k))).2 g1
    have s1 := o.sat N k (gen (components3 d (map φ F)))
    refine ⟨defectIdeal d (map φ F), ?_, fun f => ?_, fun f hf p => ?_⟩
    · have := defectIdeal_isPrime o g2
      rw [up o] at this
      rw [← (o.field N k (AlgebraicClosure k) (defectIdeal d (map φ F))).1]
      exact Ideal.comap_isPrime _ _
    · rw [← up o]
      exact ⟨fun h => s1.2.1.ge h, fun h => s1.2.1.le h⟩
    · obtain ⟨c, rfl⟩ := exists_linear_coeffs_of_isHomogeneous_one p
      have := g1.nice.2.1 _ (algebraMap k (AlgebraicClosure k)) (fun i => algebraMap k _ (c i)) fun x hx => by
        have := ((s1.2.2.2.1 _ _ x).1.2 hx).2 _ hf
        simpa [eval₂_sum] using this
      exact Finset.sum_eq_zero fun i _ => by rw [(map_eq_zero _).1 (congrFun this i), map_zero, zero_mul]
  · obtain ⟨e, γ, h⟩ := interp.nice.1.2.2
    exact ⟨e, γ, (st.2.2.2.2.2.1 n a b e γ).2 h⟩
theorem irred_of_directions_and_aux : DirectionsIncluded → UniformBoundInputs → Irred2 := fun o _ => irred_of_directions_included o
end ProjectiveVarieties2
