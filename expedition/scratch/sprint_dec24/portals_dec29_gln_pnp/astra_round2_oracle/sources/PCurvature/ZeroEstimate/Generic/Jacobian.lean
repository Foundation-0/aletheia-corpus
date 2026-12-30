import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

namespace PCurvatureTheory.Zero.Generic
open Module PowerSeries Matrix

variable {κ K P σ : Type} [Field κ] [Field K] [CommRing P] [Algebra κ P] (p : Ideal P) [p.IsPrime]

theorem independent_iff_minor [Fintype σ] [DecidableEq σ] {α : Type} {v : σ → α → K} :
    LinearIndependent K v ↔ ∃ o : σ → α, (of fun i j => v j (o i)).det ≠ 0 := by
  simp only [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det]
  refine ⟨fun h => ?_, fun ⟨o, h⟩ => .of_comp (LinearMap.funLeft K K o) (linearIndependent_cols_iff_isUnit.2 h)⟩
  obtain ⟨τ, o, -, sp, li⟩ := exists_linearIndependent' K (flip v)
  let b := Basis.mk li (sp.trans (span_flip_eq_top_iff_linearIndependent.2 h)).ge
  let e := (Pi.basisFun K σ).indexEquiv b
  exact ⟨o ∘ e, linearIndependent_rows_iff_isUnit.1 (li.comp e e.injective)⟩

theorem exists_core [CharZero κ] (D : Derivation κ P P) : ∃ q : Ideal P, q.IsPrime ∧ ∀ f, f ∈ q ↔ ∀ n, D^[n] f ∈ p := by
  have : CharZero p.ResidueField := charZero_of_injective_algebraMap (algebraMap κ _).injective
  let T : P →+ p.ResidueField⟦X⟧ := .mk' (fun f => .mk fun n => algebraMap P _ (D^[n] f) / n.factorial)
    fun f g => by ext; simp [iterate_map_add, add_div]
  have hT (f n) : coeff n (T f) = algebraMap P _ (D^[n] f) / n.factorial := by simp [T]
  have hD (f) : derivative (T f) = T (D f) := by
    ext n
    rw [coeff_derivative, hT, hT, Nat.factorial_succ, Function.iterate_succ_apply]
    push_cast
    field_simp
  have mul (f g) : T (f * g) = T f * T g := by
    ext n
    induction n generalizing f g with
    | zero => rw [coeff_mul]; simp only [hT]; simp
    | succ n ih =>
      refine mul_right_cancel₀ n.cast_add_one_ne_zero ?_
      simp only [← coeff_derivative, hD, Derivation.leibniz, smul_eq_mul, map_add, ih]
  have one : T 1 = 1 := by ext (_ | n) <;> rw [hT] <;> simp
  refine ⟨RingHom.ker ({ T with map_one' := one, map_mul' := mul } : P →+* p.ResidueField⟦X⟧), RingHom.ker_isPrime _, fun f => ?_⟩
  change T f = 0 ↔ _
  simp [PowerSeries.ext_iff, hT, Nat.factorial_ne_zero]

theorem card_le_height [CharZero κ] (s : Finset σ) (f : σ → P) (D : σ → Derivation κ P P) (h0 : ∀ i j, i ≠ j → D i (f j) = 0)
    (h : ∀ i ∈ s, f i ∈ p ∧ D i (f i) ∉ p) : s.card ≤ p.height := by
  induction s using Finset.cons_induction generalizing p with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at h
    obtain ⟨q, _, hq⟩ := exists_core p (D i)
    have lt : q < p := ⟨fun f hf => (hq f).1 hf 0, fun le => h.1.2 ((hq _).1 (le h.1.1) 1)⟩
    grw [Finset.card_cons, Nat.cast_succ, ← Ideal.height_add_one_le_of_lt_of_isPrime lt, ih q]
    refine fun j hj => ⟨(hq _).2 ?_, fun hm => (h.2 j hj).2 (lt.le hm)⟩
    rintro (_ | n)
    · exact (h.2 j hj).1
    · simp [h0 i j fun e => hi (e ▸ hj)]

theorem sum_derivation {M : Type} [AddCommGroup M] [Module κ M] [Module P M] (s : Finset σ) (D : σ → Derivation κ P M) (f : P) :
    (∑ i ∈ s, D i) f = ∑ i ∈ s, D i f := by
  induction s using Finset.cons_induction <;> simp [*]

theorem finrank_le_height [CharZero κ] [Fintype σ] (D : σ → Derivation κ P P) :
    (Set.range fun (f : p) i => algebraMap P p.ResidueField (D i f)).finrank p.ResidueField ≤ p.height := by
  classical
  obtain ⟨τ, f, -, sp, li⟩ := exists_linearIndependent' p.ResidueField fun (f : p) i => algebraMap P p.ResidueField (D i f)
  have := li.finite
  have := Fintype.ofFinite τ
  obtain ⟨o, ho⟩ := independent_iff_minor.1 li
  let M : Matrix τ τ P := of fun i j => D (o i) (f j)
  have hM : M.det ∉ p := fun h => ho (((algebraMap P _).map_det M).symm.trans (by simpa using h))
  have (i j : τ) : (∑ k, M.adjugate i k • D (o k)) (f j) = (M.det • 1 : Matrix τ τ P) i j := by
    rw [← adjugate_mul, sum_derivation]; rfl
  rw [Set.finrank, ← sp, finrank_span_eq_card li]
  exact card_le_height p .univ (fun j => f j) (fun i => ∑ k, M.adjugate i k • D (o k))
    (fun i j h => by simp [this, h]) fun i _ => by simpa [this]

theorem exists_extension (δ : Derivation κ P p.ResidueField) (h : ∀ f ∈ p, δ f = 0) :
    ∃ D : Derivation κ p.ResidueField p.ResidueField, ∀ f, D (algebraMap P _ f) = δ f := by
  let F : P →ₐ[κ] TrivSqZeroExt p.ResidueField p.ResidueField :=
    .ofLinearMap ((IsScalarTower.toAlgHom κ P p.ResidueField).toLinearMap.prod δ.toLinearMap)
      (Prod.ext (algebraMap P _).map_one δ.map_one_eq_zero) fun f g => Prod.ext ((algebraMap P _).map_mul f g) <| by
        change δ (f * g) = algebraMap P _ f * δ g + δ f * algebraMap P _ g
        simp [Algebra.smul_def, mul_comm]
  let G := Ideal.ResidueField.liftₐ p F (fun f hf => Prod.ext (Ideal.algebraMap_residueField_eq_zero.2 hf) (h f hf))
    fun f hf => TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (Ne.isUnit (mt Ideal.algebraMap_residueField_eq_zero.1 hf))
  have hG (f) : G (algebraMap P _ f) = F f := Ideal.ResidueField.liftₐ_algebraMap ..
  have : (TrivSqZeroExt.fstHom κ _ _).comp G = .id _ _ :=
    Ideal.ResidueField.algHom_ext (AlgHom.ext fun f => congrArg TrivSqZeroExt.fst (hG f))
  have fst (x) : (G x).fst = x := congr($this x)
  exact ⟨.mk' ((TrivSqZeroExt.sndHom _ _).restrictScalars κ ∘ₗ G.toLinearMap) fun x y => by simp [fst, mul_comm y],
    fun f => congrArg TrivSqZeroExt.snd (hG f)⟩

theorem exists_orthogonal {d e : ℕ} (s : Set (Fin e → K)) (h : s.finrank K + d ≤ e) :
    ∃ v : Fin d → Fin e → K, LinearIndependent K v ∧ ∀ t, ∀ w ∈ s, ∑ i, v t i * w i = 0 := by
  rw [Set.finrank] at h
  set J := Submodule.span K s
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq J
  rw [finrank_fin_fun] at this
  obtain ⟨l, li⟩ := exists_linearIndependent_of_le_finrank (show d ≤ finrank K J.dualAnnihilator by omega)
  choose v hv using fun t => (dotProductEquiv K (Fin e)).surjective (l t).1
  refine ⟨v, .of_comp (dotProductEquiv K (Fin e)).toLinearMap ?_, fun t w hw => ?_⟩
  · simpa [Function.comp_def, hv] using li.map_injOn J.dualAnnihilator.subtype J.dualAnnihilator.injective_subtype.injOn
  · simpa [← hv, dotProduct] using (J.mem_dualAnnihilator (l t).1).1 (l t).2 w (Submodule.subset_span hw)

theorem exists_derivations [CharZero κ] {d e : ℕ} (δ : Fin e → Derivation κ P P) (h : p.height + d ≤ e) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra κ K) (ψ : P →ₐ[κ] K) (D : Fin d → Derivation κ K K) (v : Fin d → Fin e → K),
      (∀ f ∈ p, ψ f = 0) ∧ LinearIndependent K v ∧ ∀ t f, D t (ψ f) = ∑ i, v t i * ψ (δ i f) := by
  grw [← finrank_le_height p δ, ← Nat.cast_add, Nat.cast_le] at h
  obtain ⟨v, li, hv⟩ := exists_orthogonal _ h
  have (t : Fin d) : ∃ D : Derivation κ P p.ResidueField, ∀ f, D f = ∑ i, v t i * algebraMap P _ (δ i f) :=
    ⟨∑ i, v t i • (Algebra.linearMap P p.ResidueField).compDer (δ i), fun f => by simp [sum_derivation]⟩
  choose D hD using this
  choose D' hD' using fun t => exists_extension p (D t) fun f hf => (hD t f).trans (hv t _ ⟨⟨f, hf⟩, rfl⟩)
  exact ⟨p.ResidueField, inferInstance, inferInstance, IsScalarTower.toAlgHom κ P _, D', v, by simp, li, fun t f => (hD' t f).trans (hD t f)⟩

end PCurvatureTheory.Zero.Generic
