import PCurvature.ZeroEstimate.Basic

noncomputable section

namespace PCurvatureTheory.Zero.Limit

open Module

variable {κ R : Type*} [Field κ] [CommRing R] [Algebra κ R] (p : R →ₐ[κ] κ)

def tangents : Submodule κ (R →ₗ[κ] κ) where
  carrier := {t | ∀ x y, t (x * y) = p x * t y + t x * p y}
  zero_mem' x y := by simp
  add_mem' hs ht x y := by simp only [LinearMap.add_apply, hs x y, ht x y]; ring
  smul_mem' c t ht x y := by simp only [LinearMap.smul_apply, ht x y, smul_eq_mul]; ring

structure Coords (e : ℕ) where
  x : Fin e → R
  t : Fin e → R →ₗ[κ] κ
  ker_eq : RingHom.ker p = .span (Set.range x)
  t_mem i : t i ∈ tangents p
  t_x i j : t i (x j) = if j = i then 1 else 0

variable {p} {t : R →ₗ[κ] κ} {e : ℕ}

theorem tangent_algebraMap (ht : t ∈ tangents p) (c : κ) : t (algebraMap κ R c) = 0 := by
  have : t 1 = 0 := by simpa using ht 1 1
  simp [Algebra.algebraMap_eq_smul_one, this]

theorem tangent_sq (ht : t ∈ tangents p) {y : R} (h : y ∈ RingHom.ker p ^ 2) : t y = 0 := by
  rw [pow_two] at h
  refine Submodule.mul_induction_on h (fun a ha b hb => ?_) fun a b ha hb => by simp [ha, hb]
  simp [ht a b, RingHom.mem_ker.1 ha, RingHom.mem_ker.1 hb]

theorem tangent_sum (ht : t ∈ tangents p) (c : κ) (z x : Fin e → R) (hx : ∀ i, p (x i) = 0) :
    t (algebraMap κ R c + ∑ i, z i * x i) = ∑ i, p (z i) * t (x i) := by
  simp [tangent_algebraMap ht, ht _ _, hx]

theorem exists_coords [Module.Finite κ R] (h : IsNilpotent (RingHom.ker p)) : ∃ e, Nonempty (Coords p e) := by
  set m := RingHom.ker p
  let c : R →ₗ[κ] R := .id - Algebra.linearMap κ R ∘ₗ p.toLinearMap
  have hc y : c y ∈ m := by simp [m, c]
  have hm y (hy : y ∈ m) : c y = y := by simp [c, RingHom.mem_ker.1 hy]
  let N := ((m ^ 2).restrictScalars κ).comap c
  let b := finBasis κ (R ⧸ N)
  choose r hr using fun i => N.mkQ_surjective (b i)
  have hb i : N.mkQ (c (r i)) = b i := by
    rw [← hr]
    exact (Submodule.Quotient.eq N).2 (by simp [N, hm _ (hc _)])
  refine ⟨_, ⟨fun i => c (r i), fun i => b.coord i ∘ₗ N.mkQ, ?_, fun i x y => ?_, fun i j => ?_⟩⟩
  · set I := Ideal.span (Set.range fun i => c (r i))
    have hI : I ≤ m := Ideal.span_le.2 (Set.range_subset_iff.2 fun i => hc _)
    have h2 : m ≤ I ⊔ m * m := fun y hy => by
      have h1 : ∑ i, b.repr (N.mkQ y) i • c (r i) ∈ I :=
        sum_mem fun i _ => Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨i, rfl⟩)
      have h2 : N.mkQ y = N.mkQ (∑ i, b.repr (N.mkQ y) i • c (r i)) := by simp only [map_sum, map_smul, hb, b.sum_repr]
      have h3 : c _ ∈ m ^ 2 := (Submodule.Quotient.eq N).1 h2
      rw [hm _ (sub_mem hy (hI h1)), pow_two] at h3
      exact Submodule.mem_sup.2 ⟨_, h1, _, h3, add_sub_cancel _ _⟩
    have key n : m ≤ I ⊔ m ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        refine h2.trans (sup_le le_sup_left ((Ideal.mul_mono_left ih).trans ?_))
        rw [Ideal.sup_mul, pow_succ]
        exact sup_le_sup_right (Ideal.mul_le_inf.trans inf_le_left) _
    obtain ⟨n, hn⟩ := h
    exact le_antisymm (by simpa [hn] using key n) hI
  · have : N.mkQ (x * y) = N.mkQ (p x • y + p y • x) := by
      refine (Submodule.Quotient.eq N).2 (show c _ ∈ m ^ 2 from ?_)
      rw [pow_two]
      convert Ideal.mul_mem_mul (hc x) (hc y) using 1
      simp [c, Algebra.smul_def]
      ring
    simp only [LinearMap.comp_apply, this, map_add, map_smul, smul_eq_mul]
    ring
  · simp only [LinearMap.comp_apply, hb, Basis.coord_apply, Basis.repr_self_apply]

namespace Coords

open MvPolynomial

variable (E : Coords p e)

@[simp] theorem point_x (i) : p (E.x i) = 0 := RingHom.mem_ker.1 (E.ker_eq ▸ Ideal.subset_span ⟨i, rfl⟩)

theorem exists_eq (y : R) : ∃ z : Fin e → R, algebraMap κ R (p y) + ∑ i, z i * E.x i = y := by
  have : y - algebraMap κ R (p y) ∈ RingHom.ker p := by simp
  obtain ⟨z, hz⟩ := Ideal.mem_span_range_iff_exists_fun.1 (E.ker_eq ▸ this)
  exact ⟨z, by simp [hz]⟩

def vector (c : Fin e → κ) : R →ₗ[κ] κ := ∑ i, c i • E.t i

theorem vector_mem (c) : E.vector c ∈ tangents p := sum_mem fun i _ => Submodule.smul_mem _ _ (E.t_mem i)

@[simp] theorem vector_x (c i) : E.vector c (E.x i) = c i := by simp [vector, E.t_x]

theorem point_aeval (f : MvPolynomial (Fin e) κ) : p (aeval E.x f) = f.coeff 0 := by
  simp [comp_aeval_apply, constantCoeff_eq]

theorem t_aeval (i) (f : MvPolynomial (Fin e) κ) : E.t i (aeval E.x f) = f.coeff (.single i 1) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [tangent_algebraMap (E.t_mem i), coeff_C, eq_comm]
  | add f g hf hg => simp [hf, hg]
  | mul_X f j _ =>
    rw [map_mul, E.t_mem i, point_aeval, coeff_mul_X']
    by_cases h : j = i <;> simp [E.t_x, h]

theorem aeval_onto (h : IsNilpotent (RingHom.ker p)) : Function.Surjective (aeval (R := κ) E.x) := by
  have key n : ∀ y, ∃ f : MvPolynomial (Fin e) κ, aeval E.x f - y ∈ RingHom.ker p ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro y
      choose f hf using ih
      obtain ⟨z, hz⟩ := E.exists_eq y
      refine ⟨C (p y) + ∑ i, f (z i) * X i, ?_⟩
      rw [pow_succ]
      convert Ideal.sum_mem _ (t := .univ) fun i _ => Ideal.mul_mem_mul (hf (z i)) (RingHom.mem_ker.2 (E.point_x i)) using 1
      simp only [map_add, map_sum, map_mul, aeval_C, aeval_X, sub_mul, Finset.sum_sub_distrib]
      linear_combination hz
  obtain ⟨n, hn⟩ := h
  exact fun y => by simpa [hn, sub_eq_zero] using key n y

end Coords

theorem Coords.le {ι : Type*} [Fintype ι] [DecidableEq ι] {C W : ℕ} {V : Frame κ R ι C} (E : Coords V.point e) (h : V.Good 0 W) :
    e ≤ Fintype.card (Fin W × ι × ι) := by
  have : LinearIndependent κ fun i (j : Fin W × ι × ι) => E.t i (PowerSeries.coeff j.1 (V.Z j.2.1 j.2.2)) := by
    refine Fintype.linearIndependent_iff.2 fun c hc i => by_contra fun hi => one_ne_zero <|
      h.2 (E.vector c) (fun h0 => hi (by rw [← E.vector_x c i, h0]; rfl)) (E.vector_mem c) 1 0 0 (by simp) (by simp) fun a b => ?_
    refine PowerSeries.X_pow_dvd_iff.2 fun j hj => ?_
    simpa [termwise, Coords.vector, Matrix.mul_apply] using congrFun hc (⟨j, hj⟩, a, b)
  simpa using this.fintype_card_le_finrank

end PCurvatureTheory.Zero.Limit
