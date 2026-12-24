/- Reading edition
Defines families of maps that eventually respect integers, sums and products, constructs
them from embeddings of finitely generated subfields, and shows they eventually commute
with inverses, powers and bounded predicates.
-/

import P.Hypersurfaces.E.EffectiveFormBoundsAndCertificates

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ComputablePointCovers
open MvPolynomial Set SmoothHypersurfaces2.Vojta
open Filter hiding map

variable {α K Ω : Type} [Field K] [Field Ω] {l : Filter α} {ψ : α → K → Ω}

variable (l ψ) in
structure EventuallyRingHom : Prop where
  int : ∀ n : ℤ, ∀ᶠ a in l, ψ a n = n
  add : ∀ x y, ∀ᶠ a in l, ψ a (x + y) = ψ a x + ψ a y
  mul : ∀ x y, ∀ᶠ a in l, ψ a (x * y) = ψ a x * ψ a y

theorem exists_eventual_ring_hom [CharZero K] [CharZero Ω] (h : ∀ S : Finset K, Nonempty (Algebra.adjoin ℚ (S : Set K) →ₐ[ℚ] Ω)) :
    ∃ ψ : Finset K → K → Ω, EventuallyRingHom atTop ψ := by
  classical
  have m (x : K) : ∀ᶠ S : Finset K in atTop, x ∈ Algebra.adjoin ℚ (S : Set K) :=
    (eventually_ge_atTop {x}).mono fun _ p => Algebra.subset_adjoin (p (Finset.mem_singleton_self x))
  refine ⟨fun S x => if p : x ∈ Algebra.adjoin ℚ (S : Set K) then (h S).some ⟨x, p⟩ else 0, fun n => .of_forall fun S => ?_, fun x y => ?_, fun x y => ?_⟩
  · rw [dif_pos (intCast_mem _ n)]
    exact map_intCast (h S).some n
  · filter_upwards [m x, m y] with S p q
    rw [dif_pos p, dif_pos q, dif_pos (add_mem p q), ← map_add]
    rfl
  · filter_upwards [m x, m y] with S p q
    rw [dif_pos p, dif_pos q, dif_pos (mul_mem p q), ← map_mul]
    rfl

theorem aeval_det_mvPolynomialX {A n : Type} [CommRing A] [Fintype n] [DecidableEq n] (M : Matrix n n A) :
    aeval (fun p : n × n => M p.1 p.2) (Matrix.mvPolynomialX n n ℤ).det = M.det := by
  rw [AlgHom.map_det, Matrix.mvPolynomialX_mapMatrix_aeval]

theorem lattice_expression_set_finite (ι : Type) [Fintype ι] (b : ℕ) : {P : MvPolynomial ι ℤ | HasBoundedWordRepresentation b P}.Finite :=
  ((Finite.pi' fun _ : Fin b → Option ι => finite_Icc (-b : ℤ) b).image wordPolynomial).subset fun _ ⟨a, p, e⟩ =>
    ⟨a, fun w => by have := p w; constructor <;> omega, e.symm⟩

namespace EventuallyRingHom
variable (h : EventuallyRingHom l ψ) {ι κ : Type}
include h

theorem eventually_map_zero : ∀ᶠ a in l, ψ a 0 = 0 := by simpa using h.int 0
theorem one2 : ∀ᶠ a in l, ψ a 1 = 1 := by simpa using h.int 1

theorem eventually_map_aeval_int (y : ι → K) (P : MvPolynomial ι ℤ) : ∀ᶠ a in l, ψ a (aeval y P) = aeval (fun i => ψ a (y i)) P := by
  induction P using MvPolynomial.induction_on with
  | C n => simpa using h.int n
  | add p q hp hq => filter_upwards [hp, hq, h.add (aeval y p) (aeval y q)] with a s t u using by rw [map_add, map_add, u, s, t]
  | mul_X p i hp => filter_upwards [hp, h.mul (aeval y p) (y i)] with a s u using by rw [map_mul, map_mul, aeval_X, aeval_X, u, s]

theorem eventually_ne_zero {x : K} (n : x ≠ 0) : ∀ᶠ a in l, ψ a x ≠ 0 := by
  filter_upwards [h.one2, h.mul x x⁻¹] with a s t using left_ne_zero_of_mul_eq_one (by rw [← t, mul_inv_cancel₀ n, s])

theorem eventually_map_inv (x : K) : ∀ᶠ a in l, ψ a x⁻¹ = (ψ a x)⁻¹ := by
  by_cases n : x = 0
  · exact h.eventually_map_zero.mono fun a s => by rw [n, inv_zero, s, inv_zero]
  · filter_upwards [h.one2, h.mul x x⁻¹] with a s t using eq_inv_of_mul_eq_one_right (by rw [← t, mul_inv_cancel₀ n, s])

theorem eventually_map_div (x y : K) : ∀ᶠ a in l, ψ a (x / y) = ψ a x / ψ a y := by
  filter_upwards [h.eventually_map_inv y, h.mul x y⁻¹] with a s t using by rw [div_eq_mul_inv, div_eq_mul_inv, t, s]

theorem pow (x : K) (n : ℕ) : ∀ᶠ a in l, ψ a (x ^ n) = ψ a x ^ n := by simpa using h.eventually_map_aeval_int (fun _ : Unit => x) (X () ^ n)

theorem base_scale_input {p : ℕ} (u : Fin p → K) (v : Fin p → Fin p → K) :
    ∀ᶠ a in l, ψ a (base_scale_input u v) = base_scale_input (fun i => ψ a (u i)) fun i j => ψ a (v i j) := by
  filter_upwards [h.eventually_map_aeval_int (fun s : Fin p × Fin p => v s.1 s.2 / u s.2) (Matrix.mvPolynomialX _ _ ℤ).det,
    eventually_all.2 fun s : Fin p × Fin p => h.eventually_map_div (v s.1 s.2) (u s.2)] with a s t
  rw [funext t] at s
  exact (congrArg _ (aeval_det_mvPolynomialX _).symm).trans (s.trans (aeval_det_mvPolynomialX (Matrix.of fun i j => ψ a (v i j) / ψ a (u j))))

theorem hundred_le_lam {p : ℕ} (s : K) (τ u : Fin p → K) (ξ : K) (k) :
    ∀ᶠ a in l, ψ a (scaledAndReciprocalFamily s τ u ξ k) = scaledAndReciprocalFamily (ψ a s) (fun i => ψ a (τ i)) (fun i => ψ a (u i)) (ψ a ξ) k := by
  rcases k with (_ | i) | _ | i | i
  · exact .of_forall fun a => (congrArg _ (div_one s)).trans (div_one _).symm
  exacts [h.eventually_map_div _ _, h.eventually_map_inv _, .of_forall fun _ => rfl, h.eventually_map_inv _]

variable [Fintype ι] {b : ℕ} {y : ι → K}

theorem eventually_grid_boundary (f : GridBoundary b y) : ∀ᶠ a in l, GridBoundary b fun i => ψ a (y i) := by
  refine (eventually_all_finite (lattice_expression_set_finite ι b)).2 fun P w => ?_
  by_cases z : P = 0
  · exact .of_forall fun _ _ => z
  · filter_upwards [h.eventually_ne_zero (mt (f P w) z), h.eventually_map_aeval_int y P] with a s t u using (s (t.trans u)).elim

theorem eventually_bounded_implicit_derivative {u : K} {v : ι → K} (r : HasBoundedImplicitDerivative b y u v) : ∀ᶠ a in l, HasBoundedImplicitDerivative b (fun i => ψ a (y i)) (ψ a u) fun i => ψ a (v i) := by
  obtain ⟨R, w, r1, r2, hConv⟩ := r
  have e (Q : MvPolynomial (Option ι) ℤ) : ∀ᶠ a in l, ψ a (aeval (fun o : Option ι => o.elim u y) Q) =
      aeval (fun o : Option ι => o.elim (ψ a u) fun i => ψ a (y i)) Q :=
    (h.eventually_map_aeval_int _ Q).mono fun a s => s.trans (congrArg (aeval · Q) (funext fun o => by cases o <;> rfl))
  filter_upwards [e R, eventually_all.2 fun o => e (pderiv o R), h.eventually_map_zero, h.eventually_ne_zero r2,
    eventually_all.2 fun i => (h.add (aeval (fun o : Option ι => o.elim u y) (pderiv (some i) R))
      (v i * aeval (fun o : Option ι => o.elim u y) (pderiv none R))).and (h.mul (v i) (aeval (fun o : Option ι => o.elim u y) (pderiv none R)))]
    with a s t z n q
  exact ⟨R, w, by rw [← s, r1, z], t none ▸ n, fun i => by rw [← t, ← t, ← (q i).2, ← (q i).1, hConv, z]⟩

theorem cast_val_of_dvd [Finite κ] {c : ℕ} {g g' : Fin c → κ → K} (r : RestrictsWithDiagonal b y g g') :
    ∀ᶠ a in l, RestrictsWithDiagonal b (fun i => ψ a (y i)) (fun j k => ψ a (g j k)) fun j k => ψ a (g' j k) := by
  refine eventually_all.2 fun k => ?_
  obtain ⟨N, n1, hnBound, Q, q, e⟩ := r k
  choose P w hP using q
  filter_upwards [eventually_all.2 fun j => h.eventually_map_aeval_int (Sum.elim y (Sum.elim (fun j => g j (k j)) fun j => g' j (k j))) (P j), h.int N,
    h.eventually_map_aeval_int (Sum.elim (fun j => g j (k j)) Q) (∑ j, X (.inl j) * X (.inr j))] with a s t u
  refine ⟨N, n1, hnBound, fun j => ψ a (Q j), fun j => ⟨P j, w j, ?_⟩, ?_⟩
  · beta_reduce
    rw [← hP, s]
    exact congrArg (aeval · (P j)) (funext fun o => by rcases o with _ | _ | _ <;> rfl)
  · simp only [map_sum, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, Int.cast_natCast] at t u
    rw [← t, ← u, e]
end EventuallyRingHom

end UniformPoints2.ComputablePointCovers
