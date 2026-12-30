import PCurvature.Basic.FundamentalMatrix
import PCurvature.ZeroEstimate.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FreeModule.PID

namespace PCurvatureTheory.Zero.Generic
open Polynomial Module
open scoped PowerSeries

variable {R K ι τ : Type} [CommRing R] [Field K] [Fintype ι] [DecidableEq ι] [Fintype τ]

noncomputable def up : Matrix ι ι R[X] →+* Matrix ι ι R⟦X⟧ := coeToPowerSeries.ringHom.mapMatrix

noncomputable def theta (q : R[X]) (y : R⟦X⟧) : R⟦X⟧ := q * PowerSeries.derivative y

def Indep (Z : Matrix ι ι R⟦X⟧) (φ : R → K) (t : τ → R → K) : Prop :=
  LinearIndependent K[X] fun x : Option τ × ι × ι => termwise (x.1.elim φ t) (Z x.2.1 x.2.2)

@[simp] theorem up_apply (A : Matrix ι ι R[X]) (a b) : up A a b = A a b := rfl

theorem up_smul (g : R[X]) (A : Matrix ι ι R[X]) : up (g • A) = (g : R⟦X⟧) • up A := by ext : 1; simp

theorem up_derivative (A : Matrix ι ι R[X]) : up (A.map derivative) = (up A).map (PowerSeries.derivative (R := R)) := by
  ext : 1; simp [PowerSeries.derivative_coe]

@[simp] theorem coeff_termwise (t : R → K) (y : R⟦X⟧) (n) : PowerSeries.coeff n (termwise t y) = t (PowerSeries.coeff n y) :=
  PowerSeries.coeff_mk ..

theorem termwise_map (φ : R →+* K) : termwise φ = PowerSeries.map φ := by ext; simp

theorem termwise_coe (t : R →+ K) (g : R[X]) : ∃ f : K[X], termwise t g = f := by
  refine ⟨⟨.ofCoeff (g.toFinsupp.coeff.mapRange t t.map_zero)⟩, PowerSeries.ext fun n => ?_⟩
  rw [coeff_termwise, coeff_coe, coeff_coe]; rfl

section
variable {φ : R →+* K} {t : R →+ K} (ht : ∀ x y, t (x * y) = φ x * t y + t x * φ y)
include ht

theorem termwise_mul (y z : R⟦X⟧) : termwise t (y * z) = PowerSeries.map φ y * termwise t z + termwise t y * PowerSeries.map φ z := by
  ext; simp [PowerSeries.coeff_mul, ht, Finset.sum_add_distrib]

theorem termwise_up_mul (A : Matrix ι ι R[X]) (Z : Matrix ι ι R⟦X⟧) :
    ∃ B, (up A * Z).map (termwise t) = up (A.map (map φ)) * Z.map (termwise t) + up B * Z.map (PowerSeries.map φ) := by
  choose f hf using termwise_coe t
  refine ⟨A.map f, ?_⟩
  ext
  simp [Matrix.mul_apply, ← hf, PowerSeries.coeff_mul, ht, Finset.sum_add_distrib]

end

theorem theta_map (φ : R →+* K) (q : R[X]) : Function.Semiconj (PowerSeries.map φ) (theta q) (theta (q.map φ)) := fun y => by
  simp [theta, Fund.derivative_map]

theorem solves_map (φ : R →+* K) {q Δ : R[X]} {A : Matrix ι ι R[X]} {Z : Matrix ι ι R⟦X⟧} {i : ℕ}
    (h : (Δ : R⟦X⟧) • Z.map (theta q)^[i] = up A * Z) :
    (Δ.map φ : K⟦X⟧) • (Z.map (PowerSeries.map φ)).map (theta (q.map φ))^[i] = up (A.map (map φ)) * Z.map (PowerSeries.map φ) := by
  ext a b : 1
  simpa [Matrix.mul_apply, (theta_map φ q).iterate_right i _] using congr(PowerSeries.map φ ($h a b))

theorem rows_mem {U Y : Matrix ι ι K⟦X⟧} : (∀ a, U.row a ∈ Submodule.span K[X] (Set.range Y.row)) ↔ ∃ A, U = up A * Y := by
  simp only [Submodule.mem_span_range_iff_exists_fun]
  rw [Classical.skolem, Matrix.of.surjective.exists]
  refine exists_congr fun A => ?_
  rw [eq_comm, ← Matrix.ext_iff]
  simp [funext_iff, Matrix.mul_apply, Fund.poly_smul]

variable [CharZero K]

theorem theta_fund (S : Sys K ι) (G : Matrix ι ι K[X]) (i : ℕ) :
    (up G * S.fund).map (theta S.q)^[i] = up ((nabla S.q S.A)^[i] G) * S.fund := by
  induction i generalizing G with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, ← ih, Function.iterate_succ, ← Matrix.map_map]
    congr 1
    change (S.q : K⟦X⟧) • (up G * S.fund).map (PowerSeries.derivative (R := K)) = _
    have : _ = up S.A * _ := S.solves_fund
    simp [Fund.deriv_mul, nabla, up_smul, up_derivative, add_mul, mul_assoc, ← this]

theorem exists_frame {Z : Matrix ι ι K⟦X⟧} {q Δ : K[X]} (hq : IsUnit (q.coeff 0)) (hΔ : Δ ≠ 0)
    (h0 : Z.map (PowerSeries.constantCoeff (R := K)) = 1) (h : ∀ i, ∃ A, (Δ : K⟦X⟧) • Z.map (theta q)^[i] = up A * Z) :
    ∃ (S : Sys K ι) (G : Matrix ι ι K[X]), S.q = q ∧ G.map (coeff · 0) = 1 ∧ Z = up G * S.fund := by
  let T : End K (ι → K⟦X⟧) := ((q : K⟦X⟧) • PowerSeries.derivative (R := K)).toLinearMap.compLeft ι
  let L := Submodule.span K[X] (Set.range Z.row)
  let M := Submodule.span K[X] (Set.range fun x : ℕ × ι => (Z.map (theta q)^[x.1]).row x.2)
  have stable (y) (hy : y ∈ M) : T y ∈ M := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨i, a⟩, rfl⟩ := hy
      exact Submodule.subset_span ⟨(i + 1, a), funext fun b => Function.iterate_succ_apply' ..⟩
    | zero => simp
    | add _ _ _ _ hy hz => simpa using add_mem hy hz
    | smul g y hy ih =>
      convert add_mem (M.smul_mem g ih) (M.smul_mem (q * derivative g) hy) using 1
      ext b : 1
      simp [T, Fund.poly_smul, PowerSeries.derivative_coe]
      ring
  have LM : L ≤ M := Submodule.span_mono (Set.range_subset_iff.2 fun a => ⟨(0, a), rfl⟩)
  have ML : M ≤ L.comap (LinearMap.lsmul _ _ Δ) := Submodule.span_le.2 <| Set.range_subset_iff.2 fun x => by
    change Δ • _ ∈ L
    convert rows_mem.2 (h x.1) x.2 using 1
    exact funext fun b => Fund.poly_smul ..
  have : IsTorsionFree K[X] K⟦X⟧ := .of_smul_eq_zero fun g y => by simp [Fund.poly_smul]
  have inj : Function.Injective ((LinearMap.lsmul _ _ Δ).restrict (q := L) ML) :=
    fun x y e => Subtype.ext (smul_right_injective _ hΔ (congrArg Subtype.val e))
  have : Module.Finite K[X] L := .span_of_finite _ (Set.finite_range _)
  have : Module.Finite K[X] M := .of_injective _ inj
  let z : Matrix ι ι K⟦X⟧ →+* Matrix ι ι K := PowerSeries.constantCoeff.mapMatrix
  have li : LinearIndependent K[X] Z.row := by
    refine (Matrix.linearIndependent_rows_of_det_ne_zero fun e => ?_).restrict_scalars' K[X]
    simpa [show Z.det = 0 from e, h0] using PowerSeries.constantCoeff.map_det Z
  have rk : finrank K[X] M = Fintype.card ι :=
    ((LinearMap.finrank_le_finrank_of_injective inj).antisymm (Submodule.finrank_mono LM)).trans (finrank_span_eq_card li)
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix ι ι K⟦X⟧, Submodule.span K[X] (Set.range Y.row) = M := by
    let b := (finBasisOfFinrankEq K[X] M rk).reindex (Fintype.equivFin ι).symm
    refine ⟨.of (M.subtype ∘ b), ?_⟩
    rw [Matrix.of_row, Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  obtain ⟨G, hG⟩ := rows_mem.1 fun a => hY.ge (LM (Submodule.subset_span ⟨a, rfl⟩))
  obtain ⟨A, hA⟩ := (rows_mem (U := (q : K⟦X⟧) • Y.map (PowerSeries.derivative (R := K)))).1
    fun a => hY.ge (stable _ (hY.le (Submodule.subset_span ⟨a, rfl⟩)))
  let c : Matrix ι ι K →+* Matrix ι ι K[X] := C.mapMatrix
  have hc (m) : z (up (c m)) = m := by ext; simp [z, c]
  have hd (m) : (up (c m)).map (PowerSeries.derivative (R := K)) = 0 := by ext : 1; simp [c]
  have one : z (up G) * z Y = 1 := by rw [← map_mul, ← hG]; exact h0
  have back : up (c (z Y)) * (up (c (z (up G))) * Y) = Y := by
    rw [← mul_assoc, ← map_mul, ← map_mul, mul_eq_one_comm.1 one]; simp
  let S : Sys K ι := ⟨q, c (z (up G)) * A * c (z Y), hq⟩
  have : up (c (z (up G))) * Y = S.fund := by
    refine Sys.Solves.eq_fund (?_ : _ = up S.A * _) (?_ : z _ = _)
    · simp only [S, map_mul, mul_assoc, back, ← hA, Fund.deriv_mul, hd]; simp
    · rw [map_mul, hc, one]
  refine ⟨S, G * c (z Y), rfl, ?_, by rw [← this, map_mul, mul_assoc, back, hG]⟩
  trans z (up (G * c (z Y)))
  · exact Matrix.ext fun a b => (constantCoeff_coe _).symm
  · rw [map_mul, map_mul, hc, one]

omit [CharZero K] in
theorem Indep.of_mul {G : Matrix ι ι K[X]} {Y : Matrix ι ι K⟦X⟧} {D : τ → K →+ K} (h : Indep (up G * Y) id (D ·))
    (hD : ∀ i x y, D i (x * y) = x * D i y + D i x * y) : Indep Y id (D ·) := by
  rw [Indep, linearIndependent_iff_card_le_finrank_span] at h ⊢
  set y := fun x : Option τ × ι × ι => termwise (x.1.elim id (D ·)) (Y x.2.1 x.2.2)
  have := Module.Finite.span_of_finite K[X] (Set.finite_range y)
  have mem (o : Option τ) (A : Matrix ι ι K[X]) (a b) : (up A * Y.map (termwise (o.elim id (D ·)))) a b ∈ Submodule.span K[X] (Set.range y) := by
    simp only [Matrix.mul_apply, up_apply, ← Fund.poly_smul]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(o, k, b), rfl⟩)
  have e : termwise (id : K → K) = id := by ext; simp
  refine h.trans (Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 ?_)))
  rintro ⟨_ | i, a, b⟩
  · simpa [e] using mem none G a b
  · obtain ⟨B, hB⟩ := termwise_up_mul (φ := .id K) (hD i) G Y
    change (up G * Y).map (termwise (D i)) a b ∈ _
    rw [hB, ← termwise_map]
    exact add_mem (mem (some i) _ a b) (mem none B a b)

end PCurvatureTheory.Zero.Generic
