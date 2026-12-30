import PCurvature.ZeroEstimate.Basic
import PCurvature.ZeroEstimate.Order.Integrality
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Valuation.ValuationSubring

noncomputable section
namespace PCurvatureTheory.Zero
open Polynomial Filter IsLocalRing
variable {F ι τ : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] [Fintype τ]

def order (S : Sys F ι) (B : τ → Matrix ι ι F[X]) (O : ValuationSubring F) (p : ℕ) : Subalgebra O (MvPolynomial τ F) :=
  Algebra.adjoin O (Set.range MvPolynomial.X ∪ {x | ∃ a b j, x = (p : F)⁻¹ • (higher (family S B).q (family S B).A p a b).coeff j})

open Classical in
def red (O : ValuationSubring F) (x : F) : ResidueField O := if h : x ∈ O then residue O ⟨x, h⟩ else 0

structure IsOrder (S : Sys F ι) (B : τ → Matrix ι ι F[X]) (O : ValuationSubring F) (p : ℕ) : Prop where
  inv : (S.q.coeff 0)⁻¹ ∈ O
  q (j) : S.q.coeff j ∈ O
  A (a b j) : (S.A a b).coeff j ∈ O
  forms (t a b j) : (B t a b).coeff j ∈ O
  point : ∀ x ∈ order S B O p, MvPolynomial.constantCoeff x ∈ O
  higher : ∀ i < p ^ 2, ∀ a b j, (i.factorial : F)⁻¹ • (higher (family S B).q (family S B).A i a b).coeff j ∈ order S B O p
  fund : ∀ i < p ^ 2, ∀ a b, PowerSeries.coeff i ((family S B).fund a b) ∈ order S B O p

theorem isOrder {S : Sys F ι} (flat : S.Flat) (B : τ → Matrix ι ι F[X]) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ O : ValuationSubring F, CharP (ResidueField O) p → IsOrder S B O p := by
  obtain ⟨M, pos, flat⟩ := flat.2
  filter_upwards [eventually_gt_atTop M, Large.eventually_mem (C (S.q.coeff 0)⁻¹), Large.eventually_mem S.q,
    eventually_all.2 fun x : ι × ι => Large.eventually_mem (S.A x.1 x.2),
    eventually_all.2 fun x : τ × ι × ι => Large.eventually_mem (B x.1 x.2.1 x.2.2)] with p hM hu hq hA hB hp O ch
  have hu : (S.q.coeff 0)⁻¹ ∈ O := by simpa using hu O ch 0
  have p0 : (p : F) ≠ 0 := mod_cast hp.ne_zero
  have hC {x} (h : x ∈ O) : MvPolynomial.C x ∈ order S B O p := Subalgebra.algebraMap_mem _ (⟨x, h⟩ : O)
  have q (j) : (family S B).q.coeff j = MvPolynomial.C (S.q.coeff j) := coeff_map _ _
  have inv : (family S B).q.coeff 0 * MvPolynomial.C (S.q.coeff 0)⁻¹ = 1 := by rw [q, ← map_mul, mul_inv_cancel₀ S.unit.ne_zero, map_one]
  have high (i) (hi : i < p ^ 2) (a b j) : (i.factorial : F)⁻¹ • (higher (family S B).q (family S B).A i a b).coeff j ∈ order S B O p := by
    obtain ⟨c, hc, e⟩ := Large.higher_mem (family S B) (order S B O p).toSubring ⟨_, hC hu, inv⟩ (fun j => q j ▸ hC (hq O ch j))
      (fun a b j => by
        simpa [family, Matrix.sum_apply] using add_mem (hC (hA (a, b) O ch j)) (sum_mem (t := .univ) fun t _ =>
          (order S B O p).mul_mem (Algebra.subset_adjoin (.inl ⟨t, rfl⟩)) (hC (hB (t, a, b) O ch j))))
      hp (fun a b j => ⟨_, Algebra.subset_adjoin (.inr ⟨a, b, j, rfl⟩), by rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul F, smul_inv_smul₀ p0]⟩) i a b j
    obtain ⟨m, hm, fac⟩ := Large.factorial_eq hp hi
    convert mul_mem (hC (Large.inv_mem O hm)) hc using 1
    rw [e, fac, ← Nat.cast_pow, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul F, smul_smul, ← MvPolynomial.smul_eq_C_mul]
    simp [p0]
  refine ⟨hu, hq O ch, fun a b => hA (a, b) O ch, fun t a b => hB (t, a, b) O ch, fun x hx => ?_, high, fun i hi a b => ?_⟩
  · induction hx using Algebra.adjoin_induction with
    | algebraMap r => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
    | mem x hx =>
      obtain ⟨t, rfl⟩ | ⟨a, b, j, rfl⟩ := hx
      · simp
      have eq : (family S B).q.map MvPolynomial.constantCoeff = S.q := by ext; simp [q]
      have eA : (family S B).A.map (Polynomial.map MvPolynomial.constantCoeff) = S.A := by ext; simp [family, Matrix.sum_apply]
      obtain ⟨c, hc, e⟩ := flat p hp a b j
      rw [← eq, ← eA, higher_map, Matrix.map_apply, coeff_map] at e
      refine Large.mem_of_integral O (m := M ^ p) (mt hp.dvd_of_dvd_pow (Nat.not_dvd_of_pos_of_lt pos hM)) ?_
      rwa [MvPolynomial.constantCoeff_smul, smul_eq_mul, mul_left_comm, Nat.cast_pow, e, inv_mul_cancel_left₀ p0]
  · convert mul_mem (pow_mem (hC hu) i) (high i hi a b 0) using 1
    rw [Sys.fund, Matrix.of_apply, PowerSeries.coeff_mk, ← mul_one (Ring.inverse _), ← inv, Ring.inverse_mul_cancel_left _ _ (family S B).unit,
      mul_smul_comm, inv_natCast_smul_eq ℚ F]

end PCurvatureTheory.Zero
