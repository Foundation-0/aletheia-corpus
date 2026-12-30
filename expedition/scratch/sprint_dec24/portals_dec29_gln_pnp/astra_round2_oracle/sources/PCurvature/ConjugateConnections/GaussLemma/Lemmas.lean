import PCurvature.ConjugateConnections.Basic
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.GroupTheory.Exponent
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Polynomial.GaussNorm

noncomputable section
namespace PCurvatureTheory.Conjugate.Gauss
open Polynomial NumberField IsDedekindDomain Module
open scoped PowerSeries
variable {F : Type} [Field F]

def O : Subring F[X] where
  carrier := {f | ∀ k, IsIntegral ℤ (f.coeff k)}
  zero_mem' _ := isIntegral_zero
  one_mem' k := by rw [coeff_one]; split_ifs; exacts [isIntegral_one, isIntegral_zero]
  add_mem' hf hg k := by rw [coeff_add]; exact (hf k).add (hg k)
  neg_mem' hf k := by rw [coeff_neg]; exact (hf k).neg
  mul_mem' hf hg k := by rw [coeff_mul]; exact .sum _ fun p _ => (hf _).mul (hg _)

def hasse (j : ℕ) (y : F⟦X⟧) : F⟦X⟧ := .mk fun k => (k + j).choose j * PowerSeries.coeff (k + j) y

theorem hasse_mul (g : F[X]) (y : F⟦X⟧) (j : ℕ) :
    hasse j (y * (g : F⟦X⟧)) = ∑ l ∈ Finset.range (j + 1), hasse l y * (hasseDeriv (j - l) g : F[X]) := by
  ext k
  have h := congrArg (coeff · k) (hasseDeriv_mul j (y.trunc (k + j + 1)) g)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [finsetSum_coeff, hasseDeriv_coeff, coeff_mul, PowerSeries.coeff_trunc] at h
  simp only [hasse, map_sum, PowerSeries.coeff_mul, PowerSeries.coeff_mk, coeff_coe, hasseDeriv_coeff]
  refine .trans (congrArg _ (Finset.sum_congr rfl fun p hp => ?_)) (h.trans (Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun p hp => ?_))
  · rw [ite_eq_left (by simp at hp; omega)]
  · rw [ite_eq_left (by simp at hp hl; omega)]

theorem iterate_derivative (j : ℕ) (y : F⟦X⟧) : (PowerSeries.derivative (R := F))^[j] y = j.factorial • hasse j y := by
  induction j generalizing y with
  | zero => ext; simp [hasse]
  | succ j ih =>
    ext k
    have h := congrArg (Nat.cast (R := F)) (Nat.add_one_mul_choose_eq (k + j) j)
    rw [Function.iterate_succ_apply, ih, map_nsmul, map_nsmul]
    simp only [hasse, PowerSeries.coeff_mk, PowerSeries.coeff_derivative, nsmul_eq_mul, Nat.factorial_succ, ← add_assoc]
    push_cast at h ⊢
    linear_combination j.factorial * PowerSeries.coeff (k + j + 1) y * h

theorem exists_combination {G : Type*} [AddCommGroup G] (H : AddSubgroup G) {n : ℕ} (u : Fin n → G) {d : Fin n → ℕ}
    (hd : ∀ j, 0 < d j) (hu : ∀ j, d j • u j ∈ H) :
    ∃ a : Fin n → ℕ, (∀ j, a j < d j) ∧ ∀ D : ℕ, D • ∑ j, a j • u j ∈ H → ∀ j, D • u j ∈ H := by
  simp only [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sum] at hu ⊢
  have key (s : Finset (Fin n)) : ∃ z ∈ AddSubmonoid.closure (Set.range fun j => (u j : G ⧸ H)),
      ∀ j ∈ s, addOrderOf (u j : G ⧸ H) ∣ addOrderOf z := by
    induction s using Finset.induction with
    | empty => exact ⟨0, zero_mem _, by simp⟩
    | insert i s _ ih =>
      obtain ⟨z, hz, h⟩ := ih
      obtain ⟨w, hw, e⟩ := (AddCommute.all (u i : G ⧸ H) z).exists_addOrderOf_eq_lcm
      refine ⟨w, AddSubmonoid.closure_le.2 (Set.pair_subset (AddSubmonoid.subset_closure (Set.mem_range_self i)) hz) hw, ?_⟩
      rw [e, Finset.forall_mem_insert]
      exact ⟨Nat.dvd_lcm_left _ _, fun j hj => (h j hj).trans (Nat.dvd_lcm_right _ _)⟩
  obtain ⟨z, hz, h⟩ := key .univ
  obtain ⟨a, rfl⟩ := AddSubmonoid.mem_closure_range_iff_of_fintype.1 hz
  refine ⟨fun j => a j % d j, fun j => Nat.mod_lt _ (hd j), fun D hD j => ?_⟩
  simp only [← nsmul_eq_mod_nsmul _ (hu _)] at hD
  exact addOrderOf_dvd_iff_nsmul_eq_zero.1 ((h j (by simp)).trans (addOrderOf_dvd_iff_nsmul_eq_zero.2 hD))

variable [NumberField F]

theorem isIntegral_iff {x : F} : IsIntegral ℤ x ↔ ∀ v : HeightOneSpectrum (𝓞 F), v.adicAbv one_lt_two x ≤ 1 := by
  refine ⟨fun h v => v.adicAbv_coe_le_one (K := F) one_lt_two ⟨x, h⟩, fun h => ?_⟩
  obtain ⟨r, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F x fun v =>
    (WithZeroMulInt.toNNReal_le_one_iff one_lt_two).1 (h v)
  exact r.2

theorem kronecker {f g : F[X]} (h : f * g ∈ O) (a b : ℕ) : IsIntegral ℤ (f.coeff a * g.coeff b) := by
  refine isIntegral_iff.2 fun v => ?_
  obtain ⟨k, hk⟩ := (f * g).exists_eq_gaussNorm (v.adicAbv (K := F) one_lt_two) 1
  have := mul_le_mul (f.le_gaussNorm (v.adicAbv (K := F) one_lt_two) zero_le_one a) (g.le_gaussNorm (v.adicAbv (K := F) one_lt_two) zero_le_one b)
    (by positivity) (gaussNorm_nonneg _ _ zero_le_one)
  rw [← gaussNorm_mul (v.isNonarchimedean_adicAbv _) one_pos, hk] at this
  exact le_trans (by simpa using this) (isIntegral_iff.1 (h k) v)

theorem mul_hasseDeriv_mem {f g : F[X]} (h : f * g ∈ O) (j : ℕ) : f * hasseDeriv j g ∈ O := fun k => by
  rw [coeff_mul]
  refine .sum _ fun p _ => ?_
  rw [hasseDeriv_coeff, mul_left_comm]
  exact (isIntegral_natCast _).mul (kronecker h _ _)

theorem cancel {f g : F[X]} {D : ℕ} (hg : g ≠ 0) (hD : IsIntegral ℤ (D / g.leadingCoeff)) (h : f * g ∈ O) : D * f ∈ O := fun k => by
  convert (kronecker h k g.natDegree).mul hD using 1
  have := leadingCoeff_ne_zero.2 hg
  rw [coeff_natCast_mul, coeff_natDegree]
  field_simp

theorem exists_cancel {g : F[X]} {r : ℝ} (hg : g ≠ 0) (h : Hull.Low r fun k => g.coeff k) :
    ∃ D : ℕ, 0 < D ∧ D ≤ r ^ finrank ℚ F ∧ ∀ f : F[X], f * g ∈ O → D * f ∈ O := by
  obtain ⟨x, e⟩ : ∃ x : 𝓞 F, (x : F) = g.leadingCoeff := ⟨⟨_, (h g.natDegree).1⟩, rfl⟩
  have hx : (x : F) ≠ 0 := e ▸ leadingCoeff_ne_zero.2 hg
  refine ⟨(Ideal.span {x}).absNorm, ?_, ?_, fun f => cancel hg ?_⟩
  · simpa [Algebra.norm_eq_zero_iff] using hx
  · have h1 := congrArg norm (Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F))
    rw [← Algebra.coe_norm_int, map_intCast, Complex.norm_intCast, norm_prod] at h1
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, h1, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ, ← Finset.prod_const, e]
    gcongr with σ
    exact (norm_embedding_le_house _ σ.toRingHom).trans (h _).2
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.span {x}).absNorm_mem
    rw [← e, ← eq_div_of_mul_eq hx (a := (c : F)) (by simpa using congrArg (algebraMap (𝓞 F) F) hc)]
    exact c.2

end PCurvatureTheory.Conjugate.Gauss
