import PCurvature.ConjugateConnections.GeometricSpaces.Defs
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

noncomputable section
namespace PCurvatureTheory.Conjugate
open Polynomial Matrix Filter Topology Real
open scoped PowerSeries
open Module NumberField Hull

namespace Lucas
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {Y Y' : Matrix ι ι F⟦X⟧} {N W p : ℕ}

theorem pair_eq (h : Matrix ι ι F[X]) : pair h Y = ∑ i, ∑ j, (h i j : F⟦X⟧) * Y j i := rfl

theorem mem_solutions {v} : v ∈ solutions Y N W ↔
    ∃ h : Matrix ι ι F[X], (∀ i j, (h i j).degree < N) ∧ ∀ k, v k = PowerSeries.coeff k.2 (pair h Y) := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact ⟨0, by simp, by simp [pair_eq]⟩
  | add _ _ _ _ a b =>
    obtain ⟨h, d, e⟩ := a
    obtain ⟨h', d', e'⟩ := b
    exact ⟨h + h', fun i j => (degree_add_le _ _).trans_lt (max_lt (d i j) (d' i j)), by simp [pair_eq, e, e', add_mul, Finset.sum_add_distrib]⟩
  | smul c _ _ a =>
    obtain ⟨h, d, e⟩ := a
    exact ⟨c • h, fun i j => (degree_smul_le _ _).trans_lt (d i j), by simp [pair_eq, e, Finset.mul_sum]⟩

theorem lucas_le (hp : p ≠ 0) (φ : F ≃ₐ[ℚ] F) (S : Sys F ι) (n w : ℕ) :
    lucas₁ p φ (solutions S.fund n (w * n)) (w * (p * n)) ≤ solutions ((S.map (φ : F →+* F)).expand p hp).fund (p * n) (w * (p * n)) := by
  refine Submodule.span_le.2 ?_
  rintro v ⟨i, z, hz, hv⟩
  obtain ⟨h, d, e⟩ := mem_solutions.1 hz
  let lift (a : F[X]) := X ^ (i : ℕ) * expand F p (a.map (φ : F →+* F))
  have coe (a : F[X]) : (lift a : F⟦X⟧) = PowerSeries.X ^ (i : ℕ) * PowerSeries.expand p hp (PowerSeries.map (φ : F →+* F) a) := by
    simp only [lift, coe_mul, coe_pow, coe_X]
    congr 1
    ext k
    simp [PowerSeries.coeff_expand, coeff_expand (Nat.pos_of_ne_zero hp)]
  refine mem_solutions.2 ⟨h.map lift, fun a b => ?_, fun ⟨u, k⟩ => ?_⟩
  · by_cases h0 : h a b = 0
    · simpa only [map_apply, lift, h0, Polynomial.map_zero, map_zero, mul_zero, degree_zero] using WithBot.bot_lt_natCast _
    have := (natDegree_lt_iff_degree_lt h0).2 (d a b)
    simp only [map_apply, lift]
    refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 (natDegree_mul_le.trans_lt ?_))
    rw [natDegree_X_pow, natDegree_expand, natDegree_map]
    nlinarith [i.2]
  have : pair (h.map lift) ((S.map (φ : F →+* F)).expand p hp).fund =
      PowerSeries.X ^ (i : ℕ) * PowerSeries.expand p hp (PowerSeries.map (φ : F →+* F) (pair h S.fund)) := by
    simp only [pair_eq, Sys.fund_expand, Sys.fund_map, map_apply, coe, map_sum, map_mul, Finset.mul_sum, mul_assoc]
  rw [hv, this, PowerSeries.coeff_X_pow_mul']
  by_cases hk : ∃ l, (k : ℕ) = i + p * l
  · obtain ⟨l, hl⟩ := hk
    have lt : l < w * n := by have := k.2; by_contra! h; nlinarith
    rw [Finset.sum_eq_single_of_mem ⟨l, lt⟩ (by simp [hl]) fun b hb ne => by simp [hl, hp] at hb; exact (ne (Fin.ext hb.symm)).elim]
    simp [e, hl]
  · push Not at hk
    simp only [hk, Finset.filter_false, Finset.sum_empty]
    split_ifs with le
    · exact (PowerSeries.coeff_expand_of_not_dvd _ _ _ fun ⟨l, hl⟩ => hk l (by omega)).symm
    rfl

theorem exists_multiple {Z} (le : Z ≤ solutions Y N W) {d : ℝ} (hd : finrank F (solutions Y N W) ≤ finrank F Z + d)
    (lt : Fintype.card (ι × ι) * d < N) :
    ∃ P : F[X], P ≠ 0 ∧ P.degree < N ∧ ∀ i j, (fun k => PowerSeries.coeff k.2 ((P : F⟦X⟧) * Y i j)) ∈ Z := by
  let f (i : ι × ι) : degreeLT F N →ₗ[F] solutions Y N W :=
    { toFun P := ⟨fun k => PowerSeries.coeff k.2 ((P.1 : F⟦X⟧) * Y i.1 i.2), mem_solutions.2 ⟨single i.2 i.1 P.1,
        fun a b => by rw [single_apply]; split_ifs; exacts [mem_degreeLT.1 P.2, by simp],
        fun k => by simp [pair_eq, single_apply, ite_and, apply_ite (fun a : F[X] => (a : F⟦X⟧)), -map_sum]⟩⟩
      map_add' _ _ := by ext; simp [add_mul]
      map_smul' _ _ := by ext; simp }
  let Z' := Z.comap (solutions Y N W).subtype
  have h1 := Z'.finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe le).finrank_eq] at h1
  have := Free.of_divisionRing F (solutions Y N W ⧸ Z')
  have := (degreeLTEquiv F N).symm.finiteDimensional
  have : finrank F (ι × ι → solutions Y N W ⧸ Z') < finrank F (degreeLT F N) := by
    rw [(degreeLTEquiv F N).finrank_eq, finrank_pi_fintype, finrank_fin_fun, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.cast_lt (α := ℝ)]
    rw [← h1, Nat.cast_add] at hd
    rw [Nat.cast_mul]
    exact lt_of_le_of_lt (by gcongr; linarith) lt
  obtain ⟨P, hP, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := LinearMap.pi fun i => Z'.mkQ ∘ₗ f i) this)
  exact ⟨P, by simpa using ne, mem_degreeLT.1 P.2, fun i j => (Submodule.Quotient.mk_eq_zero Z').1 (congrFun (LinearMap.mem_ker.1 hP) (i, j))⟩

theorem exists_congruence [Nonempty ι] (S : Sys F ι) {𝔭 𝔞 : Ideal (𝓞 F)} (h𝔭 : 𝔭 ≠ ⊤) {d : ℝ} {Z} (h : Congruent 𝔞 d (solutions S.fund N W) Z)
    (le : Z ≤ solutions Y' N W) (lt : Fintype.card (ι × ι) * d < N) (hW : N ≤ W) :
    ∃ (P : F[X]) (H : ι → ι → Matrix ι ι F[X]) (u v : ι → ι → Fin W → 𝓞 F),
      P.degree < N ∧ (∀ i j a b, (H i j a b).degree < N) ∧ (∃ i j k, u i j k ∉ 𝔭) ∧ ∀ i j k,
        u i j k = PowerSeries.coeff k ((P : F⟦X⟧) * S.fund i j) ∧ v i j k = PowerSeries.coeff k (pair (H i j) Y') ∧ u i j k - v i j k ∈ 𝔞 := by
  obtain ⟨Z₀, le₀, hd, h⟩ := h
  obtain ⟨P, ne, deg, mem⟩ := exists_multiple le₀ hd lt
  let i := Classical.arbitrary ι
  let x (t : ι × ι × Fin W) := PowerSeries.coeff t.2.2 ((P : F⟦X⟧) * S.fund t.1 t.2.1)
  obtain ⟨k, hk⟩ : ∃ k, x (i, i, k) ≠ 0 := by
    by_contra! h0
    have unit : IsUnit (S.fund i i) := PowerSeries.isUnit_iff_constantCoeff.2 (by
      rw [← map_apply (M := S.fund) (f := PowerSeries.constantCoeff), S.constantCoeff_fund]; simp)
    have := PowerSeries.X_pow_dvd_iff.1 (unit.dvd_mul_right.1 (PowerSeries.X_pow_dvd_iff.2 fun k hk => h0 ⟨k, hk⟩))
    exact ne (by simpa using this P.natDegree (((natDegree_lt_iff_degree_lt ne).2 deg).trans_le hW))
  obtain ⟨c, int, t, -, ht⟩ := Ideal.exist_integer_multiples_notMem h𝔭 Finset.univ x (Finset.mem_univ _) hk
  choose u hu using fun i j k => int (i, j, k) (Finset.mem_univ _)
  choose v hv cong using fun i j => h (fun k => u i j k.2) (by
    have := Z₀.smul_mem c (mem i j)
    simp only [Hull.lattice, Set.mem_ofPred_eq]
    convert this with k
    exact hu i j k.2)
  choose H dH eH using fun i j => mem_solutions.1 (le (hv i j))
  refine ⟨c • P, H, u, fun i j k => v i j ((), k), (degree_smul_le _ _).trans_lt deg, dH,
    ⟨t.1, t.2.1, t.2.2, fun m => ht ((FractionalIdeal.mem_coeIdeal _).2 ⟨_, m, hu _ _ _⟩)⟩, fun i j k => ⟨?_, eH i j _, cong i j ((), k)⟩⟩
  exact (hu i j k).trans (by simp [x])

end Lucas

end PCurvatureTheory.Conjugate
