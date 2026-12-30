import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex

namespace PCurvatureTheory.Zero.Heights
open MvPolynomial Finset MonomialOrder
variable (F : Type) {K ν σ : Type} [Field F] [Field K] [Algebra F K]

def low (a : ν → K) (E : ℕ) : Submodule F K where
  carrier := {x | ∃ P : MvPolynomial ν F, P.totalDegree ≤ E ∧ aeval a P = x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨P, hP, e⟩ ⟨Q, hQ, e'⟩ => ⟨P + Q, (totalDegree_add ..).trans (max_le hP hQ), by simp [e, e']⟩
  smul_mem' := fun c _ ⟨P, hP, e⟩ => ⟨c • P, (totalDegree_smul_le ..).trans hP, by simp [e]⟩

variable {F} {a : ν → K} {E E' : ℕ} {x y : K}

theorem low_const (c : F) : algebraMap F K c ∈ low F a E := ⟨C c, by simp⟩

theorem low_one : 1 ∈ low F a E := ⟨1, by simp⟩

theorem low_self (i : ν) : a i ∈ low F a 1 := ⟨X i, by simp⟩

theorem low_mono (h : E ≤ E') : low F a E ≤ low F a E' := fun _ ⟨P, hP, e⟩ => ⟨P, hP.trans h, e⟩

theorem low_mul : x ∈ low F a E → y ∈ low F a E' → x * y ∈ low F a (E + E') :=
  fun ⟨P, hP, e⟩ ⟨Q, hQ, e'⟩ => ⟨P * Q, (totalDegree_mul ..).trans (add_le_add hP hQ), by simp [e, e']⟩

theorem low_prod {x : σ → K} (h : ∀ j, x j ∈ low F a E) (s : Finset σ) : ∏ j ∈ s, x j ∈ low F a (#s * E) := by
  induction s using Finset.cons_induction with
  | empty => exact low_one
  | cons j s _ ih => rw [prod_cons, card_cons, mul_comm (x j), add_one_mul]; exact low_mul ih (h j)

theorem exists_standard [Fintype ν] {n : ℕ} (h : ∀ J : Finset ν, AlgebraicIndepOn F a J → #J < n) :
    ∃ d, ∀ P : MvPolynomial ν F, ∃ Q : MvPolynomial ν F, Q.totalDegree ≤ P.totalDegree ∧ aeval a P = aeval a Q ∧
      ∀ c ∈ Q.support, #{i | d < c i} < n := by
  let : LinearOrder ν := .lift' _ (Fintype.equivFin ν).injective
  let B := {P : MvPolynomial ν F | aeval a P = 0 ∧ P ≠ 0}
  have H (J : Finset ν) : ∃ P, n ≤ #J → P ∈ B ∧ ∀ i ∉ J, degLex.degree P i = 0 := by
    by_cases hJ : AlgebraicIndepOn F a J
    · exact ⟨0, fun hn => absurd (h J hJ) hn.not_gt⟩
    simp only [AlgebraicIndepOn, algebraicIndependent_iff, not_forall] at hJ
    obtain ⟨P, e, hP⟩ := hJ
    have h0 := (map_ne_zero_iff _ (rename_injective _ Subtype.val_injective)).2 hP
    refine ⟨rename Subtype.val P, fun _ => ⟨⟨by rwa [aeval_rename], h0⟩, fun i hi => ?_⟩⟩
    obtain ⟨u, hu, -⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 (degLex.degree_mem_support h0))
    rw [← hu]
    exact Finsupp.mapDomain_of_notMem_range _ _ (by simpa using hi)
  choose P hP using H
  obtain ⟨d, hd⟩ := Finite.exists_le fun x : Finset ν × ν => degLex.degree (P x.1) x.2
  refine ⟨d, fun f => ?_⟩
  obtain ⟨g, Q, e, hg, hQ⟩ := degLex.div_set (B := B) (fun b hb => degLex.isUnit_leadingCoeff.2 hb.2) f
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at e
  refine ⟨Q, ?_, ?_, fun c hc => not_le.1 fun hn => hQ c hc _ (hP _ hn).1 fun i => ?_⟩
  · rw [eq_sub_of_add_eq' e.symm]
    exact (totalDegree_sub ..).trans <| max_le le_rfl <| totalDegree_finsetSum_le fun b _ =>
      degLex_totalDegree_monotone (by rw [smul_eq_mul, mul_comm]; exact hg b)
  · rw [e, map_add, map_sum, sum_eq_zero fun b _ => by simp [b.2.1], zero_add]
  · by_cases hi : d < c i
    · exact (hd (_, i)).trans hi.le
    · simp [(hP _ hn).2 i (by simpa using hi)]

theorem exists_growth [Fintype ν] {n : ℕ} (h : ∀ J : Finset ν, AlgebraicIndepOn F a J → #J < n) :
    ∃ C, ∀ (E m : ℕ) (w : Fin m → K), LinearIndependent F w → (∀ j, w j ∈ low F a E) → m ≤ C * (E + 1) ^ (n - 1) := by
  classical
  obtain ⟨d, hd⟩ := exists_standard h
  let S : Finset (Finset ν) := {J | #J < n}
  refine ⟨#S * (d + 1) ^ Fintype.card ν, fun E m w hw hE => ?_⟩
  let T := S.biUnion fun J => Fintype.piFinset fun i => range ((d + 1) * if i ∈ J then E + 1 else 1)
  calc m ≤ #(T.image fun c => ∏ i, a i ^ c i) := by
        suffices H : Set.range w ≤ Submodule.span F (T.image fun c => ∏ i, a i ^ c i : Set K) by
          simpa only [Fintype.card_fin, coe_sort_coe, Fintype.card_coe] using linearIndependent_le_span_aux' w hw _ H
        rintro _ ⟨j, rfl⟩
        obtain ⟨P, hP, e⟩ := hE j
        obtain ⟨Q, hQ, e', hn⟩ := hd P
        rw [← e, e', aeval_def, eval₂_eq']
        refine Submodule.sum_mem _ fun c hc => ?_
        rw [← Algebra.smul_def]
        refine Submodule.smul_mem _ _ <| Submodule.subset_span <| mem_image.2
          ⟨c, mem_biUnion.2 ⟨_, mem_filter.2 ⟨mem_univ _, hn c hc⟩, Fintype.mem_piFinset.2 fun i => ?_⟩, rfl⟩
        have := (monomial_le_degreeOf i hc).trans (degreeOf_le_totalDegree Q i)
        simp only [mem_range, mem_filter, mem_univ, true_and]
        split_ifs
        · exact lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ d.succ_pos)
        · omega
    _ ≤ #T := card_image_le
    _ ≤ _ := by
        rw [mul_assoc]
        refine card_biUnion_le_card_mul _ _ _ fun J hJ => ?_
        have := (mem_filter.1 hJ).2
        simp only [Fintype.card_piFinset, card_range, prod_mul_distrib, prod_const, prod_ite_mem, univ_inter, card_univ]
        gcongr <;> omega

end PCurvatureTheory.Zero.Heights
