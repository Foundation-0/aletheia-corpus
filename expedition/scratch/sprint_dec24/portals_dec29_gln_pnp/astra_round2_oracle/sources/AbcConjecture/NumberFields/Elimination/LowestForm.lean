import AbcConjecture.NumberFields.Elimination.Statement
import AbcConjecture.Foundations.WittJets.WittPolynomials.Elimination
import AbcConjecture.Foundations.WittJets.WittPolynomials.Elimination.FrobeniusSubrings
import AbcConjecture.Foundations.WittJets.WittPolynomials.WittTaylor.Basic
import AbcConjecture.Foundations.WittJets.WittPolynomials.HopfTaylorExpansion

open MvPolynomial Finsupp
noncomputable section
namespace AbcNumberFields.Elimination
open AbcFoundations.WittJets.WittPolynomials

namespace LowestFormProof

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

def addShift : O K dep →ₐ[K] MvPolynomial (Var dep) (O K dep) := aeval fun v => C (X v) + X v

omit [Fact p.Prime] in
theorem coeff_zero_addShift (F : O K dep) : (addShift F).coeff 0 = F := by
  rw [← constantCoeff_eq]
  induction F using MvPolynomial.induction_on with
  | C k => simp [addShift]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | mul_X f v hf => rw [map_mul, map_mul, hf]; simp [addShift]

theorem cop_eq_addShift {G : O K dep} (hG : G ∈ supported K {v : Var dep | v.1.2 = 0}) :
    cop p dep K G = addShift G := by
  obtain ⟨G', rfl⟩ := (AlgHom.mem_range _).1
    (show G ∈ (rename ((↑) : {v : Var dep | v.1.2 = 0} → Var dep)).range by rwa [← supported_eq_range_rename])
  suffices e : (cop p dep K).comp (rename Subtype.val) = addShift.comp (rename Subtype.val) from
    DFunLike.congr_fun e G'
  refine algHom_ext fun v => ?_
  obtain ⟨v, hv⟩ := v
  have hv' : v.1.2 = 0 := hv
  have hu := WittTaylor.uni_coeff (p := p) (K := K) v
  have hu' := WittTaylor.uni_coeff (p := p) (K := O K dep) v
  rw [hv'] at hu hu'
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, WittTaylor.cop_X, hv', WittVector.add_coeff_zero,
    WittVector.map_coeff, hu, hu', addShift, aeval_X]

omit [Fact p.Prime] in
theorem addShift_monomial_one (β : Mon dep) :
    (∀ j, (addShift (monomial β (1 : K))).coeff j ≠ 0 → j ≤ β) ∧ (addShift (monomial β (1 : K))).coeff β = 1 := by
  classical
  have step : ∀ (γ : Mon dep) (a : Var dep),
      ((∀ j, (addShift (monomial γ (1 : K))).coeff j ≠ 0 → j ≤ γ) ∧ (addShift (monomial γ (1 : K))).coeff γ = 1) →
      ((∀ j, (addShift (monomial (γ + single a 1) (1 : K))).coeff j ≠ 0 → j ≤ γ + single a 1) ∧
        (addShift (monomial (γ + single a 1) (1 : K))).coeff (γ + single a 1) = 1) := by
    intro γ a ⟨hs, ht⟩
    have hc : ∀ j, (addShift (monomial (γ + single a 1) (1 : K))).coeff j =
        (addShift (monomial γ (1 : K))).coeff j * X a +
          if a ∈ j.support then (addShift (monomial γ (1 : K))).coeff (j - single a 1) else 0 := by
      intro j
      rw [monomial_add_single, pow_one, map_mul, addShift, aeval_X, ← addShift, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_comm,
        coeff_C_mul, mul_comm, coeff_mul_X']
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [hc] at hj
      by_cases h1 : (addShift (monomial γ (1 : K))).coeff j = 0
      · rw [h1, zero_mul, zero_add] at hj
        split_ifs at hj with ha
        · have := hs _ hj
          rw [tsub_le_iff_right] at this
          exact this
        · exact absurd rfl hj
      · exact (hs j h1).trans le_self_add
    · have hn : ¬ γ + single a 1 ≤ γ := fun h => by
        have := h a
        simp at this
      have ha : a ∈ (γ + single a 1).support := by simp
      rw [hc, add_tsub_cancel_right, by_contra fun h => hn (hs _ h), zero_mul, zero_add]
      simp only [ha, ite_true, ht]
  induction β using Finsupp.induction with
  | zero =>
    rw [monomial_zero', C_1, map_one]
    refine ⟨fun j hj => ?_, AddMonoidAlgebra.coeff_one_zero⟩
    rw [coeff_one] at hj
    split_ifs at hj with h
    · exact h ▸ le_rfl
    · exact absurd rfl hj
  | single_add a b f _ hb ih =>
    clear hb
    rw [add_comm]
    induction b with
    | zero => simpa using ih
    | succ b ihb =>
      rw [single_add, ← add_assoc]
      exact step _ a ihb

omit [Fact p.Prime] in
theorem coeff_mul_of_dvd {σ A : Type} [CommSemiring A] {q : ℕ} {β : σ →₀ ℕ} (hβ : ∀ v, β v < q)
    (P Q : MvPolynomial σ A) (hQ : ∀ k ∈ Q.support, ∀ v, q ∣ k v) : (P * Q).coeff β = P.coeff β * Q.coeff 0 := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (β, 0)]
  · rintro ⟨j, k⟩ hjk hne
    have hjk : j + k = β := by simpa using hjk
    by_cases hk : k = 0
    · subst hk
      exact absurd (by simpa using hjk) hne
    by_cases hc : Q.coeff k = 0
    · rw [hc, mul_zero]
    obtain ⟨v, hv⟩ := Finsupp.ne_iff.1 hk
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hv) (hQ k (MvPolynomial.mem_support_iff.2 hc) v)
    have h2 : k v ≤ β v := by rw [← hjk]; simp
    exact absurd (hβ v) (by omega)
  · intro h
    simp at h

theorem dvd_of_mem_support_addShift [CharP K p] (i : ℕ) (b : Mon dep) (c : K) {k : Mon dep}
    (hk : k ∈ (addShift (monomial (Elimination.up id (fun _ => p ^ i) b) c)).support) (v : Var dep) :
    p ^ i ∣ k v := by
  let φK : O K dep →ₐ[K] O K dep := aeval fun v => X v ^ p ^ i
  let φq : MvPolynomial (Var dep) (O K dep) →ₐ[O K dep] MvPolynomial (Var dep) (O K dep) :=
    aeval fun v => X v ^ p ^ i
  let χ : O K dep →ₐ[K] MvPolynomial (Var dep) (O K dep) := aeval fun v => C (X v ^ p ^ i) + X v
  have hK : monomial (Elimination.up id (fun _ => p ^ i) b) c = φK (monomial b c) :=
    (Elimination.map_monomial_up (f := id) (fun v => aeval_X _ _) b c).symm
  have hc : addShift.comp φK = (φq.restrictScalars K).comp χ := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, φK, φq, χ, aeval_X, map_pow, addShift, map_add,
      aeval_C, algebraMap_eq]
    rw [add_pow_char_pow, ← map_pow]
  rw [hK, ← AlgHom.comp_apply, hc, AlgHom.comp_apply, AlgHom.restrictScalars_apply] at hk
  obtain ⟨a, -, rfl⟩ := Elimination.exists_of_mem_support (f := id) (e := fun _ => p ^ i) (φ := φq)
    (fun v => aeval_X _ _) hk
  rw [show v = id v from rfl, Elimination.up_apply Function.injective_id]
  exact dvd_mul_right _ _

def modExp (q : ℕ) (a : Mon dep) : Mon dep := a.mapRange (· % q) (Nat.zero_mod q)

omit [Fact p.Prime] in
theorem modExp_le (q : ℕ) (a : Mon dep) : modExp q a ≤ a := fun v => by
  simp only [modExp, mapRange_apply]
  exact Nat.mod_le _ _

theorem coeff_addShift_monomial [Finite ι] [CharP K p] {m : ℕ} {β : Mon dep} (hβ : ∀ v, β v < p ^ m)
    (a : Mon dep) (c : K) :
    (addShift (monomial a c)).coeff β =
      (addShift (monomial (modExp (p ^ m) a) (1 : K))).coeff β * monomial (a - modExp (p ^ m) a) c := by
  obtain ⟨b, hb⟩ := Elimination.exists_up (f := id) (e := fun _ => p ^ m) (b := a - modExp (p ^ m) a)
    Function.injective_id (fun w hw => absurd ⟨w, rfl⟩ hw) fun v => by
      simp only [id, tsub_apply, modExp, mapRange_apply]
      exact Nat.dvd_sub_mod _
  have hm : monomial a c = monomial (modExp (p ^ m) a) (1 : K) * monomial (a - modExp (p ^ m) a) c := by
    rw [monomial_mul_monomial, add_tsub_cancel_of_le (modExp_le _ a), one_mul]
  rw [hm, map_mul, ← hb, coeff_mul_of_dvd hβ _ _ fun k hk v => dvd_of_mem_support_addShift m b c hk v,
    coeff_zero_addShift]

end LowestFormProof

open LowestFormProof in
theorem lowestForm : LowestForm := by
  classical
  intro p _ K _ _ r m G γ hG hs hγ
  have hq0 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have hlow : ∀ a ∈ G.support, ∀ w : Var (constDepth r (m + 1)), w.1.2 ≠ 0 → a w = 0 := fun a ha w hw =>
    by_contra fun h => hw (mem_supported.1 hs (Finset.mem_coe.2 ((mem_vars_iff_mem_support w).2 ⟨a, ha, Finsupp.mem_support_iff.2 h⟩)))
  obtain ⟨β, hβS, hβmax⟩ := Finset.exists_maximal ((support_nonempty.2 hG).image (modExp (p ^ m)))
  obtain ⟨a₀, ha₀, hβa₀⟩ := Finset.mem_image.1 hβS
  have hβlt : ∀ v, β v < p ^ m := fun v => by
    rw [← hβa₀]
    simp only [modExp, mapRange_apply]
    exact Nat.mod_lt _ hq0
  have hβle : ∀ {a}, modExp (p ^ m) a = β → β ≤ a := fun h => h ▸ modExp_le _ _
  set H := ∑ a ∈ G.support.filter (fun a => modExp (p ^ m) a = β), monomial (a - β) (G.coeff a) with hHdef
  have hD : D p K β G = H := by
    rw [D_apply, cop_eq_addShift hs]
    conv_lhs => rw [G.as_sum]
    rw [map_sum, coeff_sum, hHdef, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [coeff_addShift_monomial hβlt]
    split_ifs with h
    · rw [h, (addShift_monomial_one β).2, one_mul]
    · rw [by_contra fun h' => h ((hβmax (Finset.mem_image_of_mem _ ha) ((addShift_monomial_one _).1 β h')).antisymm
        ((addShift_monomial_one _).1 β h')), zero_mul]
  have hHs : ∀ b ∈ H.support, ∃ a ∈ G.support, modExp (p ^ m) a = β ∧ b = a - β := fun b hb => by
    obtain ⟨a, ha, hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
    exact ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2,
      Finset.mem_singleton.1 (support_monomial_subset hb')⟩
  have hH0 : H ≠ 0 := by
    have hc : H.coeff (a₀ - β) = G.coeff a₀ := by
      rw [hHdef, coeff_sum, Finset.sum_eq_single a₀]
      · exact (coeff_monomial _ _ _).trans (ite_eq_left rfl)
      · intro a ha hne
        refine (coeff_monomial _ _ _).trans (ite_eq_right fun he => hne ?_)
        rw [← tsub_add_cancel_of_le (hβle (Finset.mem_filter.1 ha).2), he, tsub_add_cancel_of_le (hβle hβa₀)]
      · exact fun h => absurd (Finset.mem_filter.2 ⟨ha₀, hβa₀⟩) h
    exact fun h => MvPolynomial.mem_support_iff.1 ha₀ (by rw [← hc, h]; simp)
  have h0 : ∀ l, 1 ≤ constDepth r (m + 1) l := fun _ => Nat.le_add_left 1 m
  have hbar : ∀ l, bar p (constDepth r (m + 1)) K (X l) =
      X (Elimination.bot h0 l) ^ (fun l => p ^ (constDepth r (m + 1) l - 1)) l := fun l => by
    rw [bar, aeval_X, ← Elimination.uni_coeff (p := p) (Elimination.bot h0 l)]
    rfl
  obtain ⟨h, hh, hsupp⟩ := Elimination.exists_preimage hbar (R := H) fun b hb => by
    obtain ⟨a, ha, hma, rfl⟩ := hHs b hb
    refine Elimination.exists_up (fun l l' hl => congrArg (fun w : Var (constDepth r (m + 1)) => w.1.1) hl)
      (fun w hw => ?_) fun l => ?_
    · have hw0 : w.1.2 ≠ 0 := fun h => hw ⟨w.1.1, Subtype.ext (Prod.ext rfl h.symm)⟩
      rw [tsub_apply, hlow a ha w hw0, zero_tsub]
    · rw [tsub_apply, ← hma]
      simp only [constDepth, Nat.add_sub_cancel, modExp, mapRange_apply]
      exact Nat.dvd_sub_mod _
  have hdeg : ∀ b ∈ H.support, deg p 1 b = γ - deg p 1 β := fun b hb => by
    obtain ⟨a, ha, hma, rfl⟩ := hHs b hb
    have e : deg p 1 a = deg p 1 (a - β) + deg p 1 β := by
      conv_lhs => rw [← tsub_add_cancel_of_le (hβle hma)]
      exact map_add _ _ _
    have := mem_dEq.1 hγ a ha
    linarith
  have hdegh : ∀ a ∈ h.support, (Finsupp.weight (1 : Fin r → ℕ) a : ℝ) = γ - deg p 1 β := fun a ha => by
    rw [← Elimination.deg_up_bot (p := p) h0]
    exact hdeg _ (hsupp a ha)
  have hne : h ≠ 0 := by
    rintro rfl
    exact hH0 (by rw [← hh, map_zero])
  obtain ⟨a₁, ha₁⟩ := support_nonempty.2 hne
  refine ⟨β, h, Finsupp.weight (1 : Fin r → ℕ) a₁, ?_, hne, fun b hb => ?_, ?_, hh.trans hD.symm⟩
  ·
    have hβlow : ∀ v ∈ β.support, v.1.2 = 0 := fun v hv => by_contra fun h =>
      Finsupp.mem_support_iff.1 hv (Nat.eq_zero_of_le_zero ((hβle hβa₀ v).trans (hlow a₀ ha₀ v h).le))
    have hterm : ∀ v ∈ β.support, (β v : ℝ) * ((1 : Fin r → ℝ) v.1.1 * dv p v) ≤ 1 := fun v hv => by
      have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
      have hle : (β v : ℝ) * p ≤ (p : ℝ) ^ (m + 1) := by
        rw [pow_succ]
        exact_mod_cast Nat.mul_le_mul_right p (hβlt v).le
      simp only [Pi.one_apply, one_mul, dv, hβlow v hv, zero_add, pow_one, constDepth]
      rw [← mul_div_assoc, div_le_one (by positivity)]
      exact hle
    have hcard : β.support.card ≤ r := by
      refine (Finset.card_le_card_of_injOn (fun v => v.1.1) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2
        (Finset.mem_univ _)) fun v hv v' hv' he => Subtype.ext (Prod.ext he ?_)).trans (by simp)
      rw [hβlow v (Finset.mem_coe.1 hv), hβlow v' (Finset.mem_coe.1 hv')]
    calc deg p 1 β = ∑ v ∈ β.support, (β v : ℝ) * ((1 : Fin r → ℝ) v.1.1 * dv p v) := by
          rw [deg, Finsupp.weight_apply, Finsupp.sum]
          exact Finset.sum_congr rfl fun v _ => nsmul_eq_mul _ _
      _ ≤ ∑ _v ∈ β.support, (1 : ℝ) := Finset.sum_le_sum hterm
      _ ≤ r := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast hcard
  · exact_mod_cast (hdegh b (MvPolynomial.mem_support_iff.2 hb)).trans (hdegh a₁ ha₁).symm
  · rw [hdegh a₁ ha₁]
    linarith [Elimination.deg_one_nonneg (p := p) β]

end AbcNumberFields.Elimination
