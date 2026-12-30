module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.PolynomialRepresentations
public import AbcConjecture.Foundations.WittJets.WittPolynomials.ArtinHassePairing
import AbcConjecture.Foundations.WittJets.WittPolynomials.CharacterFactors.FrobeniusExpansion
import AbcConjecture.Foundations.WittJets.WittPolynomials.CharacterFactors.Isobaric

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p dep) in
def fac (c : ℕ → ℕ) {A : Type} [CommRing A] (l : ι) (i : ℕ) (ν : A) : O A dep :=
  truncArtinHassePairing c (dep l) (Pt.frob (fun _ => i) (uni p dep A) l) (C ν)

section truncArtinHassePairing
variable {c : ℕ → ℕ} {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S} {ν : S}

omit [Fact p.Prime] in
private theorem truncArtinHassePairing_congr_coeff (h : ∀ k < n, ξ.coeff k = η.coeff k) : truncArtinHassePairing c n ξ ν = truncArtinHassePairing c n η ν :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

private theorem sum_zero_pow (hc : c 0 = 1) (n : ℕ) : ∑ i ∈ Finset.range (p ^ n), (c i : S) * 0 ^ i = 1 := by
  rw [Finset.sum_eq_single 0 (fun i _ hi => by rw [zero_pow hi, mul_zero])
    fun h => absurd (Finset.mem_range.2 (Nat.pow_pos (Fact.out : p.Prime).pos)) h, hc]
  simp

private theorem truncArtinHassePairing_eq_one (hc : c 0 = 1) (h : ∀ k, ξ.coeff k * ν ^ p ^ k = 0) : truncArtinHassePairing c n ξ ν = 1 :=
  Finset.prod_eq_one fun k _ => by rw [h k, sum_zero_pow hc]

private theorem truncArtinHassePairing_pow_eq_one (hc : c 0 = 1) (hp : (p : S) = 0) (hν : ν ^ p ^ n = 0) : truncArtinHassePairing c n ξ ν ^ p ^ n = 1 := by
  have h : ν ∣ truncArtinHassePairing c n ξ ν - 1 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_truncArtinHassePairing,
      truncArtinHassePairing_eq_one hc, sub_self]
    intro k
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ν),
      zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne', mul_zero]
  obtain ⟨u, hu⟩ := h
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) 1 (ν * u) n
  rw [eq_add_of_sub_eq' hu, hr, mul_pow, hν, hp]
  simp

end truncArtinHassePairing

section fac
variable {c : ℕ → ℕ} {A : Type} [CommRing A]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem coeff_uni_var (l : ι) (k : ℕ) (h : k < dep l) : (uni p dep A l).coeff k = X (CharacterFactors.var l k h) :=
  CharacterFactors.coeff_uni (CharacterFactors.var l k h)

omit [Fintype ι] [DecidableEq ι] in
private theorem ev_fac (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) {S : Type} [CommRing S] [Algebra A S]
    (z : Pt p ι S) :
    ev A dep z (fac p dep c l i ν) = truncArtinHassePairing c (dep l) (Pt.frob (fun _ => i) z l) (algebraMap A S ν) := by
  have h := map_truncArtinHassePairing c (dep l) (ev A dep z : O A dep →+* S) (Pt.frob (fun _ => i) (uni p dep A) l) (C ν)
  have hC : (ev A dep z : O A dep →+* S) (C ν) = algebraMap A S ν := (ev A dep z).commutes ν
  rw [hC] at h
  refine h.trans (truncArtinHassePairing_congr_coeff fun k hk => ?_)
  rw [WittVector.map_coeff, CharacterFactors.coeff_frob (CharacterFactors.natCast_eq_zero hp _), CharacterFactors.coeff_frob (CharacterFactors.natCast_eq_zero hp _),
    map_pow, coeff_uni_var l k hk, RingHom.coe_coe, ev_X]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem fac_eq (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    fac p dep c l i ν = ∏ k : Fin (dep l), ∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (CharacterFactors.var l k k.2) (p ^ i * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j) := by
  rw [fac, truncArtinHassePairing, Finset.prod_range]
  refine Finset.prod_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [CharacterFactors.coeff_frob (CharacterFactors.natCast_eq_zero hp _), coeff_uni_var l k k.2, ← C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, map_natCast]
  ring

omit [Fintype ι] in
private theorem fac_mem_iso {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A] {Φ : (ι → ℕ) → σ}
    [SetLike.GradedMonoid Φ] (hp : (p : A) = 0) {l : ι} {i : ℕ} {ν : A} (hν : ν ∈ Φ (Pi.single l (p ^ i))) :
    fac p dep c l i ν ∈ CharacterFactors.Iso p dep Φ := by
  rw [fac_eq hp]
  refine prod_mem fun k _ => sum_mem fun j _ => CharacterFactors.monomial_mem_iso ?_
  have e : tw p (Finsupp.single (CharacterFactors.var l k k.2) (p ^ i * j)) =
      (p ^ (k : ℕ) * j) • (Pi.single l (p ^ i) : ι → ℕ) := by
    rw [CharacterFactors.tw_single_var, ← Pi.single_smul, smul_eq_mul]
    congr 1
    ring
  rw [e, ← nsmul_eq_mul, ← pow_mul]
  exact nsmul_mem (SetLike.pow_mem_graded _ hν) _

omit [Fintype ι] [DecidableEq ι] in
private theorem fac_pow (hc : c 0 = 1) (hp : (p : A) = 0) (l : ι) (i : ℕ) {ν : A} (hν : ν ^ p ^ dep l = 0) :
    fac p dep c l i ν ^ p ^ dep l = 1 :=
  truncArtinHassePairing_pow_eq_one hc (CharacterFactors.natCast_eq_zero hp _) (by rw [← map_pow, hν, map_zero])

omit [Fintype ι] [DecidableEq ι] in
private theorem expand_fac (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    expand p (fac p dep c l i ν) = fac p dep c l (i + 1) ν := by
  rw [← ev_uni (p := p) (expand p _), ← CharacterFactors.ev_frob hp, ev_fac hp]
  rfl

omit [Fintype ι] in
private theorem coeff_linear_fac (hc : IsArtinHasseCoeff p c) (hp : (p : A) = 0) (l : ι) (ν : A) (v : Var dep) :
    (fac p dep c l 0 ν).coeff (Finsupp.single v 1) = if v.1.1 = l then ν ^ p ^ v.1.2 else 0 := by
  have hconst : ∀ k : Fin (dep l), constantCoeff (∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (CharacterFactors.var l k k.2) (p ^ 0 * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j)) = 1 := fun k => by
    rw [map_sum, ← sum_zero_pow (p := p) hc.zero (dep l)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · simp [constantCoeff_monomial, hj]
  have hlin : ∀ k : Fin (dep l), (∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (CharacterFactors.var l k k.2) (p ^ 0 * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j) : O A dep).coeff
        (Finsupp.single v 1) = if CharacterFactors.var l k k.2 = v then ν ^ p ^ (k : ℕ) else 0 := fun k => by
    have h1 : 1 ∈ Finset.range (p ^ dep l) :=
      Finset.mem_range.2 (Nat.one_lt_pow k.pos.ne' (Fact.out : p.Prime).one_lt)
    rw [coeff_sum, Finset.sum_eq_single_of_mem 1 h1]
    · simp [coeff_monomial, hc.one, Finsupp.single_left_inj]
    · intro j _ hj
      simp [coeff_monomial, Finsupp.single_eq_single_iff, hj]
  rw [fac_eq hp, CharacterFactors.coeff_linear_prod v _ fun k _ => hconst k, Finset.sum_congr rfl fun k _ => hlin k]
  obtain ⟨⟨l', k'⟩, hv⟩ := v
  split_ifs with h
  · obtain rfl : l' = l := h
    rw [Finset.sum_eq_single_of_mem ⟨k', hv⟩ (Finset.mem_univ _)]
    · exact ite_eq_left rfl
    · exact fun k _ hk => ite_eq_right fun e => hk (Fin.ext (congrArg (fun u : Var dep => u.1.2) e))
  · exact Finset.sum_eq_zero fun k _ => ite_eq_right fun e => h (congrArg (fun u : Var dep => u.1.1) e).symm

end fac

theorem isCharacter_artinHasseFactor {c : ℕ → ℕ} (hc : IsArtinHasseCoeff p c) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι) (i : ℕ) {ν : A}
    (hν : ν ^ p ^ dep l = 0) : IsWittGroupCharacter p (fac p dep c l i ν) := by
  refine ⟨?_, fun S _ _ x y => ?_⟩
  · rw [← ev_zero (p := p), ev_fac hp]
    refine truncArtinHassePairing_eq_one hc.zero fun k => ?_
    rw [CharacterFactors.coeff_frob hp, Pi.zero_apply, WittVector.zero_coeff,
      zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne', zero_mul]
  · rw [ev_fac hp, ev_fac hp, ev_fac hp, CharacterFactors.frob_add, Pi.add_apply]
    exact hc.add S (CharacterFactors.natCast_eq_zero hp S) _ _ (by rw [← map_pow, hν, map_zero]) _ _

theorem coeff_fac (c : ℕ → ℕ) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) (I : Mon dep)
    (hI : (fac p dep c l i ν).coeff I ≠ 0) :
    ∃ s z : ℕ, tw p I = Pi.single l (p ^ i * s) ∧ (fac p dep c l i ν).coeff I = z * ν ^ s := by
  have hν : ν ∈ CharacterFactors.powPiece (Pi.single l (p ^ i)) ν (Pi.single l (p ^ i)) :=
    AddSubmonoid.subset_closure ⟨1, (one_smul _ _).symm, (pow_one _).symm⟩
  have h0 : (Pi.single l (p ^ i) : ι → ℕ) ≠ 0 :=
    Pi.single_ne_zero_iff.2 (Nat.pow_pos (Fact.out : p.Prime).pos).ne'
  obtain ⟨s, z, hs, hz⟩ := CharacterFactors.exists_of_mem_powPiece h0 (fac_mem_iso hp hν I) hI
  exact ⟨s, z, by rw [hs, ← Pi.single_smul, smul_eq_mul, mul_comm], hz⟩

theorem IsWittGroupCharacter.exists_expand {A : Type} [CommRing A] (hp : (p : A) = 0) {T : O A dep} (h : IsWittGroupCharacter p T)
    (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) : ∃ T' : O A dep, IsWittGroupCharacter p T' ∧ expand p T' = T :=
  CharacterFactors.exists_expand hp h h1

private theorem IsWittGroupCharacter.exists_peel {c : ℕ → ℕ} (hc : IsArtinHasseCoeff p c) (K : Type) [CommRing K] {A : Type} [CommRing A]
    [Algebra K A] (hp : (p : A) = 0) {T : O A dep} (h : IsWittGroupCharacter p T) :
    ∃ (ν : ι → A) (T' : O A dep), (∀ l, ν l ∈ coeffSpanOfDegree p K T (Pi.single l (p ^ 0))) ∧ (∀ l, ν l ^ p ^ dep l = 0) ∧
      IsWittGroupCharacter p T' ∧ (∀ I, T'.coeff I ∈ coeffSpanOfDegree p K T (p • tw p I)) ∧
      T = expand p T' * ∏ l, fac p dep c l 0 (ν l) := by
  have := CharacterFactors.gradedMonoid_coeffSpanOfDegree K h
  let ν : ι → A := fun l => if h0 : 0 < dep l then T.coeff (Finsupp.single (CharacterFactors.var l 0 h0) 1) else 0
  have hmem : ∀ l, ν l ∈ coeffSpanOfDegree p K T (Pi.single l (p ^ 0)) := fun l => by
    simp only [ν]
    split_ifs with h0
    · have := CharacterFactors.coeff_mem_coeffSpanOfDegree (p := p) K T (Finsupp.single (CharacterFactors.var l 0 h0) 1)
      rwa [CharacterFactors.tw_single_var, one_mul] at this
    · exact zero_mem _
  have hnil : ∀ l, ν l ^ p ^ dep l = 0 := fun l => by
    simp only [ν]
    split_ifs with h0
    · exact CharacterFactors.coeff_linear_pow_dep hp h l h0
    · exact zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne'
  have hfac : ∀ l, IsWittGroupCharacter p (fac p dep c l 0 (ν l)) := fun l => isCharacter_artinHasseFactor hc hp l 0 (hnil l)
  set G : O A dep := ∏ l, fac p dep c l 0 (ν l) with hG
  have hGlin : ∀ v, G.coeff (Finsupp.single v 1) = T.coeff (Finsupp.single v 1) := fun v => by
    have h0 : 0 < dep v.1.1 := Nat.zero_lt_of_lt v.2
    rw [hG, CharacterFactors.coeff_linear_prod v _ fun l _ => (hfac l).zero,
      Finset.sum_congr rfl fun l _ => coeff_linear_fac hc hp l (ν l) v, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ _)]
    simp only [ν, dite_eq_left h0]
    exact (CharacterFactors.coeff_linear_eq_pow hp h v.1.1 h0 v.1.2 v.2).symm
  have hG1 : constantCoeff G = 1 := by rw [hG, map_prod, Finset.prod_eq_one fun l _ => (hfac l).zero]
  let H : O A dep := ∏ l, fac p dep c l 0 (ν l) ^ (p ^ dep l - 1)
  have hHG : H * G = 1 := by
    rw [hG, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun l _ => ?_
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pow_pos (Fact.out : p.Prime).pos), fac_pow hc.zero hp l 0 (hnil l)]
  have hT : T * H * G = T := by rw [mul_assoc, hHG, mul_one]
  have hTH : IsWittGroupCharacter p (T * H) :=
    (CharacterFactors.chars p dep A).mul_mem h (prod_mem fun l _ => pow_mem (CharacterFactors.mem_chars.2 (hfac l)) _)
  have hiso : T * H ∈ CharacterFactors.Iso p dep (coeffSpanOfDegree p K T) :=
    (CharacterFactors.Iso p dep _).mul_mem (CharacterFactors.coeff_mem_coeffSpanOfDegree K T) (prod_mem fun l _ => pow_mem (fac_mem_iso hp (hmem l)) _)
  have hlin : ∀ v, (T * H).coeff (Finsupp.single v 1) = 0 := fun v => by
    have := CharacterFactors.coeff_linear_mul v (T * H) G
    rw [hT, hG1, hTH.zero, mul_one, one_mul, hGlin] at this
    exact left_eq_add.1 (this.trans (add_comm _ _))
  obtain ⟨T', hT', e⟩ := hTH.exists_expand hp hlin
  refine ⟨ν, T', hmem, hnil, hT', fun I => ?_, by rw [e, hT]⟩
  rw [← coeff_expand_smul p (Fact.out : p.Prime).ne_zero, e, ← CharacterFactors.tw_smul]
  exact hiso _

theorem IsWittGroupCharacter.exists_gen {c : ℕ → ℕ} (hc : IsArtinHasseCoeff p c) (K : Type) [Field K] [CharP K p] {A : Type} [CommRing A]
    [Algebra K A] {T : O A dep} (h : IsWittGroupCharacter p T) (M : ℕ) (hM : ∀ I l, p ^ M ≤ tw p I l → T.coeff I = 0) :
    ∃ ν : ι → ℕ → A, (∀ l i, ν l i ∈ coeffSpanOfDegree p K T (Pi.single l (p ^ i))) ∧ (∀ l i, ν l i ^ p ^ dep l = 0) ∧
      T = ∏ l, ∏ i ∈ Finset.range M, fac p dep c l i (ν l i) := by
  have hp : (p : A) = 0 := CharacterFactors.natCast_eq_zero (CharP.cast_eq_zero K p) A
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  induction M generalizing T with
  | zero =>
    refine ⟨0, fun _ _ => zero_mem _, fun l _ => zero_pow (Nat.pow_pos hp0).ne', ?_⟩
    simp only [Finset.range_zero, Finset.prod_empty, Finset.prod_const_one]
    ext I
    rw [coeff_one]
    split_ifs with hI
    · exact hI ▸ h.zero
    · obtain ⟨l, hl⟩ := CharacterFactors.exists_tw_pos hp0 (Ne.symm hI)
      exact hM I l (by rwa [pow_zero])
  | succ M ih =>
    obtain ⟨ν₀, T', hmem, hnil, hT', hcoeff, e⟩ := h.exists_peel hc K hp
    have hle : ∀ w, coeffSpanOfDegree p K T' w ≤ coeffSpanOfDegree p K T (p • w) := fun w => Submodule.span_le.2 <| by
      rintro _ ⟨I, rfl, rfl⟩
      exact hcoeff I
    have hM' : ∀ I l, p ^ M ≤ tw p I l → T'.coeff I = 0 := fun I l hl => by
      have : coeffSpanOfDegree p K T (p • tw p I) ≤ ⊥ := Submodule.span_le.2 <| by
        rintro _ ⟨J, hJ, rfl⟩
        refine hM J l ?_
        rw [hJ, pow_succ', Pi.smul_apply, smul_eq_mul]
        exact Nat.mul_le_mul_left p hl
      exact this (hcoeff I)
    obtain ⟨ν, hν, hνnil, e'⟩ := ih hT' hM'
    refine ⟨fun l i => Nat.casesOn i (ν₀ l) (ν l), fun l i => ?_, fun l i => ?_, ?_⟩
    · cases i with
      | zero => exact hmem l
      | succ i =>
        have := hle _ (hν l i)
        rwa [← Pi.single_smul, smul_eq_mul, ← pow_succ'] at this
    · cases i with
      | zero => exact hnil l
      | succ i => exact hνnil l i
    · rw [e, e', map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [Finset.prod_range_succ', map_prod, Finset.prod_congr rfl fun i _ => expand_fac hp l i (ν l i)]
      rfl

variable (p dep) in
def ePt (c : ℕ → ℕ) (K : Type) [CommRing K] (z : ι → ℤ) : O K dep :=
  ∏ β : Var dep, truncArtinHassePairing c (dep β.1.1) (auxiliaryPoint p (O K dep) z β.1.1) (X β)

end AbcFoundations.WittJets.WittPolynomials
