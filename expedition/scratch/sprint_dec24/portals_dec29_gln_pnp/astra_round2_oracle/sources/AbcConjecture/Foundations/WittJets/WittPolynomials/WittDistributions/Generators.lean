module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.CharacterFactorization
public import AbcConjecture.Foundations.WittJets.WittPolynomials.WittDistributions.Annihilators

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.WittDistributions
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
  {A : Type} [CommRing A] [Algebra K A] {T : O A dep} {ν : ι → ℕ → A} {c : ℕ → ℕ}

variable (K dep) in
def gen (ν : ι → ℕ → A) : O K dep →ₐ[K] A := aeval fun β => ν β.1.1 (rev β).1.2

omit [Fintype ι] [DecidableEq ι] in
theorem gen_X (β : Var dep) : gen dep K ν (X β) = ν β.1.1 (rev β).1.2 := aeval_X _ _

omit [Fintype ι] in
theorem one_mem_coeffSpanOfDegree (h : IsWittGroupCharacter p T) : (1 : A) ∈ coeffSpanOfDegree p K T 0 :=
  Submodule.subset_span ⟨0, tw_zero, h.zero.symm⟩

theorem pow_mem_coeffSpanOfDegree (h : IsWittGroupCharacter p T) {x : A} {w : ι → ℕ} (hx : x ∈ coeffSpanOfDegree p K T w) (s : ℕ) :
    x ^ s ∈ coeffSpanOfDegree p K T (s • w) := by
  induction s with
  | zero => simpa using one_mem_coeffSpanOfDegree h
  | succ s ih => rw [pow_succ, succ_nsmul]; exact h.mul_mem K ih hx

theorem gen_monomial_mem (h : IsWittGroupCharacter p T) (hν : ∀ l i, ν l i ∈ coeffSpanOfDegree p K T (Pi.single l (p ^ i))) (a : Mon dep) :
    gen dep K ν (monomial a 1) ∈ coeffSpanOfDegree p K T (btw p a) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [btw_zero, monomial_zero', map_one, map_one]
    exact one_mem_coeffSpanOfDegree h
  | add a b ha hb =>
    rw [btw_add, ← one_mul (1 : K), ← monomial_mul_monomial, map_mul]
    exact h.mul_mem K ha hb
  | single v s =>
    rw [btw_single, ← X_pow_eq_monomial, map_pow, gen_X, mul_comm, ← smul_eq_mul, Pi.single_smul]
    exact pow_mem_coeffSpanOfDegree h (hν _ _) s

variable (p K dep ν) in
def hom (w : ι → ℕ) : Submodule K A := (restrictSupport K {a : Mon dep | btw p a = w}).map (gen dep K ν).toLinearMap

omit [Fact p.Prime] [Fintype ι] in
theorem gen_mem_hom (a : Mon dep) : gen dep K ν (monomial a 1) ∈ hom p dep K ν (btw p a) :=
  ⟨monomial a 1, (monomial_mem_restrictSupport K).2 (Or.inl rfl), rfl⟩

omit [Fact p.Prime] [Fintype ι] in
theorem one_mem_hom : (1 : A) ∈ hom p dep K ν 0 := by
  have := gen_mem_hom (p := p) (K := K) (ν := ν) (0 : Mon dep)
  rwa [btw_zero, monomial_zero', map_one, map_one] at this

omit [Fact p.Prime] [Fintype ι] in
theorem mul_mem_hom {w w' : ι → ℕ} {x y : A} (hx : x ∈ hom p dep K ν w) (hy : y ∈ hom p dep K ν w') :
    x * y ∈ hom p dep K ν (w + w') := by
  obtain ⟨Q, hQ, rfl⟩ := hx
  obtain ⟨R, hR, rfl⟩ := hy
  refine ⟨Q * R, fun a ha => ?_, map_mul (gen dep K ν) Q R⟩
  obtain ⟨b, hb, b', hb', rfl⟩ := support_mul_add ha
  rw [Set.mem_ofPred_eq, btw_add, show btw p b = w from hQ hb, show btw p b' = w' from hR hb']

omit [Fact p.Prime] [Fintype ι] in
theorem pow_mem_hom (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i s : ℕ) :
    ν l i ^ s ∈ hom p dep K ν (Pi.single l (p ^ i * s)) := by
  by_cases hi : i < dep l
  · have key : ∀ v : Var dep, ν v.1.1 v.1.2 ^ s ∈ hom p dep K ν (Pi.single v.1.1 (p ^ v.1.2 * s)) := fun v => by
      have := gen_mem_hom (p := p) (K := K) (ν := ν) (Finsupp.single (rev v) s)
      rwa [btw_single, ← X_pow_eq_monomial, map_pow, gen_X, rev_rev] at this
    exact key ⟨(l, i), hi⟩
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · simpa using one_mem_hom
    · rw [hν l i (not_lt.1 hi), zero_pow hs.ne']
      exact Submodule.zero_mem _

variable (p K ν) in
def Graded (P : O A dep) : Prop := ∀ I, P.coeff I ∈ hom p dep K ν (tw p I)

omit [Fact p.Prime] [Fintype ι] in
theorem graded_one : Graded p K ν (1 : O A dep) := by
  intro I
  rw [coeff_one]
  split_ifs with h
  · rw [← h, tw_zero]
    exact one_mem_hom
  · exact Submodule.zero_mem _

omit [Fact p.Prime] [Fintype ι] in
theorem Graded.mul {P R : O A dep} (hP : Graded p K ν P) (hR : Graded p K ν R) : Graded p K ν (P * R) := by
  intro I
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, tw_add]
  exact mul_mem_hom (hP _) (hR _)

theorem graded_fac (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i : ℕ) :
    Graded p K ν (fac p dep c l i (ν l i)) := by
  intro I
  by_cases hI : (fac p dep c l i (ν l i)).coeff I = 0
  · rw [hI]
    exact Submodule.zero_mem _
  · obtain ⟨s, z, hs, hz⟩ := coeff_fac c hp l i _ I hI
    rw [hs, hz, ← nsmul_eq_mul]
    exact nsmul_mem (pow_mem_hom hν l i s) z

theorem graded_prod (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (M : ℕ) :
    Graded p K ν (∏ l, ∏ i ∈ Finset.range M, fac p dep c l i (ν l i)) :=
  Finset.prod_induction _ _ (fun _ _ => Graded.mul) graded_one fun l _ =>
    Finset.prod_induction _ _ (fun _ _ => Graded.mul) graded_one fun i _ => graded_fac hp hν l i

theorem truncArtinHassePairing_apply_zero (hc : c 0 = 1) (n : ℕ) {S : Type} [CommRing S] (ξ : WittVector p S) : truncArtinHassePairing c n ξ 0 = 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine Finset.prod_eq_one fun k _ => ?_
  rw [zero_pow (pow_pos hp k).ne', mul_zero, Finset.sum_eq_single 0]
  · simp [hc]
  · intro i _ hi
    rw [zero_pow hi, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (pow_pos hp n)) h

omit [Fact p.Prime] in
theorem truncArtinHassePairing_eq_of_coeff_eq {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S} (h : ∀ k < n, ξ.coeff k = η.coeff k)
    (x : S) : truncArtinHassePairing c n ξ x = truncArtinHassePairing c n η x :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

theorem coeff_frob_iterate {S : Type} [CommRing S] [CharP S p] (i : ℕ) (ξ : WittVector p S) (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ).coeff k = ξ.coeff k ^ p ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

omit [Fintype ι] [DecidableEq ι] in
theorem ev_factor_integerPoint_eq_artinHasse [CharP A p] (z : ι → ℤ) (l : ι) (i : ℕ) (x : A) :
    ev A dep (auxiliaryPoint p A z) (fac p dep c l i x) = truncArtinHassePairing c (dep l) (auxiliaryPoint p A z l) x := by
  have hx : (ev A dep (auxiliaryPoint p A z) : O A dep →+* A) (C x) = x := (ev A dep (auxiliaryPoint p A z)).commutes x
  refine (map_truncArtinHassePairing c _ (ev A dep (auxiliaryPoint p A z) : O A dep →+* A) _ _).trans ?_
  rw [hx]
  refine truncArtinHassePairing_eq_of_coeff_eq (fun k hk => ?_) x
  have hz : (⇑(WittVector.frobenius (p := p) (R := A)))^[i] (auxiliaryPoint p A z l) = auxiliaryPoint p A z l :=
    Function.iterate_fixed (map_intCast _ _) i
  rw [WittVector.map_coeff, Pt.frob, coeff_frob_iterate, map_pow, ← hz, coeff_frob_iterate]
  congr 1
  rw [uni, WittVector.coeff_mk, dite_eq_left hk]
  exact ev_X _ _

omit [DecidableEq ι] in
theorem prod_var {R : Type} [CommMonoid R] (g : ι → ℕ → R) (hg : ∀ l i, dep l ≤ i → g l i = 1) {M : ℕ}
    (hM : ∀ l, dep l ≤ M) : ∏ β : Var dep, g β.1.1 (rev β).1.2 = ∏ l, ∏ i ∈ Finset.range M, g l i := by
  classical
  have h1 : ∏ β : Var dep, g β.1.1 (rev β).1.2 = ∏ β : Var dep, g β.1.1 β.1.2 :=
    Fintype.prod_equiv (Function.Involutive.toPerm rev rev_rev) _ _ fun _ => rfl
  rw [h1, ← Finset.prod_product', ← Finset.prod_image (s := Finset.univ) (g := fun β : Var dep => β.1)
    (f := fun v : ι × ℕ => g v.1 v.2) fun _ _ _ _ h => Subtype.ext h]
  refine Finset.prod_subset (fun v hv => ?_) fun v _ hv => hg _ _ (not_lt.1 fun h => hv ?_)
  · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hv
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (β.2.trans_le (hM _))⟩
  · exact Finset.mem_image.2 ⟨⟨v, h⟩, Finset.mem_univ _, rfl⟩

omit [DecidableEq ι] in
theorem gen_ePt [CharP K p] (hc : c 0 = 1) (hν : ∀ l i, dep l ≤ i → ν l i = 0) {M : ℕ} (hM : ∀ l, dep l ≤ M)
    (z : ι → ℤ) : gen dep K ν (ePt p dep c K z) =
      ev A dep (auxiliaryPoint p A z) (∏ l, ∏ i ∈ Finset.range M, fac p dep c l i (ν l i)) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  simp only [map_prod, ev_factor_integerPoint_eq_artinHasse]
  rw [← prod_var (fun l i => truncArtinHassePairing c (dep l) (auxiliaryPoint p A z l) (ν l i)) (fun l i hi => by rw [hν l i hi, truncArtinHassePairing_apply_zero hc]) hM,
    ePt, map_prod]
  refine Finset.prod_congr rfl fun β _ => (map_truncArtinHassePairing c _ (gen dep K ν : O K dep →+* A) _ _).trans ?_
  rw [RingHom.coe_coe, gen_X, ← Pt.map_integerPoint (gen dep K ν : O K dep →+* A)]
  rfl

omit [DecidableEq ι] in
theorem constantCoeff_ePt (hc : c 0 = 1) (z : ι → ℤ) : constantCoeff (ePt p dep c K z) = 1 := by
  rw [ePt, map_prod]
  exact Finset.prod_eq_one fun β _ => by rw [map_truncArtinHassePairing, constantCoeff_X, truncArtinHassePairing_apply_zero hc]

end AbcFoundations.WittJets.WittPolynomials.WittDistributions
