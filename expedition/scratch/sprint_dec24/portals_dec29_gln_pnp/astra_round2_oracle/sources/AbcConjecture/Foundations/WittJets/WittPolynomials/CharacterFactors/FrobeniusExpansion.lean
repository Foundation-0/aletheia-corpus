module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.PolynomialRepresentations

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.CharacterFactors
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

section frobenius
variable {S : Type} [CommRing S]

theorem coeff_frobenius (hp : (p : S) = 0) (x : WittVector p S) (k : ℕ) :
    (WittVector.frobenius x).coeff k = x.coeff k ^ p := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact Subsingleton.elim _ _
  · have : CharP S p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp
    exact WittVector.coeff_frobenius_charP p x k

theorem coeff_frobenius_iterate (hp : (p : S) = 0) (i : ℕ) (x : WittVector p S) (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] x).coeff k = x.coeff k ^ p ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', coeff_frobenius hp, ih, ← pow_mul, ← pow_succ]

theorem coeff_frob (hp : (p : S) = 0) (i : ι → ℕ) (z : Pt p ι S) (l : ι) (k : ℕ) :
    (Pt.frob i z l).coeff k = (z l).coeff k ^ p ^ i l :=
  coeff_frobenius_iterate hp _ _ _

theorem frob_add (i : ι → ℕ) (x y : Pt p ι S) : Pt.frob i (x + y) = Pt.frob i x + Pt.frob i y :=
  funext fun l => iterate_map_add WittVector.frobenius (i l) (x l) (y l)

omit [Fact p.Prime] in
theorem natCast_eq_zero {A : Type} [CommRing A] (hp : (p : A) = 0) (S : Type) [CommRing S] [Algebra A S] :
    (p : S) = 0 := by
  rw [← map_natCast (algebraMap A S), hp, map_zero]

end frobenius

variable {A : Type} [CommRing A]

omit [Fact p.Prime] in
theorem coeff_uni (v : Var dep) : (uni p dep A v.1.1).coeff v.1.2 = X v := by
  simp only [uni, WittVector.coeff_mk, dite_eq_left v.2]
  rfl

theorem ev_frob (hp : (p : A) = 0) {S : Type} [CommRing S] [Algebra A S] (z : Pt p ι S) (Q : O A dep) :
    ev A dep (Pt.frob (fun _ => 1) z) Q = ev A dep z (expand p Q) := by
  have : ev A dep (Pt.frob (fun _ => 1) z) = (ev A dep z).comp (expand p) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [ev_X, coeff_frob (natCast_eq_zero hp S), AlgHom.comp_apply, expand_X, map_pow, ev_X, pow_one]
  rw [this, AlgHom.comp_apply]

variable (p dep A) in
def uni₂ (b : Bool) : Pt p ι (MvPolynomial (Bool × Var dep) A) :=
  Pt.map ((rename (Prod.mk b) : O A dep →ₐ[A] _) : O A dep →+* MvPolynomial (Bool × Var dep) A) (uni p dep A)

theorem map_expand_uni₂ (hp : (p : A) = 0) (b : Bool) :
    Pt.map ((expand p (σ := Bool × Var dep) (R := A) :) : _ →+* _) (uni₂ p dep A b) =
      Pt.frob (fun _ => 1) (uni₂ p dep A b) := by
  funext l
  ext1 k
  rw [coeff_frob (natCast_eq_zero hp _)]
  simp only [Pt.map, uni₂, WittVector.map_coeff, uni, WittVector.coeff_mk]
  split_ifs with h
  · have e : rename (Prod.mk b) (X ⟨(l, k), h⟩ : O A dep) = X (b, (⟨(l, k), h⟩ : Var dep)) := rename_X _ _
    simp only [RingHom.coe_coe, e, pow_one]
    exact expand_X p _
  · simp [(Fact.out : p.Prime).ne_zero]

theorem add_of_uni₂ {T : O A dep}
    (h : ev A dep (uni₂ p dep A false + uni₂ p dep A true) T =
      ev A dep (uni₂ p dep A false) T * ev A dep (uni₂ p dep A true) T)
    (S : Type) [CommRing S] [Algebra A S] (x y : Pt p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  let ψ : MvPolynomial (Bool × Var dep) A →ₐ[A] S :=
    aeval fun q => ((bif q.1 then y else x) q.2.1.1).coeff q.2.1.2
  have hψ : ∀ b l, WittVector.truncate (dep l) (Pt.map (ψ : _ →+* S) (uni₂ p dep A b) l) =
      WittVector.truncate (dep l) ((bif b then y else x) l) := fun b l => by
    ext k
    have hk : (uni p dep A l).coeff k = X ⟨(l, k), k.2⟩ := coeff_uni ⟨(l, k), k.2⟩
    simp only [WittVector.coeff_truncate, Pt.map, uni₂, WittVector.map_coeff, hk, RingHom.coe_coe]
    exact (congrArg ψ (rename_X _ _)).trans (aeval_X _ _)
  have hx := ev_congr (K := A) (hψ false)
  have hy := ev_congr (K := A) (hψ true)
  have hxy : ev A dep (Pt.map (ψ : _ →+* S) (uni₂ p dep A false) +
      Pt.map (ψ : _ →+* S) (uni₂ p dep A true)) = ev A dep (x + y) :=
    ev_congr fun l => by simp only [Pi.add_apply, map_add, hψ, Bool.cond_true, Bool.cond_false]
  have := congrArg ψ h
  rw [map_mul, map_ev, map_ev, map_ev, Pt.map_add, hx, hy, hxy] at this
  exact this

theorem exists_expand_of_pderiv {σ : Type} (hp : (p : A) = 0) {T : MvPolynomial σ A} (h : ∀ v, pderiv v T = 0) :
    ∃ T', expand p T' = T := by
  classical
  have hd : ∀ a ∈ T.support, ∀ v, p ∣ a v := fun a ha v => by
    by_contra hv
    have hv0 : a v ≠ 0 := fun h0 => hv (h0 ▸ dvd_zero p)
    have e : a - Finsupp.single v 1 + Finsupp.single v 1 = a :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hv0))
    have e' : (((a - Finsupp.single v 1 : σ →₀ ℕ) v : ℕ) : A) + 1 = (a v : A) := by
      have := congrArg (fun f : σ →₀ ℕ => ((f v : ℕ) : A)) e
      simpa using this
    have h0 := coeff_pderiv (i := v) T (a - Finsupp.single v 1)
    rw [h v, e, e'] at h0
    have hu : IsUnit (a v : A) := by
      have : IsCoprime (p : A) (a v : A) := (((Fact.out : p.Prime).coprime_iff_not_dvd).2 hv).cast
      rwa [hp, isCoprime_zero_left] at this
    exact mem_support_iff.1 ha (hu.mul_left_eq_zero.1 h0.symm)
  refine ⟨∑ a ∈ T.support, monomial (a.mapRange (· / p) (Nat.zero_div p)) (T.coeff a), ?_⟩
  rw [map_sum]
  conv_rhs => rw [T.as_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [expand_monomial]
  congr 2
  ext v
  simp [Nat.mul_div_cancel' (hd a ha v)]

theorem isCharacter_of_expand (hp : (p : A) = 0) {T : O A dep} (h : IsWittGroupCharacter p (expand p T)) : IsWittGroupCharacter p T where
  zero := by
    have := h.zero
    rwa [constantCoeff_eq, coeff_expand_zero p (Fact.out : p.Prime).ne_zero] at this
  add := add_of_uni₂ <| expand_injective (Fact.out : p.Prime).pos <| by
    rw [map_mul, map_ev, map_ev, map_ev, Pt.map_add, map_expand_uni₂ hp, map_expand_uni₂ hp, ← frob_add,
      ev_frob hp, ev_frob hp, ev_frob hp, h.add]

theorem exists_expand [Fintype ι] [DecidableEq ι] (hp : (p : A) = 0) {T : O A dep}
    (h : IsWittGroupCharacter p T) (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) :
    ∃ T' : O A dep, IsWittGroupCharacter p T' ∧ expand p T' = T := by
  have hd : ∀ v : Var dep, pderiv v T = 0 := fun v =>
    pderiv_eq_zero (p := p) (fun u _ => by rw [h.D_eq, h1, map_zero, zero_mul]) v rfl
  obtain ⟨T', rfl⟩ := exists_expand_of_pderiv hp hd
  exact ⟨T', isCharacter_of_expand hp h, rfl⟩

end AbcFoundations.WittJets.WittPolynomials.CharacterFactors
