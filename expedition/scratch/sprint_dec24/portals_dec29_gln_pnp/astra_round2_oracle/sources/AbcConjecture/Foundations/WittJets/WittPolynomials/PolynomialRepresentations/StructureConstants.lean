module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Filtrations

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.PolyRep
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {A : Type} [CommRing A]

variable (p) in
def sc (I J L : Mon dep) : ℤ := (D p ℤ J (monomial L 1)).coeff I

theorem coeff_D_monomial (I J L : Mon dep) : (D p A J (monomial L 1)).coeff I = (sc p I J L : A) := by
  have h := D_map (p := p) (Int.castRingHom A) J (monomial L (1 : ℤ))
  rw [map_monomial, map_one] at h
  rw [h, coeff_map]
  rfl

theorem tw_of_sc [DecidableEq ι] {I J L : Mon dep} (h : sc p I J L ≠ 0) : tw p L = tw p I + tw p J := by
  obtain ⟨b, hb, hw⟩ := tw_D (p := p) (mem_support_iff.mpr h)
  have : b = L := by simpa [support_monomial] using hb
  rwa [this] at hw

theorem sc_comm (I J L : Mon dep) : sc p I J L = sc p J I L := by
  unfold sc
  rw [← constantCoeff_D (p := p) I, ← constantCoeff_D (p := p) J, ← Module.End.mul_apply, ← Module.End.mul_apply,
    (D_commute I J).eq]

theorem coeff_D (I J : Mon dep) (Q : O A dep) {s : Finset (Mon dep)} (hs : Q.support ⊆ s) :
    (D p A J Q).coeff I = ∑ L ∈ s, sc p I J L • Q.coeff L := by
  have hQ : Q = ∑ L ∈ s, Q.coeff L • monomial L (1 : A) := by
    conv_lhs => rw [Q.as_sum]
    rw [Finset.sum_subset hs fun L _ hL => by rw [notMem_support_iff.mp hL, map_zero]]
    exact Finset.sum_congr rfl fun L _ => by rw [smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [hQ]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [map_smul, coeff_smul, coeff_D_monomial, smul_eq_mul, zsmul_eq_mul, mul_comm]

section points
variable {S : Type} [CommRing S] [Algebra A S]

omit [Fact p.Prime] in
theorem ev_eq_sum (z : Pt p ι S) (Q : O A dep) {s : Finset (Mon dep)} (hs : Q.support ⊆ s) :
    ev A dep z Q = ∑ I ∈ s, Q.coeff I • ev A dep z (monomial I 1) := by
  conv_lhs => rw [Q.as_sum]
  rw [Finset.sum_subset hs fun L _ hL => by rw [notMem_support_iff.mp hL, map_zero], map_sum]
  exact Finset.sum_congr rfl fun L _ => by rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]

theorem ev_map_monomial {B : Type} [CommRing B] [Algebra B S] (y : Pt p ι A) (I : Mon dep) :
    ev B dep (Pt.map (algebraMap A S) y) (monomial I 1) = algebraMap A S (ev A dep y (monomial I 1)) := by
  simp [ev, aeval_monomial, Pt.map, map_finsuppProd]

theorem ev_zero_point (Q : O A dep) : ev A dep (0 : Pt p ι S) Q = algebraMap A S (constantCoeff Q) := by
  have h := map_ev (Algebra.ofId A S) (0 : Pt p ι A) Q
  have h0 : Pt.map (Algebra.ofId A S : A →+* S) (0 : Pt p ι A) = 0 := by
    funext l
    exact map_zero _
  rw [h0, ev_zero] at h
  exact h.symm

theorem D_eq_of_add {T : O A dep}
    (h : ∀ x y : Pt p ι (O (O A dep) dep), ev A dep (x + y) T = ev A dep x T * ev A dep y T) (I : Mon dep) :
    D p A I T = C (T.coeff I) * T := by
  have h1 : ev A dep (Pt.map (C : O A dep →+* O (O A dep) dep) (uni p dep A)) T = C T := by
    have := map_ev (IsScalarTower.toAlgHom A (O A dep) (O (O A dep) dep)) (uni p dep A) T
    rw [ev_uni] at this
    exact this.symm
  have h2 : ev A dep (uni p dep (O A dep)) T = MvPolynomial.map C T := by
    have : ev A dep (uni p dep (O A dep)) = mapAlgHom (Algebra.ofId A (O A dep)) := by
      refine algHom_ext fun v => ?_
      rw [ev_X]
      simp [uni, v.2]
      rfl
    rw [this]
    rfl
  rw [D_apply, cop, h, h1, h2, coeff_C_mul, coeff_map, mul_comm]

theorem add_of_D_eq {T : O A dep} (h : ∀ I, D p A I T = C (T.coeff I) * T) (x y : Pt p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  classical
  rw [taylor x y T (s := (cop p dep A T).support ∪ T.support) Finset.subset_union_left,
    ev_eq_sum y T (s := (cop p dep A T).support ∪ T.support) Finset.subset_union_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [h, ← smul_eq_C_mul, map_smul, smul_mul_assoc, mul_smul_comm]

end points

theorem mul_mem_span {K E : Type} [CommRing K] [Ring E] [Algebra K E] {s s' : Set E} {M : Submodule K E}
    (h : ∀ a ∈ s, ∀ b ∈ s', a * b ∈ M) {x y : E} (hx : x ∈ Submodule.span K s) (hy : y ∈ Submodule.span K s') :
    x * y ∈ M := by
  have := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at this
  refine Submodule.span_le.mpr ?_ this
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact h a ha b hb

theorem sum_sc_mem [DecidableEq ι] {K E : Type} [CommRing K] [AddCommGroup E] [Module K E] {M : Submodule K E}
    (I J : Mon dep) (s : Finset (Mon dep)) {t : Mon dep → E} (h : ∀ L, tw p L = tw p I + tw p J → t L ∈ M) :
    ∑ L ∈ s, sc p I J L • t L ∈ M := by
  refine M.sum_mem fun L _ => ?_
  by_cases h0 : sc p I J L = 0
  · rw [h0, zero_smul]
    exact M.zero_mem
  · exact zsmul_mem (h L (tw_of_sc h0)) _

end AbcFoundations.WittJets.WittPolynomials.PolyRep
