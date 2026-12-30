module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.CharacterFactorization
public import AbcConjecture.Foundations.WittJets.WittPolynomials.BlockLift.Pairing
public import AbcConjecture.Foundations.WittJets.WittPolynomials.BlockLift.Families

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.BlockLift
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {A : Type} [CommRing A]

def vr (l : ι) (k : ℕ) (h : k < dep l) : Var dep := ⟨(l, k), h⟩

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem coeff_uni (l : ι) {k : ℕ} (h : k < dep l) : (uni p dep A l).coeff k = X (vr l k h) := dite_eq_left h

omit [Fintype ι] [DecidableEq ι] in
theorem isCharacter_prod {α : Type} (s : Finset α) {T : α → O A dep} (h : ∀ i ∈ s, IsWittGroupCharacter p (T i)) :
    IsWittGroupCharacter p (∏ i ∈ s, T i) where
  zero := by
    rw [map_prod]
    exact Finset.prod_eq_one fun i hi => (h i hi).zero
  add S _ _ x y := by
    simp only [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi => (h i hi).add S x y

omit [Fact p.Prime] in
theorem truncArtinHassePairing_congr {n : ℕ} {ξ η : WittVector p A} (h : ∀ k < n, ξ.coeff k = η.coeff k) (ν : A) :
    truncArtinHassePairing c n ξ ν = truncArtinHassePairing c n η ν :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

omit [Fintype ι] [DecidableEq ι] in
theorem coeff_frob_uni (hp : (p : A) = 0) (l : ι) (i : ℕ) {k : ℕ} (hk : k < dep l) :
    (Pt.frob (fun _ => i) (uni p dep A) l).coeff k = X (vr l k hk) ^ p ^ i := by
  have hp' : (p : O A dep) = 0 := by rw [← map_natCast (C : A →+* O A dep), hp, map_zero]
  rw [Pt.frob, coeff_iterate_frobenius hp', coeff_uni l hk]

omit [Fintype ι] [DecidableEq ι] in
theorem map_fac {S : Type} [CommRing S] [Algebra A S] (φ : O A dep →ₐ[A] S) (l : ι) (i : ℕ) (ν : A) :
    φ (fac p dep c l i ν) = truncArtinHassePairing c (dep l)
      (WittVector.map (φ : O A dep →+* S) (Pt.frob (fun _ => i) (uni p dep A) l)) (algebraMap A S ν) := by
  have := map_truncArtinHassePairing c (dep l) (φ : O A dep →+* S) (Pt.frob (fun _ => i) (uni p dep A) l) (C ν)
  rw [RingHom.coe_coe, MvPolynomial.algHom_C] at this
  exact this

omit [Fintype ι] [DecidableEq ι] in
theorem ev_fac_int (hp : (p : A) = 0) (z : ι → ℤ) (l : ι) (i : ℕ) (ν : A) :
    ev A dep (auxiliaryPoint p A z) (fac p dep c l i ν) = truncArtinHassePairing c (dep l) (z l : WittVector p A) ν := by
  rw [map_fac]
  refine truncArtinHassePairing_congr (fun k hk => ?_) ν
  rw [WittVector.map_coeff, coeff_frob_uni hp l i hk, RingHom.coe_coe, map_pow, ev_X,
    ← coeff_iterate_frobenius hp]
  exact congrArg (·.coeff k) (iterate_frobenius_int (p := p) (S := A) (z l) i)

theorem coeff_kill {σ : Type} [DecidableEq σ] (v : σ) (e : ℕ) (Q : MvPolynomial σ A) :
    (aeval (fun u => if u = v then (Polynomial.X : Polynomial A) else 0) Q).coeff e =
      Q.coeff (Finsupp.single v e) := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' h h' => simp [h, h']
  | monomial a r =>
    rw [aeval_monomial, coeff_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
    by_cases ha : ∃ u, u ≠ v ∧ a u ≠ 0
    · obtain ⟨u, hu, hau⟩ := ha
      have hz : (a.prod fun i k => (if i = v then (Polynomial.X : Polynomial A) else 0) ^ k) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hau) (by simp [hu, hau])
      rw [hz, ite_eq_right, Polynomial.coeff_zero, mul_zero]
      rintro rfl
      exact hau (Finsupp.single_eq_of_ne hu)
    · have hs : a = Finsupp.single v (a v) := by
        ext u
        by_cases hu : u = v
        · simp [hu]
        · rw [Finsupp.single_eq_of_ne hu]
          by_contra h
          exact ha ⟨u, hu, h⟩
      rw [hs, Finsupp.prod_single_index (by simp), ite_eq_left rfl, Polynomial.coeff_X_pow]
      simp [(Finsupp.single_injective v).eq_iff, eq_comm]

omit [Fintype ι] in
theorem coeff_fac_lead (hc : IsArtinHasseCoeff p c) (hp : (p : A) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ) (ν : A) :
    (fac p dep c l i ν).coeff (Finsupp.single (vr l 0 hl) (p ^ i)) = ν := by
  rw [← coeff_kill, map_fac, truncArtinHassePairing_single hc.zero hl]
  · rw [WittVector.map_coeff, coeff_frob_uni hp l i hl, RingHom.coe_coe, map_pow (aeval _), aeval_X, ite_eq_left rfl,
      Polynomial.finsetSum_coeff, Finset.sum_eq_single 1]
    · simp [hc.one]
    · intro s _ hs
      have : p ^ i ≠ p ^ i * s := fun e => hs (Nat.eq_of_mul_eq_mul_left
        (Nat.pos_of_ne_zero (p_pow_ne_zero (p := p) i)) (e.symm.trans (mul_one _).symm))
      rw [Polynomial.algebraMap_eq, mul_pow, ← pow_mul, ← map_pow, ← map_pow, Polynomial.coeff_natCast_mul,
        Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ite_eq_right this, zero_mul, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.one_lt_pow hl.ne' (Fact.out : p.Prime).one_lt)) h
  · intro k hk
    rw [WittVector.map_coeff]
    by_cases hk' : k < dep l
    · have : vr l k hk' ≠ vr l 0 hl := fun e => hk (congrArg (·.1.2) e)
      rw [coeff_frob_uni hp l i hk', RingHom.coe_coe, map_pow, aeval_X, ite_eq_right this, zero_pow (p_pow_ne_zero i)]
    · have hp' : (p : O A dep) = 0 := by rw [← map_natCast (C : A →+* O A dep), hp, map_zero]
      have h0 : (uni p dep A l).coeff k = 0 := dite_eq_right hk'
      rw [Pt.frob, coeff_iterate_frobenius hp', h0, zero_pow (p_pow_ne_zero i), map_zero]

omit [Fact p.Prime] [Fintype ι] in
theorem tw_add (I J : Mon dep) : tw p (I + J) = tw p I + tw p J := funext fun _ => map_add _ _ _

omit [Fact p.Prime] [Fintype ι] in
theorem tw_zero : tw p (0 : Mon dep) = 0 := funext fun _ => map_zero _

omit [Fact p.Prime] [Fintype ι] in
theorem tw_single (v : Var dep) (e : ℕ) : tw p (Finsupp.single v e) = Pi.single v.1.1 (p ^ v.1.2 * e) := by
  funext l
  simp only [tw, Finsupp.weight_single, Pi.single_apply, smul_eq_mul, eq_comm (a := l)]
  split_ifs <;> simp [mul_comm]

omit [Fact p.Prime] [Fintype ι] in
theorem tw_single_zero {l : ι} (hl : 0 < dep l) (e : ℕ) : tw p (Finsupp.single (vr l 0 hl) e) = Pi.single l e := by
  simpa [vr] using tw_single (p := p) (vr l 0 hl) e

omit [Fintype ι] in
theorem tw_ne_zero {I : Mon dep} (hI : I ≠ 0) : tw p I ≠ 0 := by
  obtain ⟨v, hv⟩ := Finsupp.ne_iff.1 hI
  intro h
  rw [← Finsupp.single_add_erase v I, tw_add, tw_single] at h
  have := congrFun h v.1.1
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply, add_eq_zero, mul_eq_zero] at this
  exact this.1.elim (p_pow_ne_zero _) hv

section graded
variable {K W : Type} [CommRing K] [Algebra K A] [AddCommMonoid W] {F : Fam K A W} {R R' : (ι → ℕ) → W → Prop}

omit [Fact p.Prime] [Fintype ι] in
theorem addRel_tw (hR : AddRel R) : AddRel fun I : Mon dep => R (tw p I) :=
  ⟨by rw [tw_zero]; exact hR.zero, fun a b w w' h h' => by rw [tw_add]; exact hR.add _ _ _ _ h h'⟩

theorem graded_fac (hp : (p : A) = 0) (hR : AddRel R) {l : ι} {i : ℕ} {ν : A}
    (hν : ν ∈ F.G (R (Pi.single l (p ^ i)))) : F.Graded (fun I => R (tw p I)) (fac p dep c l i ν) := by
  intro I
  by_cases hI : (fac p dep c l i ν).coeff I = 0
  · rw [hI]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := coeff_fac c hp l i ν I hI
  have := F.natCast_mul_mem (F.pow_mem hR hν s) z
  rwa [← Pi.single_smul, smul_eq_mul, mul_comm s, ← hs, ← hz] at this

theorem coeff_fac_sub (hc : IsArtinHasseCoeff p c) (hp : (p : A) = 0) (hR : AddRel R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w')) {l l' : ι} (hl : 0 < dep l)
    (i : ℕ) {i' : ℕ} {ν : A} (hν : ν ∈ F.G (R (Pi.single l' (p ^ i')))) :
    (fac p dep c l' i' ν).coeff (Finsupp.single (vr l 0 hl) (p ^ i)) - (if l' = l ∧ i' = i then ν else 0) ∈
      F.G (R' (Pi.single l (p ^ i))) := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [coeff_fac_lead hc hp, sub_self]
    exact zero_mem _
  rw [sub_zero]
  by_cases hI : (fac p dep c l' i' ν).coeff (Finsupp.single (vr l 0 hl) (p ^ i)) = 0
  · rw [hI]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := coeff_fac c hp l' i' ν _ hI
  rw [tw_single_zero] at hs
  have hll : l' = l := by
    by_contra hne
    have := congrFun hs l
    rw [Pi.single_eq_same, Pi.single_eq_of_ne' hne] at this
    exact p_pow_ne_zero i this
  subst hll
  have hi : p ^ i = p ^ i' * s := by simpa using congrFun hs l'
  have hne : ∀ n : ℕ, n ≠ 0 → (Pi.single l' n : ι → ℕ) ≠ 0 := fun n hn e => hn (by simpa using congrFun e l')
  obtain _ | _ | s := s
  · exact absurd hi (p_pow_ne_zero i)
  · refine absurd ⟨rfl, ?_⟩ h
    exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le (by simpa using hi)).symm
  · rw [hz, hi, pow_succ, mul_add, mul_one, Pi.single_add]
    refine F.natCast_mul_mem (F.mul (fun w w' => hR' _ _ w w' (hne _ ?_) (hne _ (p_pow_ne_zero _))) ?_ hν) z
    · exact mul_ne_zero (p_pow_ne_zero _) s.succ_ne_zero
    · have := F.pow_mem hR hν (s + 1)
      rwa [← Pi.single_smul, smul_eq_mul, mul_comm] at this

theorem coeff_prod_fac_sub (hc : IsArtinHasseCoeff p c) (hp : (p : A) = 0) (hR : AddRel R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w')) {α : Type} (s : Finset α)
    {L : α → ι} {e : α → ℕ} {ν : α → A} (hν : ∀ a ∈ s, ν a ∈ F.G (R (Pi.single (L a) (p ^ e a))))
    (hn : ∀ a ∈ s, ν a ^ p ^ dep (L a) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ) :
    (∏ a ∈ s, fac p dep c (L a) (e a) (ν a)).coeff (Finsupp.single (vr l 0 hl) (p ^ i)) -
      ∑ a ∈ s, (if L a = l ∧ e a = i then ν a else 0) ∈ F.G (R' (Pi.single l (p ^ i))) := by
  have h1 := Fam.Graded.coeff_prod_sub (P' := fun I => R' (tw p I)) (addRel_tw hR)
    (fun I J w w' hI hJ h h' => by rw [tw_add]; exact hR' _ _ _ _ (tw_ne_zero hI) (tw_ne_zero hJ) h h') s
    (fun a ha => graded_fac (c := c) hp hR (hν a ha)) (fun a ha => (isCharacter_artinHasseFactor hc hp _ _ (hn a ha)).zero)
    (I := Finsupp.single (vr l 0 hl) (p ^ i)) (by simpa using p_pow_ne_zero (p := p) i)
  have h2 := Submodule.sum_mem _ fun a (ha : a ∈ s) => coeff_fac_sub hc hp hR hR' hl i (hν a ha)
  rw [tw_single_zero] at h1
  rw [Finset.sum_sub_distrib] at h2
  simpa using add_mem h1 h2
end graded

end AbcFoundations.WittJets.WittPolynomials.BlockLift
