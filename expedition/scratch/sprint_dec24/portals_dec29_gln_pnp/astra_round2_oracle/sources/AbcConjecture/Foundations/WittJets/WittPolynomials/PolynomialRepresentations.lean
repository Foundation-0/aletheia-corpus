module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Filtrations
public import AbcConjecture.Foundations.WittJets.WittPolynomials.DistributionDefs
import AbcConjecture.Foundations.WittJets.WittPolynomials.PolynomialRepresentations.VerschiebungTranslation
import AbcConjecture.Foundations.WittJets.WittPolynomials.PolynomialRepresentations.Coefficients

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p) in
structure IsWittGroupCharacter {A : Type} [CommRing A] (T : O A dep) : Prop where
  zero : constantCoeff T = 1
  add : ∀ (S : Type) [CommRing S] [Algebra A S] (x y : Pt p ι S), ev A dep (x + y) T = ev A dep x T * ev A dep y T

variable (p) in
def coeffSpanOfDegree (K : Type) [CommRing K] {A : Type} [CommRing A] [Algebra K A] (T : O A dep) (w : ι → ℕ) : Submodule K A :=
  Submodule.span K {x | ∃ I, tw p I = w ∧ x = T.coeff I}

section comm
variable {A : Type} [CommRing A] {T : O A dep}

theorem IsWittGroupCharacter.D_eq (h : IsWittGroupCharacter p T) (I : Mon dep) : D p A I T = C (T.coeff I) * T := by
  exact PolyRep.D_eq_of_add (h.add _) I

theorem IsWittGroupCharacter.mul_mem (K : Type) [CommRing K] [Algebra K A] (h : IsWittGroupCharacter p T) {w w' : ι → ℕ} {x y : A}
    (hx : x ∈ coeffSpanOfDegree p K T w) (hy : y ∈ coeffSpanOfDegree p K T w') : x * y ∈ coeffSpanOfDegree p K T (w + w') := by
  refine PolyRep.mul_mem_span ?_ hx hy
  rintro _ ⟨I, rfl, rfl⟩ _ ⟨J, rfl, rfl⟩
  have hc := PolyRep.coeff_D (p := p) I J T (Finset.Subset.refl _)
  rw [h.D_eq, coeff_C_mul, mul_comm] at hc
  rw [hc]
  exact PolyRep.sum_sc_mem I J _ fun L hL => Submodule.subset_span ⟨L, hL, rfl⟩

theorem IsWittGroupCharacter.coeff_pow (hp : (p : A) = 0) (h : IsWittGroupCharacter p T) (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    T.coeff (Finsupp.single ⟨(l, i), by dsimp only; omega⟩ s) ^ p = T.coeff (Finsupp.single ⟨(l, i + 1), hi⟩ s) := by
  nontriviality A
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  have h1 := PolyRep.coeff_ev_verschiebungPoint_succ h.zero (h.add _) ⟨(l, i), Nat.lt_of_succ_lt hi⟩ s
  have h2 := congrArg (Polynomial.coeff · (s * p)) (PolyRep.ev_verschiebungPoint (p := p) ⟨(l, i + 1), hi⟩ p T)
  simp only [Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos] at h2
  exact h1.symm.trans (h2.trans (PolyRep.coeff_axis ⟨(l, i + 1), hi⟩ T s))

theorem IsWittGroupCharacter.coeff_pow_top (hp : (p : A) = 0) (h : IsWittGroupCharacter p T) (v : Var dep) (hv : v.1.2 + 1 = dep v.1.1) {s : ℕ}
    (hs : s ≠ 0) : T.coeff (Finsupp.single v s) ^ p = 0 := by
  nontriviality A
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  rw [← PolyRep.coeff_ev_verschiebungPoint_succ h.zero (h.add _), hv, PolyRep.ev_verschiebungPoint_top, Polynomial.algebraMap_apply,
    Polynomial.coeff_C_of_ne_zero (mul_ne_zero hs (Fact.out : p.Prime).ne_zero)]
end comm

variable {K : Type} [Field K] [Infinite K] {E : Type} [Ring E] [Algebra K E] {t : Mon dep →₀ E}

theorem IsRep.commute (h : IsRep p K t) (I J : Mon dep) : Commute (t I) (t J) := by
  rw [Commute, SemiconjBy, PolyRep.mul_eq_sum h, PolyRep.mul_eq_sum h]
  exact Finset.sum_congr rfl fun L _ => by rw [PolyRep.sc_comm]

theorem IsRep.mul_mem (h : IsRep p K t) {S S' S'' : (ι → ℕ) → Prop} (hS : ∀ w w', S w → S' w' → S'' (w + w'))
    {x y : E} (hx : x ∈ piece p K t S) (hy : y ∈ piece p K t S') : x * y ∈ piece p K t S'' := by
  refine PolyRep.mul_mem_span ?_ hx hy
  rintro _ ⟨I, hI, rfl⟩ _ ⟨J, hJ, rfl⟩
  rw [PolyRep.mul_eq_sum h]
  exact PolyRep.sum_sc_mem I J _ fun L hL => Submodule.subset_span ⟨L, hL ▸ hS _ _ hI hJ, rfl⟩

theorem IsRep.exists_comm (h : IsRep p K t) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (f : A →ₐ[K] E)
    (T : O A dep), Function.Injective f ∧ IsWittGroupCharacter p T ∧ (∀ I, f (T.coeff I) = t I) ∧
      ∀ y : Pt p ι K, f (ev A dep (Pt.map (algebraMap K A) y) T) = val t y := by
  have hcomm : IsMulCommutative (Algebra.adjoin K (Set.range t)) := by
    refine Algebra.isMulCommutative_adjoin K ?_
    rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩ _
    exact h.commute I J
  let A : Type := Algebra.adjoin K (Set.range t)
  let _ : CommRing A := { (inferInstance : Ring A) with mul_comm := hcomm.is_comm.comm }
  let f : A →ₐ[K] E := (Algebra.adjoin K (Set.range t)).val
  have hf : Function.Injective f := Subtype.val_injective
  obtain ⟨T, hs, hT⟩ := PolyRep.exists_lift t (f : A →+* E) hf fun I => ⟨⟨t I, Algebra.subset_adjoin ⟨I, rfl⟩⟩, rfl⟩
  replace hT : ∀ I, f (T.coeff I) = t I := hT
  refine ⟨A, inferInstance, inferInstance, f, T, hf, ⟨hf ?_, fun S _ _ => PolyRep.add_of_D_eq fun J => ?_⟩, hT, fun y => ?_⟩
  · rw [constantCoeff_eq, hT, h.zero, map_one]
  · refine MvPolynomial.ext _ _ fun I => hf ?_
    rw [PolyRep.coeff_D I J T hs, coeff_C_mul, mul_comm, map_mul, hT, hT, PolyRep.mul_eq_sum h, map_sum]
    exact Finset.sum_congr rfl fun L _ => by rw [map_zsmul, hT]
  · rw [PolyRep.ev_eq_sum _ T hs, map_sum, val, Finsupp.sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [PolyRep.ev_map_monomial, smul_eq_mul, mul_comm, map_mul, hT, AlgHom.commutes, Algebra.smul_def]

theorem exists_regular (N : ℝ) : ∃ t : Mon dep →₀ Module.End K (PolynomialsDegreeLT p dep K N), IsRep p K t ∧
    (∀ I Q, (t I Q : O K dep) = D p K I Q) ∧ ∀ (y : Pt p ι K) Q, (val t y Q : O K dep) = tr dep K y Q := by
  exact ⟨PolyRep.reg p dep K N, PolyRep.isRep_reg N, PolyRep.reg_apply, PolyRep.val_reg⟩

theorem D_single_pow [CharP K p] (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    D p K (Finsupp.single (⟨(l, i), by dsimp only; omega⟩ : Var dep) s) ^ p =
      D p K (Finsupp.single (⟨(l, i + 1), hi⟩ : Var dep) s) := by
  refine LinearMap.ext fun Q => ?_
  obtain ⟨N, hN⟩ := PolyRep.exists_mem_truncatedPoly (p := p) Q
  obtain ⟨A, _, _, f, T, -, hT, hf, -⟩ := (PolyRep.isRep_reg (p := p) (dep := dep) (K := K) N).exists_comm
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hpow := congrArg f (hT.coeff_pow hp l i s hi)
  rw [map_pow, hf, hf] at hpow
  exact (PolyRep.reg_pow_apply _ p ⟨Q, hN⟩).symm.trans (by rw [hpow, PolyRep.reg_apply])

theorem D_pow_mem (I : Mon dep) (k : ℕ) :
    D p K I ^ k ∈ Submodule.span K {x | ∃ J : Mon dep, tw p J = k • tw p I ∧ x = D p K J} := by
  induction k with
  | zero => exact Submodule.subset_span ⟨0, by funext l; simp [tw], by rw [pow_zero, D_zero]⟩
  | succ k ih =>
    rw [pow_succ]
    refine PolyRep.mul_mem_span (s' := {D p K I}) ?_ ih (Submodule.subset_span rfl)
    rintro _ ⟨J, hJ, rfl⟩ _ rfl
    rw [D_comp]
    refine Submodule.sum_mem _ fun L hL => Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, ?_, rfl⟩)
    rw [succ_nsmul, ← hJ]
    simpa using hL

end AbcFoundations.WittJets.WittPolynomials
