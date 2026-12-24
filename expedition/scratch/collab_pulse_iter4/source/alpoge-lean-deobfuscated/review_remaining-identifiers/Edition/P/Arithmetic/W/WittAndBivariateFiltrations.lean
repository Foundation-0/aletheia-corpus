/- Reading edition
Constructs bigraded filtrations on length-two truncated Witt vectors and on bivariate
polynomials, showing bounded polynomials, derivatives, remainders modulo monic polynomials
and Teichmüller lifts land in the expected filtration levels.
-/

module
public import P.Arithmetic.W.WittBivariateEvaluationCoordinates
public import P.Arithmetic.W.WeightedFiltrationMonicDivision

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration
open Polynomial WittTwo
open scoped Polynomial.Bivariate
namespace RingBifiltration
variable {T : Type} [CommRing T] (Φ : RingBifiltration T)

private theorem floorMismatchSet_mem {p : ℕ} {a : ℤ} {s t : T} (hs : s ∈ Φ.F a 0) (ht : t ∈ Φ.F a 0) :
    signedWittAddCorrection p s t ∈ Φ.F (p * a) 0 := by
  refine neg_mem (AddSubgroup.sum_mem _ fun i hi => ?_)
  rw [Finset.mem_Ioo] at hi
  have h := Φ.mul_mem (Φ.mul_mem (Φ.pow_mem_scaled_span hs i) (Φ.pow_mem_scaled_span ht (p - i))) (Φ.natCast_mem2 (p.choose i / p))
  convert h using 2
  rw [Nat.cast_sub hi.2.le]; ring

def Estimates7 (p : ℕ) [Fact p.Prime] [CharP T p] : RingBifiltration (WittTwo p T) where
  F a _ :=
    { carrier := {u | firstCoeff u ∈ Φ.F a 0 ∧ secondCoeff u ∈ Φ.F (p * a) 1}
      add_mem' := fun {u v} hu hWitness => by
        refine ⟨by simpa using add_mem hu.1 hWitness.1, ?_⟩
        rw [secondCoeff_add]
        exact add_mem (add_mem hu.2 hWitness.2) (Φ.mono le_rfl zero_le_one (Φ.floorMismatchSet_mem hu.1 hWitness.1))
      zero_mem' := ⟨by simp, by simp⟩
      neg_mem' := fun {u} hu => by
        refine ⟨by simpa using neg_mem hu.1, ?_⟩
        rw [secondCoeff_neg]
        exact sub_mem (neg_mem hu.2) (Φ.mono le_rfl zero_le_one (Φ.floorMismatchSet_mem hu.1 (neg_mem hu.1))) }
  mono := fun {a a' b b'} ha _ u hu =>
    ⟨Φ.mono ha le_rfl hu.1, Φ.mono (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg p)) le_rfl hu.2⟩
  eq_zero_of_neg := fun {a b u} ha hu => by
    have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    refine ext_coeffs ?_ ?_
    · simpa using Φ.eq_zero_of_neg ha hu.1
    · simpa using Φ.eq_zero_of_neg (mul_neg_of_pos_of_neg hp ha) hu.2
  one_mem := ⟨by simpa using Φ.one_mem, by simp⟩
  mul_mem := fun {a a' b b' u v} hu hWitness => by
    refine ⟨by simpa using Φ.mul_mem hu.1 hWitness.1, ?_⟩
    rw [secondCoeff_mul_charP]
    have h1 := Φ.mul_mem (Φ.pow_mem_scaled_span hu.1 p) hWitness.2
    have h2 := Φ.mul_mem (Φ.pow_mem_scaled_span hWitness.1 p) hu.2
    refine add_mem ?_ ?_
    · convert h1 using 2; ring
    · convert h2 using 2; ring

private theorem eval_mem_of_mem_weightedPolynomial {w : ℕ} {a : ℤ} {b : ℕ} {f : T[X]} (hf : f ∈ (Φ.Estimates6 w).F a b) {x : T}
    (hx : x ∈ Φ.F w 0) :
    f.eval x ∈ Φ.F a b := by
  rw [eval_eq_sum_range]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  have h1 := Φ.mul_mem (hf i) (Φ.pow_mem_scaled_span hx i)
  convert h1 using 2
  ring

def bivariateFiltration (d : ℕ) : RingBifiltration T[X][Y] := (Φ.Estimates6 d).Estimates6 (d * (d + 1))

def isBoundedBivariate (d : ℕ) (Q : T[X][Y]) : Prop :=
  Q.natDegree ≤ d ∧ ∀ j, (Q.coeff j).natDegree ≤ d ∧ ∀ i, (Q.coeff j).coeff i ∈ Φ.F d 0

variable {Φ} {d : ℕ}

theorem isBoundedBivariate.mono {d' : ℕ} {Q : T[X][Y]} (h : Φ.isBoundedBivariate d Q) (hd : d ≤ d') : Φ.isBoundedBivariate d' Q :=
  ⟨h.1.trans hd, fun j => ⟨(h.2 j).1.trans hd, fun i => Φ.mono (by exact_mod_cast hd) le_rfl ((h.2 j).2 i)⟩⟩

theorem isBoundedBivariate_C {q : T[X]} (hq : q.natDegree ≤ d) (h : ∀ i, q.coeff i ∈ Φ.F d 0) : Φ.isBoundedBivariate d (C q) := by
  refine ⟨by simp, fun j => ?_⟩
  rcases eq_or_ne j 0 with rfl | hj
  · simpa using ⟨hq, h⟩
  · simp [coeff_C, hj]

private theorem isBoundedBivariate.coeff_mem_weightedPolynomial {Q : T[X][Y]} (h : Φ.isBoundedBivariate d Q) (j : ℕ) :
    Q.coeff j ∈ (Φ.Estimates6 d).F (d * (d + 1)) 0 := by
  have h1 := Φ.mem_of_degree_and_coeff_bounds d (h.2 j).1 (h.2 j).2
  convert h1 using 2
  ring

theorem isBoundedBivariate.mem_bivariateFiltration {Q : T[X][Y]} (h : Φ.isBoundedBivariate d Q) : Q ∈ (Φ.bivariateFiltration d).F (d * (d + 1) ^ 2) 0 := by
  have h1 := (Φ.Estimates6 d).mem_of_degree_and_coeff_bounds (d * (d + 1)) h.1 h.coeff_mem_weightedPolynomial
  refine (Φ.bivariateFiltration d).mem_of_le3 h1 (le_of_eq ?_) le_rfl
  push_cast
  ring

theorem derivative_mem_bivariateFiltration {a : ℤ} {b : ℕ} {Q : T[X][Y]} (h : Q ∈ (Φ.bivariateFiltration d).F a b) :
    derivative Q ∈ (Φ.bivariateFiltration d).F a b := by
  have h1 := (Φ.Estimates6 d).derivative_mem_weightedPolynomial h
  have h0 : (0 : ℤ) ≤ ((d * (d + 1) : ℕ) : ℤ) := by positivity
  exact (Φ.bivariateFiltration d).mem_of_le3 h1 (by omega) le_rfl

theorem isBoundedBivariate.modByMonic_mem_bivariateFiltration {G : T[X][Y]} (hG : Φ.isBoundedBivariate d G) (hm : G.Monic) {a : ℤ} {b : ℕ}
    {Q : T[X][Y]} (h : Q ∈ (Φ.bivariateFiltration d).F a b) : Q %ₘ G ∈ (Φ.bivariateFiltration d).F a b :=
  (Φ.Estimates6 d).modByMonic_mem_filtration hm
    ((Φ.Estimates6 d).monic_mem_of_lower_coeff_bounds (d * (d + 1)) hm fun i _ => hG.coeff_mem_weightedPolynomial i) h

variable {p : ℕ} [Fact p.Prime] [CharP T p]

theorem mem_wittFiltration_iff {a : ℤ} {b : ℕ} {u : WittTwo p T} :
    u ∈ (Φ.Estimates7 p).F a b ↔ firstCoeff u ∈ Φ.F a 0 ∧ secondCoeff u ∈ Φ.F (p * a) 1 := Iff.rfl

theorem teichmuller_mem_wittFiltration {a : ℤ} {b : ℕ} {c : T} (hc : c ∈ Φ.F a 0) : teichmuller2 c ∈ (Φ.Estimates7 p).F a b :=
  ⟨by simpa using hc, by simp⟩

theorem isBoundedBivariate.reduceCoeffs2 {Q : (WittTwo p T)[X][Y]} (h : (Φ.Estimates7 p).isBoundedBivariate d Q) : Φ.isBoundedBivariate d (reduceCoeffs2 Q) := by
  refine ⟨(natDegree_map_le).trans h.1, fun j => ?_⟩
  rw [ArithmeticCore.FrobeniusProjectiveFiltration.reduceCoeffs2, coeff_map, coe_mapRingHom]
  exact ⟨(natDegree_map_le).trans (h.2 j).1, fun i => by rw [coeff_map]; exact ((h.2 j).2 i).1⟩

theorem secondCoeff_mem_filtration {a : ℤ} {Q : (WittTwo p T)[X][Y]} (h : Q ∈ ((Φ.Estimates7 p).bivariateFiltration d).F a 0) :
    secondCoordPolynomial Q ∈ (Φ.bivariateFiltration d).F (p * a) 1 := by
  set Ψ := (Φ.bivariateFiltration d).Estimates7 p
  have hMemZero : ∀ {a' : ℤ} {u : WittTwo p T}, u ∈ (Φ.Estimates7 p).F a' 0 →
      mapLattice ((C : T[X] →+* T[X][Y]).comp C) u ∈ Ψ.F a' 0 := fun hu =>
    ⟨by rw [firstCoeff_map]; exact (Φ.Estimates6 d).C_mem_weightedPolynomial _ (Φ.C_mem_weightedPolynomial d hu.1),
      by rw [secondCoeff_map]; exact (Φ.Estimates6 d).C_mem_weightedPolynomial _ (Φ.C_mem_weightedPolynomial d hu.2)⟩
  have hQ : mapWittCoeffs ((C : T[X] →+* T[X][Y]).comp C) Q ∈ ((Ψ.Estimates6 d).Estimates6 (d * (d + 1))).F a 0 := by
    intro j i
    rw [mapWittCoeffs, coeff_map, coe_mapRingHom, coeff_map]
    exact hMemZero (h j i)
  have hx : (teichmuller2 (C X) : WittTwo p T[X][Y]) ∈ Ψ.F d 0 :=
    (Φ.bivariateFiltration d).teichmuller_mem_wittFiltration ((Φ.Estimates6 d).C_mem_weightedPolynomial _ (Φ.X_mem_weightedPolynomial d))
  have hy : (teichmuller2 Y : WittTwo p T[X][Y]) ∈ Ψ.F (d * (d + 1) : ℕ) 0 :=
    (Φ.bivariateFiltration d).teichmuller_mem_wittFiltration ((Φ.Estimates6 d).X_mem_weightedPolynomial _)
  exact (Ψ.eval_mem_of_mem_weightedPolynomial ((Ψ.Estimates6 d).eval_mem_of_mem_weightedPolynomial hQ (Ψ.C_mem_weightedPolynomial d hy)) hx).2

end RingBifiltration
end ArithmeticCore.FrobeniusProjectiveFiltration
