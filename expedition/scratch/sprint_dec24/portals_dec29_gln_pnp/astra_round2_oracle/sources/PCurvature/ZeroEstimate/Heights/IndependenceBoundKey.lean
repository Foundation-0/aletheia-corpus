import PCurvature.ZeroEstimate.Heights.Specialisation
import PCurvature.ZeroEstimate.Poles.Main
import PCurvature.ZeroEstimate.Roots.Main
import PCurvature.ZeroEstimate.SpectralCurve.Main
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

namespace PCurvatureTheory.Zero.Heights
open Polynomial Filter Function
noncomputable section
variable {R B L κ K ι σ : Type} [CommRing R] [CommRing B] [CommRing L] [Field κ] [Field K] [Algebra κ K]
  [Fintype ι] [DecidableEq ι] [Fintype σ] {δ n m N M : ℕ}

variable (δ) in
def entries (A : Matrix ι ι R[X]) (i : ι × ι × Fin (δ + 1)) : R := (A i.1 i.2.1).coeff i.2.2

def side (q : R[X]) (A G : Matrix ι ι R[X]) (D : (Fin n → Fin m) → MvPolynomial (Fin n) R) (a b : Fin n → ι) : MvPolynomial (Fin n) R :=
  ∑ β, D β * ∏ i, aeval (MvPolynomial.X i : MvPolynomial (Fin n) R) ((nabla q A)^[β i] G (a i) (b i))

def combo (q : R[X]) (A : Matrix ι ι R[X]) (o : σ → Fin N × ι × ι → ℕ) (c : σ → R[X]) : R[X] := ∑ j, C (wronskian q A (o j)) * c j

section
variable (f : R →+* B) (q : R[X]) (A G : Matrix ι ι R[X])

omit [DecidableEq ι] in
theorem nabla_map (k : ℕ) : (nabla (q.map f) (A.map (map f)))^[k] (G.map (map f)) = ((nabla q A)^[k] G).map (map f) := by
  refine (Semiconj.iterate_right (f := fun G : Matrix ι ι R[X] => G.map (map f)) (fun G => Matrix.ext fun a b => ?_) k G).symm
  simp [nabla, Matrix.mul_apply, Polynomial.map_sum]

theorem wronskian_map (o : Fin N × ι × ι → ℕ) : wronskian (q.map f) (A.map (map f)) o = f (wronskian q A o) := by
  have (a b : ι) (j : ℕ) : Matrix.single a b (X ^ j : B[X]) = (Matrix.single a b (X ^ j)).map (map f) :=
    Matrix.ext fun _ _ => by simp [Matrix.single, apply_ite (Polynomial.map f)]
  rw [wronskian, wronskian, f.map_det]
  congr 1
  ext b b'
  simp only [this, nabla_map]
  simp [Matrix.trace]

omit [DecidableEq ι] in
theorem side_map (D : (Fin n → Fin m) → MvPolynomial (Fin n) R) (a b : Fin n → ι) :
    side (q.map f) (A.map (map f)) (G.map (map f)) (fun β => (D β).map f) a b = (side q A G D a b).map f := by
  have (i : Fin n) (P : R[X]) : aeval (MvPolynomial.X i : MvPolynomial (Fin n) B) (P.map f) = (aeval (MvPolynomial.X i : MvPolynomial (Fin n) R) P).map f := by
    induction P using Polynomial.induction_on' <;> simp_all
  simp [side, nabla_map, this]

theorem combo_map (o : σ → Fin N × ι × ι → ℕ) (c : σ → R[X]) :
    combo (q.map f) (A.map (map f)) o (fun j => (c j).map f) = (combo q A o c).map f := by
  simp [combo, wronskian_map, Polynomial.map_sum]

theorem det_map : (G.map (map f)).det = G.det.map f := ((mapRingHom f).map_det G).symm

omit [Fintype ι] [DecidableEq ι] in
theorem entries_map (i) : entries δ (A.map (map f)) i = f (entries δ A i) := coeff_map ..

end

structure Rooted (M : ℕ) (o : σ → Fin N × ι × ι → ℕ) (f : R →+* B) (q : R[X]) (D : (Fin n → Fin m) → MvPolynomial (Fin n) R)
    (c : ι × ι × Fin (δ + 1) → σ → R[X]) (A G : Matrix ι ι B[X]) : Prop where
  q_le : (q.map f).natDegree ≤ δ
  A_le : ∀ a b, (A a b).natDegree ≤ δ
  det_ne : G.det ≠ 0
  D_ne : ∃ β, (D β).map f ≠ 0
  side_eq : ∀ a b, side (q.map f) A G (fun β => (D β).map f) a b = 0
  combo_ne : ∀ i, combo (q.map f) A o (fun j => (c i j).map f) ≠ 0
  root : ∀ i, (combo (q.map f) A o fun j => (c i j).map f).IsRoot (entries δ A i ^ M)

section
variable {o : σ → Fin N × ι × ι → ℕ} {f : R →+* B} {ψ : B →+* L} {q : R[X]} {D : (Fin n → Fin m) → MvPolynomial (Fin n) R}
  {c : ι × ι × Fin (δ + 1) → σ → R[X]} {A G : Matrix ι ι B[X]}

theorem rooted_comp {A G : Matrix ι ι L[X]} :
    Rooted M o (ψ.comp f) q D c A G ↔ Rooted M o ψ (q.map f) (fun β => (D β).map f) (fun i j => (c i j).map f) A G := by
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ <;> refine ⟨?_, h₂, h₃, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Polynomial.map_map, MvPolynomial.map_map] at h₁ h₄ h₅ h₆ h₇ ⊢ <;> assumption

theorem Rooted.of_map (hψ : Injective ψ) (h : Rooted M o (ψ.comp f) q D c (A.map (map ψ)) (G.map (map ψ))) : Rooted M o f q D c A G := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := rooted_comp.1 h
  simp only [Matrix.map_apply, natDegree_map_eq_of_injective hψ, det_map, side_map, combo_map, entries_map, ← map_pow, isRoot_map_iff hψ,
    ne_eq, Polynomial.map_eq_zero_iff hψ, map_eq_zero_iff _ (MvPolynomial.map_injective ψ hψ)] at h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩

theorem Rooted.exists_map [IsDomain B] (h : Rooted M o f q D c A G) :
    ∃ b ≠ 0, ∀ (L : Type) [Field L] (ψ : B →+* L), ψ b ≠ 0 → Rooted M o (ψ.comp f) q D c (A.map (map ψ)) (G.map (map ψ)) := by
  obtain ⟨β, hβ⟩ := h.D_ne
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hβ
  refine ⟨_, mul_ne_zero (mul_ne_zero hd (leadingCoeff_ne_zero.2 h.det_ne))
    (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => leadingCoeff_ne_zero.2 (h.combo_ne i)), fun L _ ψ hb => ?_⟩
  rw [map_mul, map_mul, map_prod, mul_ne_zero_iff, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hb
  have ne {P : B[X]} (hP : ψ P.leadingCoeff ≠ 0) : P.map ψ ≠ 0 := fun e => hP (by rw [leadingCoeff, ← coeff_map, e, coeff_zero])
  refine rooted_comp.2 ⟨natDegree_map_le.trans h.q_le, fun a b => natDegree_map_le.trans (h.A_le a b), ?_,
    ⟨β, MvPolynomial.ne_zero_iff.2 ⟨d, ?_⟩⟩, fun a b => ?_, fun i => ?_, fun i => ?_⟩
  · rw [det_map]; exact ne hb.1.2
  · rw [MvPolynomial.coeff_map]; exact hb.1.1
  · rw [side_map, h.side_eq, map_zero]
  · rw [combo_map]; exact ne (hb.2 i (Finset.mem_univ i))
  · rw [combo_map, entries_map, ← map_pow]; exact (h.root i).map

end

theorem card_le_of_algebraic {z : σ → K} (hz : AlgebraicIndependent κ z) {s : Finset K}
    (h : ∀ j, IsAlgebraic (Algebra.adjoin κ (s : Set K)) (z j)) : Fintype.card σ ≤ s.card := by
  have H := (AlgebraicIndependent.matroid_indep_iff.2 hz.to_subtype_range).encard_le_eRk_of_subset
    (X := (AlgebraicIndependent.matroid κ K).closure s) (by rw [AlgebraicIndependent.matroid_closure_eq]; exact Set.range_subset_iff.2 h)
  rw [Matroid.eRk_closure_eq] at H
  simpa [hz.injective.encard_range] using H.trans (Matroid.eRk_le_encard ..)

variable (κ K ι δ M) in
def Key : Prop :=
  ∀ {n m N h : ℕ} {o : Fin h → Fin N × ι × ι → ℕ} {q} {D : (Fin n → Fin m) → MvPolynomial (Fin n) κ} {c : ι × ι × Fin (δ + 1) → _} {A G},
    Rooted M o (algebraMap κ K) q D c A G → ∀ J : Finset (ι × ι × Fin (δ + 1)), AlgebraicIndepOn κ (entries δ A) J → J.card < n

variable (ι δ) in
theorem key_of_char : ∃ M, ∀ (κ K : Type) [Field κ] [Field K] [Algebra κ K] [Infinite κ] [IsAlgClosed K], ¬CharZero κ → Key κ K ι δ M := by
  obtain ⟨C, hC⟩ := wronskian_mem ι δ
  obtain ⟨M, -, hM⟩ := isAlgebraic_of_roots (ι × ι × Fin (δ + 1)) C
  refine ⟨M, fun κ K _ _ _ _ _ hκ n m N _ o q D c A G h J hJ => ?_⟩
  obtain ⟨p, _, _⟩ := (CharP.exists' κ).resolve_left hκ
  have hE : Equation q A G n := ⟨m, D, by rintro rfl; simpa using h.D_ne, h.side_eq⟩
  obtain ⟨s, hs, l, e, he, hl⟩ := hE.exists_integral h.det_ne p
  let F := algebraicClosure (IntermediateField.adjoin κ (s : Set K)) K
  have H := hM F K (entries δ A) fun i => ⟨_, h.combo_ne i, h.root i, fun k O hO θ hθ ha => by
    have hO (x : K) (hx : IsAlgebraic (Algebra.adjoin κ (s : Set K)) x) : x ∈ O :=
      hO ⟨x, mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_adjoin_iff.2 hx)⟩
    have hκ (x : κ) : algebraMap κ K x ∈ O := hO _ (isAlgebraic_algebraMap (algebraMap κ (Algebra.adjoin κ (s : Set K)) x))
    have : Infinite (IsLocalRing.ResidueField O) := .of_injective _ ((IsLocalRing.residue O).comp ((algebraMap κ K).codRestrict O hκ)).injective
    simp only [combo, finsetSum_coeff, coeff_C_mul, coeff_map, Finset.mul_sum, ← mul_assoc]
    refine sum_mem fun j _ => mul_mem (hC K O _ A h.q_le h.A_le (by simp [hκ]) ⟨l, e, fun i k => hO _ (he i k), hl⟩ θ hθ (fun a b k => ?_) N _) (hκ _)
    by_cases hk : k < δ + 1
    · exact ha (a, b, ⟨k, hk⟩)
    · simp [coeff_eq_zero_of_natDegree_lt ((h.A_le a b).trans_lt (not_lt.1 hk))]⟩
  refine lt_of_le_of_lt ?_ hs
  simpa using card_le_of_algebraic hJ fun j => IntermediateField.isAlgebraic_adjoin_iff.1 ((H j).restrictScalars (IntermediateField.adjoin κ (s : Set K)))

theorem eventually_range (R : Type) [CommRing R] [Algebra R B] (t : Finset B) :
    ∀ᶠ s : Finset B in atTop, (t : Set B) ⊆ Set.range (algebraMap (Algebra.adjoin R (s : Set B)) B) :=
  (eventually_ge_atTop t).mono fun _ h x hx => ⟨⟨x, Algebra.subset_adjoin (h hx)⟩, rfl⟩

theorem exists_lift {f : R →+* B} {P : B[X]} (h : (P.coeffs : Set B) ⊆ Set.range f) : ∃ Q : R[X], Q.map f = P :=
  (lifts_iff_coeffs_subset_range P).2 h

variable (ι δ) in
theorem key : ∃ M, ∀ (κ K : Type) [Field κ] [Field K] [Algebra κ K], Key κ K ι δ M := by
  obtain ⟨M, hM⟩ := key_of_char ι δ
  refine ⟨M, fun κ K _ _ _ n m N _ o q D c A G h J hJ => ?_⟩
  obtain ⟨R, _, _, _, hR, hJ, q, D, c, h⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra R K), Algebra.FiniteType ℤ R ∧
      AlgebraicIndepOn R (entries δ A) J ∧ ∃ (q : _) (D : (Fin n → Fin m) → _) (c : ι × ι × Fin (δ + 1) → _), Rooted M o (algebraMap R K) q D c A G := by
    obtain ⟨s, hq, hD, hc⟩ := ((eventually_range ℤ q.coeffs).and <| (eventually_all.2 fun β => eventually_range ℤ (D β).coeffs).and <|
      eventually_all.2 fun i => eventually_all.2 fun j => eventually_range ℤ (c i j).coeffs).exists
    obtain ⟨q, rfl⟩ := exists_lift hq
    choose D' hD using fun β => MvPolynomial.mem_range_map_iff_coeffs_subset.2 (hD β)
    choose c' hc using fun i j => exists_lift (hc i j)
    refine ⟨Algebra.adjoin ℤ (s : Set κ), inferInstance, inferInstance, inferInstance, ?_,
      hJ.restrictScalars Subtype.val_injective, q, D', c', ?_⟩
    · convert Algebra.FiniteType.adjoin_of_finite (R := ℤ) s.finite_toSet
    · rw [IsScalarTower.algebraMap_eq _ κ K, rooted_comp]
      simpa only [hD, hc] using h
  obtain ⟨s, hs⟩ := (eventually_all.2 fun a => eventually_all.2 fun b =>
    (eventually_range R (A a b).coeffs).and (eventually_range R (G a b).coeffs)).exists
  let B := Algebra.adjoin R (s : Set K)
  have lift (A : Matrix ι ι K[X]) (h : ∀ a b, ((A a b).coeffs : Set K) ⊆ Set.range (algebraMap B K)) :
      ∃ A' : Matrix ι ι B[X], A'.map (map (algebraMap B K)) = A := by
    choose A' h using fun a b => exists_lift (h a b)
    exact ⟨A', Matrix.ext h⟩
  obtain ⟨A, rfl⟩ := lift A fun a b => (hs a b).1
  obtain ⟨G, rfl⟩ := lift G fun a b => (hs a b).2
  obtain ⟨b, hb, H⟩ := (h.of_map (ψ := algebraMap B K) (f := algebraMap R B) Subtype.val_injective).exists_map
  simp only [AlgebraicIndepOn, entries_map] at hJ
  obtain ⟨k, L, _, _, _, φ, ψ, hk, _, _, e, hb, hz⟩ := specialise hR (.adjoin_of_finite s.finite_toSet)
    (AlgebraicIndependent.of_comp B.val (x := fun i : J => entries δ A i) hJ) hb
  exact hM k L hk (rooted_comp.1 (e ▸ H L ψ hb)) J (by simp only [AlgebraicIndepOn, entries_map]; exact hz)

end
end PCurvatureTheory.Zero.Heights
