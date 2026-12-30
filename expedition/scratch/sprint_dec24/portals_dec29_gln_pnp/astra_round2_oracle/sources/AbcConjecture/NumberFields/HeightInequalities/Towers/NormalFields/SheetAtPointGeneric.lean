module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.NormalFields
public import AbcConjecture.NumberFields.HeightInequalities.Effective.GenericPoint.EtaleRelations

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open MvPolynomial NumberField AbcVojtaHyperbolicity AbcNumberFields.V.EffectiveHeightInequalities
open AbcNumberFields.V.EffSharp.Adjunction (subst RelativeLift)

namespace SheetAtPointGeneric

theorem evalAt_algebraMap {γ ι S : Type} [CommRing S] [Algebra ℚ S] (c : γ → ℚ) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : evalAt (algebraMap ℚ S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [evalAt, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [evalAt, subst] at hp ⊢ <;> rw [hp]

theorem evalAt_eq_zero_of_generic {γ ι K S : Type} [Field K] [Algebra ℚ K] [CommRing S] [Algebra ℚ S] (c : γ → ℚ)
    {T : ι → K} (hT : AlgebraicIndependent ℚ T) (t : ι → S) {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : evalAt (algebraMap ℚ K ∘ c) T f = 0) : evalAt (algebraMap ℚ S ∘ c) t f = 0 := by
  rw [evalAt_algebraMap] at hf ⊢
  rw [hT.eq_zero_of_aeval_eq_zero _ hf, map_zero]

theorem evalRoot_eq_zero_of_coeff {γ ι S : Type} [CommRing S] (c : γ → S) (t : ι → S) (θ : S)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (h : ∀ k, evalAt c t (P.coeff k) = 0) : evalRoot c t θ P = 0 := by
  rw [evalRoot, Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_eq_zero fun k _ => by rw [h k, zero_mul]

theorem evalRoot_eq_zero_of_generic {γ ι K S : Type} [Field K] [Algebra ℚ K] [CommRing S] [Algebra ℚ S] (c : γ → ℚ)
    {T : ι → K} {ϑ : K} {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hT : AlgebraicIndependent ℚ T) (hW : W.Monic)
    (hmin : AbcNumberFields.V.FrameModel.IsMinimal (algebraMap ℚ K ∘ c) T ϑ W) (hW0 : evalRoot (algebraMap ℚ K ∘ c) T ϑ W = 0)
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : evalRoot (algebraMap ℚ K ∘ c) T ϑ P = 0) (t : ι → S) (θ : S)
    (hθ : evalRoot (algebraMap ℚ S ∘ c) t θ W = 0) : evalRoot (algebraMap ℚ S ∘ c) t θ P = 0 := by
  have hsplit := Polynomial.modByMonic_add_div P W
  have hev : ∀ {R : Type} [CommRing R] (c' : γ → R) (t' : ι → R) (θ' : R), evalRoot c' t' θ' W = 0 →
      evalRoot c' t' θ' P = evalRoot c' t' θ' (P %ₘ W) := by
    intro R _ c' t' θ' h0
    conv_lhs => rw [← hsplit]
    simp only [evalRoot, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h0 ⊢
    rw [h0, zero_mul, add_zero]
  have hR := hmin (P %ₘ W) (Polynomial.degree_modByMonic_lt _ hW) (by rw [← hev _ _ _ hW0]; exact hP)
  rw [hev _ _ _ hθ]
  exact evalRoot_eq_zero_of_coeff _ _ _ _ fun k => evalAt_eq_zero_of_generic c hT t (hR k)

theorem totalDegree_subst_le {γ ι F : Type} [CommRing F] (c : γ → F) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    (subst c q).totalDegree ≤ q.totalDegree := by
  have hf : ∀ i, (Sum.elim (fun k => C (c k)) X i : MvPolynomial ι F).totalDegree ≤ 1 := by
    rintro (k | k)
    · simp
    · exact (totalDegree_monomial_le _ _).trans (by simp)
  unfold subst
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [show (algebraMap ℤ (MvPolynomial ι F)) (q.coeff m) = C ((q.coeff m : F)) by simp, totalDegree_C, zero_add,
    Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (Sum.elim (fun k => C (c k)) X i ^ m i : MvPolynomial ι F).totalDegree
      ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i _ =>
        (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hf i))
    _ = m.degree := rfl
    _ ≤ q.totalDegree := le_totalDegree hm

open AbcNumberFields.V.EffSharp.Adjunction.EtaleRelativeOf in
theorem hasRelation_of_ne {γ K : Type} {s : ℕ} [Fintype γ] [Field K] [Algebra ℚ K] {G : ℕ → ℕ} (hQ : QuotHeight G)
    (c : γ → ℚ) {T : Fin s → K} {q : MvPolynomial (γ ⊕ Fin s) ℤ} {N : ℕ} (hq : Bounded N q)
    (hgen : evalAt (algebraMap ℚ K ∘ c) T q ≠ 0) {t : Fin s → ℚ} (hz : evalAt c t q = 0) :
    HasRelation N (G N * (1 + ∑ k, ht (c k))) t := by
  refine ⟨subst c q, fun h => hgen ?_, (totalDegree_subst_le c q).trans hq.1, fun α => ?_, ?_⟩
  · rw [evalAt_algebraMap, h, map_zero]
  · rw [coeff_subst]
    refine hQ N ℚ γ c _ ⟨_, 1, bounded_paramSplit_coeff hq α, ?_, by simp, by simp⟩
    exact ⟨by simp, by simp; exact Nat.one_le_two_pow⟩
  · have := evalAt_algebraMap (S := ℚ) c t q
    rw [← hz, ← MvPolynomial.coe_aeval_eq_eval]
    exact this.symm

def cleared {γ ι : Type} {s : ℕ} (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (f : MvPolynomial ι ℤ) :
    Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  ∑ α ∈ f.support, Polynomial.C (MvPolynomial.C (f.coeff α)) * (∏ l ∈ α.support, A l ^ α l) *
    B ^ (f.totalDegree - α.degree)

theorem evalRoot_cleared {γ ι S : Type} {s : ℕ} [Field S] (c : γ → S) (t : Fin s → S) (θ : S)
    (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (f : MvPolynomial ι ℤ) (hB : evalRoot c t θ B ≠ 0) :
    evalRoot c t θ (cleared B A f) =
      evalRoot c t θ B ^ f.totalDegree * aeval (fun l => evalRoot c t θ (A l) / evalRoot c t θ B) f := by
  simp only [cleared, evalRoot, Polynomial.eval₂_finsetSum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hle : α.degree ≤ f.totalDegree := le_totalDegree hα
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_finsetProd,
    div_pow, Finset.prod_div_distrib]
  simp only [evalRoot] at hB
  rw [pow_sub₀ _ hB hle]
  simp only [evalAt, coe_eval₂Hom, eval₂_C]
  simp only [algebraMap_int_eq, eq_intCast]
  field_simp
  rw [Finset.prod_pow_eq_pow_sum]
  change _ = _ / _ ^ α.degree
  ring

theorem valid_of_generic {γ σ K : Type} [Fintype σ] [DecidableEq σ] {s r : ℕ} [Field K] [Algebra ℚ K]
    (𝒮 : Sheet γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (e : Fin s ↪ σ)
    (x' : σ ⊕ Fin r → K) (ϑ' : K) (hT : AlgebraicIndependent ℚ fun j => x' (.inl (e j)))
    (hmin : AbcNumberFields.V.FrameModel.IsMinimal (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) ϑ' 𝒮.W)
    (hW0 : evalRoot (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) ϑ' 𝒮.W = 0)
    (hB : evalRoot (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) ϑ' 𝒮.B ≠ 0)
    (hA : ∀ l, evalRoot (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) ϑ' 𝒮.B * x' l =
      evalRoot (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) ϑ' (𝒮.A l))
    (hρ : ∀ i, aeval x' (ρ i) = 0) : 𝒮.Valid ρ c e := by
  intro S' _ _ t ϑ hreg
  obtain ⟨hW, -, hne⟩ := hreg
  have hBs : ∀ l, evalRoot (algebraMap ℚ S' ∘ c) t ϑ 𝒮.B ≠ 0 := fun l h =>
    hne l (by rw [Sheet.coord, h, div_zero])
  have hx' : (fun l => evalRoot (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) ϑ' (𝒮.A l) /
      evalRoot (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) ϑ' 𝒮.B) = x' := by
    funext l; rw [← hA l, mul_div_cancel_left₀ _ hB]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hgen : evalRoot (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) ϑ' (cleared 𝒮.B 𝒮.A (ρ i)) = 0 := by
      rw [evalRoot_cleared _ _ _ _ _ _ hB, hx', hρ i, mul_zero]
    have h := evalRoot_eq_zero_of_generic c hT 𝒮.monic hmin hW0 hgen t ϑ hW
    rw [evalRoot_cleared _ _ _ _ _ _ (hBs (.inr i))] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (hBs (.inr i)))
  · have hgen : evalRoot (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) ϑ'
        (𝒮.A (.inl (e j)) - 𝒮.B * Polynomial.C (X (.inr j))) = 0 := by
      simp only [evalRoot, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hA ⊢
      rw [← hA]; simp [evalAt]
    have h := evalRoot_eq_zero_of_generic c hT 𝒮.monic hmin hW0 hgen t ϑ hW
    simp only [evalRoot, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
    rw [Sheet.coord, div_eq_iff (hBs (.inl (e j))), evalRoot, evalRoot, sub_eq_zero.1 h]
    simp [evalAt, mul_comm]

theorem map_evalAt {γ ι R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R) (t : ι → R)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : f (evalAt c t P) = evalAt (f ∘ c) (f ∘ t) P := by
  have h : f.comp (evalAt c t) = evalAt (f ∘ c) (f ∘ t) :=
    MvPolynomial.ringHom_ext (fun a => by simp [evalAt]) (by rintro (k | k) <;> simp [evalAt])
  exact congrArg (fun φ : MvPolynomial (γ ⊕ ι) ℤ →+* S => φ P) h

theorem map_evalRoot {γ ι R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R) (t : ι → R) (θ : R)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : f (evalRoot c t θ P) = evalRoot (f ∘ c) (f ∘ t) (f θ) P := by
  rw [evalRoot, evalRoot, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun P => map_evalAt f c t P

theorem subst_pderiv {γ ι F : Type} [CommRing F] (c : γ → F) (l : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    subst c (pderiv (.inr l) P) = pderiv l (subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [map_add, subst] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst] at hp
    rcases k with k | k
    · simp [subst, Derivation.leibniz, hp, mul_comm]
    · simp only [subst] at *
      simp only [map_mul, Derivation.leibniz, pderiv_X, smul_eq_mul, aeval_X, Sum.elim_inr]
      by_cases h : k = l
      · subst h; simpa [mul_comm] using hp
      · simpa [h, Ne.symm h, mul_comm] using hp


theorem etaleAt_of_specialise {γ ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [Algebra ℚ K] (A : Subring K)
    (φ : A →+* ℚ) (c : γ → ℚ) (cA : γ → A) (hcA : ∀ k, (cA k : K) = algebraMap ℚ K (c k)) (hφc : ∀ k, φ (cA k) = c k)
    (T : Finset ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (xA : ι → A) (x : ι → ℚ) (hφx : ∀ l, φ (xA l) = x l)
    (hzero : ∀ i ∉ T, aeval (fun l => (xA l : K)) (subst c (ρ i)) = 0)
    (hx : EtaleAt T (fun i => subst c (ρ i)) x) : EtaleAt T (fun i => subst c (ρ i)) fun l => (xA l : K) := by
  classical
  let J : {i // i ∉ T} → {i // i ∉ T} → A := fun i l => evalAt cA xA (pderiv (.inr l.1) (ρ i.1))
  have hval : ∀ {S : Type} [Field S] [Algebra ℚ S] (y : ι → S) (i l : ι),
      aeval y (pderiv l (subst c (ρ i))) = evalAt (algebraMap ℚ S ∘ c) y (pderiv (.inr l) (ρ i)) := by
    intro S _ _ y i l; rw [evalAt_algebraMap, subst_pderiv]
  have hK : ∀ i l, (A.subtype (J i l) : K) = aeval (fun l => (xA l : K)) (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [hval, map_evalAt]
    have e1 : (A.subtype ∘ cA) = algebraMap ℚ K ∘ c := funext hcA
    rw [e1]; rfl
  have hQ : ∀ i l, φ (J i l) = aeval x (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [hval, map_evalAt]
    have e1 : (φ ∘ cA) = algebraMap ℚ ℚ ∘ c := funext fun k => by simp [hφc k]
    have e2 : (φ ∘ xA) = x := funext hφx
    rw [e1, e2]
  have hsum : ∀ (v : {i // i ∉ T} → ℚ) (a : ι → ℚ),
      ∑ l, (if h : l ∈ T then 0 else v ⟨l, h⟩) * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [dite_eq_left i.2, zero_mul]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dite_eq_right l.2]
  have hsumK : ∀ (v : ι → K) (a : ι → K), (∀ l ∈ T, v l = 0) →
      ∑ l, v l * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a hvT
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [hvT i i.2, zero_mul]), zero_add]
  have hdet : (Matrix.of fun i l => φ (J i l)).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hJv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hv0 := hx.2 (fun l => if h : l ∈ T then 0 else v ⟨l, h⟩) (fun l hl => by simp [hl]) (fun i hi => by
      rw [hsum]
      have h1 := congrFun hJv ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hQ, Pi.zero_apply] at h1
      rw [← h1]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _)
    apply hv; funext l
    simpa [dite_eq_right l.2] using congrFun hv0 l.1
  have hdetK : (Matrix.of fun i l => (J i l : K)).det ≠ 0 := by
    have e : (Matrix.of fun i l => (J i l : K)).det = A.subtype (Matrix.of J).det := by
      rw [RingHom.map_det]; rfl
    have e' : φ (Matrix.of J).det = (Matrix.of fun i l => φ (J i l)).det := by
      rw [RingHom.map_det]; rfl
    rw [e]; intro h0; apply hdet; rw [← e']
    have : (Matrix.of J).det = 0 := Subtype.ext (by simpa using h0)
    rw [this, map_zero]
  refine ⟨hzero, fun v hvT hv => ?_⟩
  have hw := Matrix.eq_zero_of_mulVec_eq_zero hdetK (v := fun l : {i // i ∉ T} => v l) (funext fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have h1 := hv i.1 i.2
    rw [hsumK v _ hvT] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm, ← hK]; rfl)
  funext l
  by_cases hl : l ∈ T
  · exact hvT l hl
  · exact congrFun hw ⟨l, hl⟩

end SheetAtPointGeneric
end AbcNumberFields.V.Four
