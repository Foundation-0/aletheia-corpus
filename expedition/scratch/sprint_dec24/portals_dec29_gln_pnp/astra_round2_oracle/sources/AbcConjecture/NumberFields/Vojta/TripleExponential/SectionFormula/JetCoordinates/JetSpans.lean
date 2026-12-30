module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.SectionFormula
public import AbcConjecture.NumberFields.Vojta.Cover.JetSpans
public import AbcConjecture.NumberFields.Vojta.Cover.ClearDenominator

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four.JetCoordinatesOf
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Taylor
open AbcNumberFields.SharpDiscriminant.Core (Model)
open AbcFoundations.JetTheory (Kb)

section General
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem comp_evalAt (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (evalAt c x) = evalAt (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [evalAt]
  · intro i; cases i <;> simp [evalAt]

theorem map_evalAt (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (evalAt c x f) = evalAt (φ ∘ c) (φ ∘ x) f := by
  rw [← comp_evalAt]; rfl

theorem map_evalRoot (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (evalRoot c x Θ a) = evalRoot (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [evalRoot, Polynomial.hom_eval₂, comp_evalAt]

theorem satisfies_comp {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : Satisfies I c) : Satisfies I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]

theorem isPoint_comp {Φ B : Type} {s : ℕ} (𝓜 : Model γ s Φ B) (φ : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : IsPoint 𝓜 c T Θ v) :
    IsPoint 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← map_evalAt]; exact h1.map φ, by rw [← map_evalRoot, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← map_evalAt, ← map_evalRoot, ← map_mul, h3 f]

theorem eval₂_mem_of_laws {R σ : Type} [CommRing R] (V : ℕ → Set R)
    (hmono : ∀ a b, a ≤ b → V a ⊆ V b) (hint : ∀ m : ℤ, (m : R) ∈ V 0)
    (hadd : ∀ c x y, x ∈ V c → y ∈ V c → x + y ∈ V c)
    (hmul : ∀ c c' x y, x ∈ V c → y ∈ V c' → x * y ∈ V (c + c'))
    (z : σ → R) (hz : ∀ i, z i ∈ V 1) (f : MvPolynomial σ ℤ) :
    eval₂ (Int.castRingHom R) z f ∈ V f.totalDegree := by
  classical
  have hone : (1 : R) ∈ V 0 := by simpa using hint 1
  have hpow : ∀ (x : R) (e : ℕ), x ∈ V 1 → x ^ e ∈ V e := by
    intro x e hx
    induction e with
    | zero => simpa using hone
    | succ e ih => rw [pow_succ]; exact hmul _ _ _ _ ih hx
  have hprod : ∀ (d : σ →₀ ℕ) (t : Finset σ), ∏ i ∈ t, z i ^ d i ∈ V (∑ i ∈ t, d i) := by
    intro d t
    induction t using Finset.induction_on with
    | empty => simpa using hone
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact hmul _ _ _ _ (hpow _ _ (hz i)) ih
  rw [eval₂_eq]
  have hsum : ∀ t : Finset (σ →₀ ℕ), t ⊆ f.support →
      ∑ d ∈ t, (Int.castRingHom R) (f.coeff d) * ∏ i ∈ d.support, z i ^ d i ∈ V f.totalDegree := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simpa using hmono 0 _ (Nat.zero_le _) (by simpa using hint 0)
    | insert d t hd ih =>
      intro ht
      rw [Finset.sum_insert hd]
      refine hadd _ _ _ ?_ (ih ((Finset.subset_insert _ _).trans ht))
      have h1 := hmul _ _ _ _ (hint (f.coeff d)) (hprod d d.support)
      refine hmono _ _ ?_ (by simpa using h1)
      exact le_totalDegree (ht (Finset.mem_insert_self d t))
  exact hsum _ subset_rfl

end General

section Spans
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

omit [CharP K p] in
theorem inSpan_mono {y : η → WittVector p S} {c c' : ℕ} {w : WittVector p S}
    (h : Cover.InSpan p K n y c w) (hc : c ≤ c') : Cover.InSpan p K n y c' w := by
  intro j hj
  refine Cover.jetSpan_mono p K n y ?_ (h j hj)
  have : (c : ℝ) ≤ c' := by exact_mod_cast hc
  gcongr

theorem evalAt_inSpan (y : η → WittVector p S) {γ ι : Type} (c : γ → WittVector p S)
    (x : ι → WittVector p S) (hc : ∀ i, Cover.InSpan p K n y 1 (c i))
    (hx : ∀ i, Cover.InSpan p K n y 1 (x i)) (f : MvPolynomial (γ ⊕ ι) ℤ) {d : ℕ}
    (hf : f.totalDegree ≤ d) : Cover.InSpan p K n y d (evalAt c x f) := by
  obtain ⟨-, -, -, -, hint, haddneg, hmulS, -⟩ := Cover.spanLaws p K n η S y
  have h := eval₂_mem_of_laws (fun e : ℕ => {w | Cover.InSpan p K n y e w})
    (fun a b hab w hw => inSpan_mono hw hab) (fun m => by simpa using hint m)
    (fun e a b ha hb => (haddneg e a b ha hb).1) (fun e e' a b ha hb => hmulS e e' a b ha hb)
    (Sum.elim c x) (fun i => by cases i <;> simp [hc, hx]) f
  exact inSpan_mono h hf

theorem sum_inSpan (y : η → WittVector p S) {ι : Type} (t : Finset ι) (f : ι → WittVector p S) {c : ℕ}
    (h : ∀ i ∈ t, Cover.InSpan p K n y c (f i)) : Cover.InSpan p K n y c (∑ i ∈ t, f i) := by
  classical
  obtain ⟨-, -, -, -, hint, haddneg, -⟩ := Cover.spanLaws p K n η S y
  induction t using Finset.induction_on with
  | empty => simpa using inSpan_mono (c' := c) (by simpa using hint 0) (Nat.zero_le c)
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (haddneg c _ _ (h i (Finset.mem_insert_self i t))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).1

theorem evalRoot_inSpan (y : η → WittVector p S) {γ ι : Type} (c : γ → WittVector p S)
    (x : ι → WittVector p S) (hc : ∀ i, Cover.InSpan p K n y 1 (c i))
    (hx : ∀ i, Cover.InSpan p K n y 1 (x i)) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) {g : ℕ}
    (ha : BoundedPoly g a) {Θ : WittVector p S} {e : ℕ} (hΘ : Cover.InSpan p K n y e Θ) :
    Cover.InSpan p K n y ((g + g * e : ℕ) : ℝ) (evalRoot c x Θ a) := by
  obtain ⟨-, -, -, -, hint, -, hmulS, -⟩ := Cover.spanLaws p K n η S y
  have hpow : ∀ k : ℕ, Cover.InSpan p K n y ((e * k : ℕ) : ℝ) (Θ ^ k) := by
    intro k
    induction k with
    | zero =>
      have h := hint 1
      rw [Int.cast_one] at h
      rw [pow_zero, Nat.mul_zero, Nat.cast_zero]
      exact h
    | succ k ih =>
      have h := hmulS _ _ _ _ ih hΘ
      rw [← Nat.mul_succ, ← pow_succ] at h
      exact h
  have h2 : evalRoot c x Θ a = ∑ k ∈ Finset.range (a.natDegree + 1), evalAt c x (a.coeff k) * Θ ^ k :=
    Polynomial.eval₂_eq_sum_range _ _
  rw [h2]
  refine sum_inSpan y _ _ fun k hk => ?_
  have hk' : k ≤ g := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans ha.1
  have h3 := hmulS _ _ _ _ (evalAt_inSpan y c x hc hx _ (ha.2 k).1) (hpow k)
  refine inSpan_mono h3 ?_
  exact Nat.add_le_add_left (by rw [Nat.mul_comm g e]; exact Nat.mul_le_mul_left e hk') g

omit [CharP K p] in
theorem inSpan_teichmuller {y : η → WittVector p S} {c : ℕ} {w : WittVector p S}
    (h : Cover.InSpan p K n y c w) : Cover.InSpan p K n y c (WittVector.teichmuller p (w.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · rw [WittVector.teichmuller_coeff_zero]; exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos p _ j hpos]; exact Submodule.zero_mem _

omit [CharP K p] in
theorem inSpan_map (y : η → WittVector p S) (w : WittVector p K) (c : ℕ) :
    Cover.InSpan p K n y c (WittVector.map (algebraMap K S) w) := by
  intro j hj
  rw [WittVector.map_coeff]
  refine Cover.jetSpan_mono p K n y ?_ (Cover.algebraMap_mem_jetSpan p K n y _)
  positivity

end Spans

section Reduction
variable {p : ℕ} {K : Type} [Field K] {n s : ℕ} {S : Type} [CommRing S] [Algebra K S]

def reduced (K : Type) [Field K] (n : ℕ) {S : Type} [CommRing S] [Algebra K S] (T : Pt p (Fin s) S)
    (θ : S) (N : ℕ) (r : ℝ) : Set S :=
  {z | ∃ A : Fin N → O K (fun _ : Fin s => n), (∀ j, A j ∈ weightedDegreeLE p _ K 1 r) ∧
    z = ∑ j, ev K _ T (A j) * θ ^ (j : ℕ)}

variable {T : Pt p (Fin s) S} {θ : S} {N : ℕ}

theorem C_mem_dLe [Fact p.Prime] {ι : Type} {dep : ι → ℕ} (k : K) {r : ℝ} (hr : 0 ≤ r) :
    (C k : O K dep) ∈ weightedDegreeLE p dep K 1 r := by
  classical
  refine mem_dLe.2 fun d hd => ?_
  rw [mem_support_iff, coeff_C] at hd
  split_ifs at hd with h
  · subst h
    simpa [deg] using hr
  · exact absurd rfl hd

theorem reduced_mono [Fact p.Prime] {r r' : ℝ} (h : r ≤ r') {z : S} (hz : z ∈ reduced K n T θ N r) :
    z ∈ reduced K n T θ N r' := by
  obtain ⟨A, hA, rfl⟩ := hz
  exact ⟨A, fun j => mem_dLe.2 fun d hd => (mem_dLe.1 (hA j) d hd).trans h, rfl⟩

theorem reduced_zero (r : ℝ) : (0 : S) ∈ reduced K n T θ N r :=
  ⟨0, fun _ => Submodule.zero_mem _, by simp⟩

theorem reduced_add {r : ℝ} {z z' : S} (hz : z ∈ reduced K n T θ N r)
    (hz' : z' ∈ reduced K n T θ N r) :
    z + z' ∈ reduced K n T θ N r := by
  obtain ⟨A, hA, rfl⟩ := hz
  obtain ⟨A', hA', rfl⟩ := hz'
  refine ⟨A + A', fun j => Submodule.add_mem _ (hA j) (hA' j), ?_⟩
  simp [add_mul, Finset.sum_add_distrib]

theorem reduced_smul {r : ℝ} (k : K) {z : S} (hz : z ∈ reduced K n T θ N r) :
    k • z ∈ reduced K n T θ N r := by
  obtain ⟨A, hA, rfl⟩ := hz
  refine ⟨k • A, fun j => Submodule.smul_mem _ k (hA j), ?_⟩
  simp [Finset.smul_sum]

theorem reduced_sum {r : ℝ} {ι : Type} (t : Finset ι) (f : ι → S)
    (h : ∀ i ∈ t, f i ∈ reduced K n T θ N r) :
    ∑ i ∈ t, f i ∈ reduced K n T θ N r := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using reduced_zero r
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact reduced_add (h i (Finset.mem_insert_self i t)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem reduced_mul [Fact p.Prime] {r d : ℝ} {Q : O K (fun _ : Fin s => n)} (hQ : Q ∈ weightedDegreeLE p _ K 1 d) {z : S}
    (hz : z ∈ reduced K n T θ N r) :
    ev K _ T Q * z ∈ reduced K n T θ N (d + r) := by
  obtain ⟨A, hA, rfl⟩ := hz
  refine ⟨fun j => Q * A j, fun j => dLe_mul hQ (hA j), ?_⟩
  simp [Finset.mul_sum, mul_assoc]

theorem reduced_pow_lt [Fact p.Prime] {j : ℕ} (hj : j < N) :
    θ ^ j ∈ reduced K n T θ N 0 := by
  classical
  refine ⟨fun i => if i = ⟨j, hj⟩ then 1 else 0, fun i => ?_, ?_⟩
  · by_cases hi : i = ⟨j, hj⟩
    · simpa [hi] using C_mem_dLe (p := p) (dep := fun _ : Fin s => n) (1 : K) le_rfl
    · simp only [hi, ↓reduceIte]; exact Submodule.zero_mem _
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun i _ hi => by simp [hi]) (by simp)]
    simp

theorem reduced_pow [Fact p.Prime] {w : ℝ} (hw : 0 ≤ w) (ω : Fin N → O K (fun _ : Fin s => n))
    (hω : ∀ k, ω k ∈ weightedDegreeLE p _ K 1 w) (hθ : θ ^ N = -∑ k : Fin N, ev K _ T (ω k) * θ ^ (k : ℕ)) (e : ℕ) :
    θ ^ e ∈ reduced K n T θ N (e * w) := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    by_cases he : e < N
    · exact reduced_mono (by positivity) (reduced_pow_lt he)
    obtain ⟨m, rfl⟩ : ∃ m, e = N + m := ⟨e - N, by omega⟩
    rw [pow_add, hθ, neg_mul, Finset.sum_mul]
    have hneg : ∀ z : S, z ∈ reduced K n T θ N ((N + m : ℕ) * w) →
        -z ∈ reduced K n T θ N ((N + m : ℕ) * w) := fun z hz => by
      simpa using reduced_smul (-1 : K) hz
    refine hneg _ (reduced_sum _ _ fun k _ => ?_)
    rw [mul_assoc, ← pow_add]
    have h1 := reduced_mul (hω k) (ih (k + m) (by omega))
    refine reduced_mono ?_ h1
    have hk : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.2
    push_cast
    nlinarith

theorem reduced_of_jetSpan [Fact p.Prime] {g : ℕ} (ω : Fin N → O K (fun _ : Fin s => n))
    (hω : ∀ k, ω k ∈ weightedDegreeLE p _ K 1 (g * ((p : ℝ) / p ^ n)))
    (hθ : θ ^ N = -∑ k : Fin N, ev K _ T (ω k) * θ ^ (k : ℕ)) {r : ℝ} {z : S}
    (hz : z ∈ Cover.jetSpan p K n (fun o : Option (Fin s) => o.elim (WittVector.teichmuller p θ) T) r) :
    z ∈ reduced K n T θ N ((g + 1) * r) := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hz
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
  rw [AlgHom.toLinearMap_apply, ← Q.support_sum_monomial_coeff, map_sum]
  refine reduced_sum _ _ fun a ha => ?_
  have hdeg : deg p 1 a ≤ r := (mem_dLe.1 hQ) a ha
  rw [show monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul]
  refine reduced_smul _ ?_
  rcases Cover.ev_monomial_option p K n T θ a with h | ⟨m, b, h, hd⟩
  · rw [h]; exact reduced_zero _
  have hb : 0 ≤ deg p 1 b := deg_nonneg (fun _ => zero_le_one) b
  have hmq : 0 ≤ (m : ℝ) * ((p : ℝ) / p ^ n) := mul_nonneg (Nat.cast_nonneg m) hq
  have hmon : monomial b (1 : K) ∈ weightedDegreeLE p (fun _ : Fin s => n) K 1 (deg p 1 b) := mem_dLe.2 fun a' ha' => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  rw [h, mul_comm (θ ^ m)]
  have h1 := reduced_mul hmon (reduced_pow (mul_nonneg (Nat.cast_nonneg g) hq) ω hω hθ m)
  refine reduced_mono ?_ h1
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have e1 : (m : ℝ) * (g * ((p : ℝ) / p ^ n)) = g * (m * ((p : ℝ) / p ^ n)) := by ring
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left (show (m : ℝ) * ((p : ℝ) / p ^ n) ≤ r by linarith) hg]

end Reduction

end AbcNumberFields.V.Four.JetCoordinatesOf
