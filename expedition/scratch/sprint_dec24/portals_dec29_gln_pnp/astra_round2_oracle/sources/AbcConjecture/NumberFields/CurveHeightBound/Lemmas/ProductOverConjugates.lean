import AbcConjecture.NumberFields.CurveHeightBound.IntermediateStatements
import AbcConjecture.Foundations.WittJets.WittPolynomials.PowerLocus.MonomialFactors

noncomputable section
namespace AbcNumberFields.D
open AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets.WittPolynomials.PowerLocus (vmap map_rename_uni rename_dLe deg_mapDomain)
open AbcFoundations.JetTheory (Kb)

abbrev depConj (d : ℕ) : Fin 5 × Fin d → ℕ := fun _ => 2

def conjCopy (K : Type) [CommRing K] {d : ℕ} (i : Fin d) : O K depthTwo →ₐ[K] O K (depConj d) :=
  rename (vmap (fun l : Fin 5 => (l, i)) (dep' := depthTwo) (dep := depConj d) fun _ => rfl)

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem dLe_of_le {x y : ℝ} {Q : O K dep} (hQ : Q ∈ weightedDegreeLE p dep K ω x) (h : x ≤ y) : Q ∈ weightedDegreeLE p dep K ω y :=
  mem_dLe.2 fun a ha => (mem_dLe.1 hQ a ha).trans h

theorem dLe_mono {x y : ℝ} (h : x ≤ y) : weightedDegreeLE p dep K ω x ≤ weightedDegreeLE p dep K ω y := fun _ hQ => dLe_of_le hQ h

theorem one_mem_dLe : (1 : O K dep) ∈ weightedDegreeLE p dep K ω 0 := by
  simpa using dLe_pow (Submodule.zero_mem (weightedDegreeLE p dep K ω 0)) 0

theorem dLe_mul_le (x y : ℝ) : weightedDegreeLE p dep K ω x * weightedDegreeLE p dep K ω y ≤ weightedDegreeLE p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => dLe_mul ha hb

theorem mem_mul_of_le {M M' N N' : Submodule K (O K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : O K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem mul_mem_mul_dLe_right (M : Submodule K (O K dep)) {x y : ℝ} {P Q : O K dep}
    (hP : P ∈ M * weightedDegreeLE p dep K ω x) (hQ : Q ∈ weightedDegreeLE p dep K ω y) : P * Q ∈ M * weightedDegreeLE p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * weightedDegreeLE p dep K ω x * weightedDegreeLE p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact mem_mul_of_le le_rfl (dLe_mul_le x y) h1

theorem mul_mem_mul_dLe_left (M : Submodule K (O K dep)) {x y : ℝ} {P Q : O K dep}
    (hP : P ∈ weightedDegreeLE p dep K ω x) (hQ : Q ∈ M * weightedDegreeLE p dep K ω y) : P * Q ∈ M * weightedDegreeLE p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact mul_mem_mul_dLe_right M hQ hP

theorem mul_mem_mul_mul_dLe (A B : Submodule K (O K dep)) {x y : ℝ} {P Q : O K dep}
    (hP : P ∈ A * weightedDegreeLE p dep K ω x) (hQ : Q ∈ B * weightedDegreeLE p dep K ω y) : P * Q ∈ (A * B) * weightedDegreeLE p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * weightedDegreeLE p dep K ω x * (B * weightedDegreeLE p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact mem_mul_of_le le_rfl (dLe_mul_le x y) h1

theorem mem_mul_dLe_of_le (M : Submodule K (O K dep)) {x y : ℝ} {P : O K dep} (hP : P ∈ M * weightedDegreeLE p dep K ω x)
    (h : x ≤ y) : P ∈ M * weightedDegreeLE p dep K ω y :=
  mem_mul_of_le le_rfl (dLe_mono h) hP

theorem prod_mem_dLe {α : Type} (S : Finset α) (f : α → O K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ weightedDegreeLE p dep K ω (c i)) : ∏ i ∈ S, f i ∈ weightedDegreeLE p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_mem_dLe
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact dLe_mul (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem dLe_smul_weight {c γ : ℝ} (hc : 0 ≤ c) {Q : O K dep} (hQ : Q ∈ weightedDegreeLE p dep K ω γ) :
    Q ∈ weightedDegreeLE p dep K (fun l => c * ω l) (c * γ) := by
  refine mem_dLe.2 fun a ha => ?_
  have h1 := mem_dLe.1 hQ a ha
  have e : deg p (fun l => c * ω l) a = c * deg p ω a := by
    simp only [deg, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h1 hc

theorem prod_mem_sup {α : Type} [DecidableEq α] (M : Submodule K (O K dep)) (A : α → Submodule K (O K dep))
    (y : α → O K dep) {a b c e β : ℝ} (hβ1 : e + a ≤ β) (hβ2 : b ≤ β) (hβ3 : c ≤ β)
    (hA : ∀ i, A i ≤ weightedDegreeLE p dep K ω e)
    (hy : ∀ i, y i ∈ A i * weightedDegreeLE p dep K ω a ⊔ M * weightedDegreeLE p dep K ω b) (hc : ∀ i, y i ∈ weightedDegreeLE p dep K ω c)
    (S : Finset α) :
    (∏ i ∈ S, A i ≤ weightedDegreeLE p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * weightedDegreeLE p dep K ω (S.card * a) ⊔ M * weightedDegreeLE p dep K ω (S.card * β) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact one_mem_dLe
    · have h1 : (1 : O K dep) ∈ (1 : Submodule K (O K dep)) := Submodule.one_le.mp le_rfl
      simpa using Submodule.mul_mem_mul h1 (one_mem_dLe (p := p) (ω := ω))
  | insert j S hj ih =>
    obtain ⟨ihA, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz => dLe_of_le (dLe_mul (hA j hx) (ihA hz)) (by push_cast; linarith), ?_⟩
    obtain ⟨x1, hx1, x2, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨y1, hy1, y2, hy2, hyy⟩ := Submodule.mem_sup.1 (hy j)
    have hx1d : x1 ∈ weightedDegreeLE p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v hv => dLe_mul (ihA hu) hv) hx1
    have e1 : y j * (x1 + x2) = y1 * x1 + y2 * x1 + y j * x2 := by rw [← hyy]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_)
    · exact mem_mul_dLe_of_le _ (mul_mem_mul_mul_dLe _ _ hy1 hx1) (by push_cast; linarith)
    · exact mem_mul_dLe_of_le _ (mul_mem_mul_dLe_right M hy2 hx1d)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left hβ1 hn])
    · exact mem_mul_dLe_of_le _ (mul_mem_mul_dLe_left M (hc j) hx2) (by push_cast; nlinarith)

end degrees

section rename
variable {p : ℕ} {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ} {dep' : κ → ℕ}
  {S : Type} [CommRing S] [Algebra K S]

theorem ev_comp_rename (φ : κ → ι) (h : ∀ k, dep' k = dep (φ k)) (z : Pt p ι S) :
    ev K dep' (fun k => z (φ k)) = (ev K dep z).comp (rename (vmap φ h)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, rename_X, ev_X, ev_X]
  rfl

theorem rename_dGe (φ : κ → ι) (h : ∀ k, dep' k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ} {Q : O K dep'}
    (hQ : Q ∈ weightedDegreeGE p dep' K (fun k => ω (φ k)) γ) : rename (vmap φ h) Q ∈ weightedDegreeGE p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show γ ≤ deg p ω _
  rw [deg_mapDomain]
  exact hQ (mem_support_iff.2 hb)

end rename

section conj
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ}

omit [Fact p.Prime] in
theorem rho_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : Polynomial (MvPolynomial (Fin 2) R))
    (m0 : R) (q : Fin 2) :
    rho (G.map (MvPolynomial.map φ)) (φ m0) q = MvPolynomial.map φ (rho G m0 q) := by
  fin_cases q
  · simp only [rho, toRel, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp
  · simp [rho]

theorem map_conjCopy_C (i : Fin d) :
    (WittVector.map (p := p) (conjCopy K i : O K depthTwo →+* O K (depConj d))).comp
      (WittVector.map (p := p) (C : K →+* O K depthTwo)) = WittVector.map (p := p) (C : K →+* O K (depConj d)) := by
  ext x j
  simp [WittVector.map_coeff, conjCopy]

variable {R : Type} [CommRing R]

def relOne (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (i : Fin d) :
    Pt p (Fin 2) (O K fun _ : Fin 5 => 2) :=
  fun q => eval₂ (WittVector.map C) (uni p depthTwo K) (rho (G.map (MvPolynomial.map (σ i))) (σ i m0) q)

def relConj (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) :
    Pt p (Fin 2 × Fin d) (O K fun _ : Fin 5 × Fin d => 2) :=
  fun q => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => uni p (depConj d) K (l, q.2)) (rho G m0 q.1)

theorem map_conjCopy_relOne (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R))
    (m0 : R) (i : Fin d) :
    Pt.map (conjCopy K i : O K depthTwo →+* O K (depConj d)) (relOne σ G m0 i) = fun j => relConj σ G m0 (j, i) := by
  funext j
  simp only [Pt.map, relOne, relConj]
  rw [rho_map, eval₂_comp_left, eval₂_map, map_conjCopy_C]
  congr 1
  funext l
  exact map_rename_uni (φ := fun l : Fin 5 => (l, i)) (dep' := depthTwo) (dep := depConj d) (fun _ => rfl) l

omit [Fact p.Prime] in
theorem ev_conjCopy (w : Pt p (Fin 5 × Fin d) K) (i : Fin d) (P : O K depthTwo) :
    ev K (depConj d) w (conjCopy K i P) = ev K depthTwo (fun l => w (l, i)) P :=
  (DFunLike.congr_fun (ev_comp_rename (dep' := depthTwo) (dep := depConj d) (fun l : Fin 5 => (l, i))
    (fun _ => rfl) w) P).symm

omit [Fact p.Prime] in
theorem conjCopy_dLe (i : Fin d) {ω : Fin 5 × Fin d → ℝ} {γ : ℝ} {Q : O K depthTwo}
    (hQ : Q ∈ weightedDegreeLE p depthTwo K (fun l => ω (l, i)) γ) : conjCopy K i Q ∈ weightedDegreeLE p (depConj d) K ω γ :=
  rename_dLe (φ := fun l : Fin 5 => (l, i)) (dep' := depthTwo) (dep := depConj d) (fun _ => rfl) hQ

theorem conjCopy_bar (i : Fin d) (l : Fin 5) :
    conjCopy K i (bar p depthTwo K (X l)) = bar p (depConj d) K (X (l, i)) := by
  rw [bar, bar, aeval_X, aeval_X, map_pow]
  congr 1
  rw [← map_rename_uni (p := p) (K := K) (φ := fun l : Fin 5 => (l, i)) (dep' := depthTwo) (dep := depConj d)
    (fun _ => rfl) l, WittVector.map_coeff]
  rfl

theorem map_conjCopy_null₀ (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R))
    (m0 : R) (i : Fin d) {k k' : ℕ} (hk : k ≤ k') :
    (null₀ p K 2 k (relOne σ G m0 i)).map (conjCopy K i).toLinearMap ≤ null₀ p K 2 k' (relConj σ G m0) := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  have hk' : (k : ℝ) ≤ k' := by exact_mod_cast hk
  refine Submodule.mem_map.2 ⟨rename (vmap (fun j : Fin 2 => (j, i)) (dep' := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨rename_dGe (ω := 1) _ _ hA'.1, rename_dLe (ω := 1) _ (dLe_of_le hA'.2 hk')⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [map_ev, map_conjCopy_relOne]
  exact (DFunLike.congr_fun (ev_comp_rename (dep' := fun _ : Fin 2 => 2) (dep := fun _ : Fin 2 × Fin d => 2)
    (fun j : Fin 2 => (j, i)) (fun _ => rfl) (relConj σ G m0)) A).symm

theorem conjCopy_mem (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R)
    (n k kP : ℕ) (hk : kP ≤ k) (i : Fin d) {P : O K depthTwo}
    (hP : P ∈ (Submodule.span K {bar p depthTwo K (X 0) ^ (n + 1)} ⊔ null₀ p K 2 kP (relOne σ G m0 i)) *
      weightedDegreeLE p depthTwo K 1 kP) :
    conjCopy K i P ∈ Submodule.span K {bar p (depConj d) K (X (0, i)) ^ (n + 1)} * weightedDegreeLE p (depConj d) K 1 kP ⊔
      null₀ p K 2 k (relConj σ G m0) * weightedDegreeLE p (depConj d) K 1 kP := by
  rw [← Submodule.sup_mul]
  have h1 : Submodule.span K {bar p depthTwo K (X 0) ^ (n + 1)} ⊔ null₀ p K 2 kP (relOne σ G m0 i) ≤
      (Submodule.span K {bar p (depConj d) K (X (0, i)) ^ (n + 1)} ⊔ null₀ p K 2 k (relConj σ G m0)).comap
        (conjCopy K i).toLinearMap := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow, conjCopy_bar]
      exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    · exact (Submodule.map_le_iff_le_comap.1 (map_conjCopy_null₀ σ G m0 i hk)).trans
        (Submodule.comap_mono le_sup_right)
  have h2 : (Submodule.span K {bar p depthTwo K (X 0) ^ (n + 1)} ⊔ null₀ p K 2 kP (relOne σ G m0 i)) *
      weightedDegreeLE p depthTwo K 1 kP ≤ ((Submodule.span K {bar p (depConj d) K (X (0, i)) ^ (n + 1)} ⊔
        null₀ p K 2 k (relConj σ G m0)) * weightedDegreeLE p (depConj d) K 1 kP).comap (conjCopy K i).toLinearMap :=
    Submodule.mul_le.2 fun u hu v hv => by
      rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
      exact Submodule.mul_mem_mul (h1 hu) (conjCopy_dLe (ω := 1) i hv)
  exact h2 hP

end conj

theorem prod_conjugates_mem_firstStage : ConjugateProductNonvanishing := by
  intro a N d k p _ R _ σ G m0 z τx hτ hk hP
  classical
  choose P hP1 hP2 hP3 hP4 using hP
  have hkP : n0 a N + 1 ≤ kP a N := by unfold kP; omega
  have hdkR : (d : ℝ) * kP a N ≤ k := by
    have : d * kP a N ≤ k := (Nat.mul_le_mul_right (kP a N) (by omega : d ≤ 2 * d)).trans hk
    exact_mod_cast this
  have h2dkR : (d : ℝ) * (2 * kP a N) ≤ k := by
    have : d * (2 * kP a N) ≤ k := by rw [← mul_assoc, mul_comm d 2]; exact hk
    exact_mod_cast this
  refine ⟨∏ i, conjCopy (Kb p) i (P i), ?_, ?_⟩
  · have hdeg : ∏ i, conjCopy (Kb p) i (P i) ∈ weightedDegreeLE p (depConj d) (Kb p) 1 k := by
      refine dLe_of_le (prod_mem_dLe _ _ (fun _ => (kP a N : ℝ)) fun i _ => conjCopy_dLe (ω := 1) i (hP1 i)) ?_
      simpa using hdkR
    have hwt : ∏ i, conjCopy (Kb p) i (P i) ∈
        weightedDegreeLE p (depConj d) (Kb p) (fun q => τx * wt a q.1) (d * n0 a N * τx) := by
      refine dLe_of_le (prod_mem_dLe _ _ (fun _ => τx * (n0 a N : ℝ)) fun i _ =>
        conjCopy_dLe (ω := fun q => τx * wt a q.1) i (dLe_smul_weight hτ (hP2 i))) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by ring)
    have hmain : ∏ i, conjCopy (Kb p) i (P i) ∈
        (Submodule.span (Kb p) {(∏ i : Fin d, bar p (depConj d) (Kb p) (X (0, i))) ^ (n0 a N + 1)} ⊔
          null₀ p (Kb p) 2 k (relConj σ G m0)) * weightedDegreeLE p (depConj d) (Kb p) 1 k := by
      have hA : ∀ i : Fin d, Submodule.span (Kb p) {bar p (depConj d) (Kb p) (X (0, i)) ^ (n0 a N + 1)} ≤
          weightedDegreeLE p (depConj d) (Kb p) 1 ((n0 a N + 1 : ℕ) : ℝ) := by
        intro i
        rw [Submodule.span_le, Set.singleton_subset_iff]
        have hx : bar p (depConj d) (Kb p) (X (0, i)) ∈ weightedDegreeLE p (depConj d) (Kb p) 1 ((1 : ℕ) : ℝ) :=
          PowerLocus.dLe_of_dEq (bar_mem_dEq (fun _ => by norm_num) (isHomogeneous_X _ _))
        simpa using dLe_pow hx (n0 a N + 1)
      have hy := fun i : Fin d => conjCopy_mem σ G m0 (n0 a N) k (kP a N)
        ((Nat.le_mul_of_pos_left (kP a N) (by have := i.pos; omega : 0 < 2 * d)).trans hk) i (hP3 i)
      have hc : ∀ i : Fin d, conjCopy (Kb p) i (P i) ∈ weightedDegreeLE p (depConj d) (Kb p) 1 (kP a N : ℝ) :=
        fun i => conjCopy_dLe (ω := 1) i (hP1 i)
      have h0 : (0 : ℝ) ≤ kP a N := Nat.cast_nonneg _
      have hβ1 : ((n0 a N + 1 : ℕ) : ℝ) + kP a N ≤ 2 * kP a N := by
        have : ((n0 a N + 1 : ℕ) : ℝ) ≤ kP a N := by exact_mod_cast hkP
        linarith
      have key := (prod_mem_sup _ _ _ hβ1 (by linarith : (kP a N : ℝ) ≤ 2 * kP a N)
        (by linarith : (kP a N : ℝ) ≤ 2 * kP a N) hA hy hc Finset.univ).2
      rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
      exact SetLike.le_def.1 (sup_le
        (Submodule.mul_le.2 fun u hu v hv => Submodule.mul_mem_mul (Submodule.mem_sup_left hu) (dLe_mono hdkR hv))
        (Submodule.mul_le.2 fun u hu v hv => Submodule.mul_mem_mul (Submodule.mem_sup_right hu)
          (dLe_mono h2dkR hv))) key
    simp only [null, bot_sup_eq, sup_bot_eq]
    exact Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hdeg, hwt⟩, Submodule.mem_iInf _ |>.2 fun _ => hmain⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [ev_conjCopy]; exact hP4 i

end AbcNumberFields.D
