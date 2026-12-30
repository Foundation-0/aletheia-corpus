module
public import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.FirstStageHypotheses
public import AbcConjecture.Foundations.WittJets.WittPolynomials.PowerLocus.MonomialFactors

@[expose] public section

noncomputable section
namespace AbcNumberFields.BinaryForm.AlgebraAtPrime
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.BinaryForm

namespace FirstStageOf

section general
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem mem_dLe_of_le {x y : ℝ} {Q : O K dep} (hQ : Q ∈ weightedDegreeLE p dep K ω x) (h : x ≤ y) : Q ∈ weightedDegreeLE p dep K ω y :=
  mem_dLe.2 fun a ha => (mem_dLe.1 hQ a ha).trans h

theorem one_mem_dLe : (1 : O K dep) ∈ weightedDegreeLE p dep K ω 0 := by
  simpa using dLe_pow (Submodule.zero_mem (weightedDegreeLE p dep K ω 0)) 0

theorem dLe_mul_dLe_le (x y : ℝ) : weightedDegreeLE p dep K ω x * weightedDegreeLE p dep K ω y ≤ weightedDegreeLE p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => dLe_mul ha hb

theorem mem_mul_of_le {M M' N N' : Submodule K (O K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : O K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem dLe_mono {x y : ℝ} (h : x ≤ y) : weightedDegreeLE p dep K ω x ≤ weightedDegreeLE p dep K ω y := fun _ hQ => mem_dLe_of_le hQ h

theorem mul_mem_mul_dLe_right (M : Submodule K (O K dep)) {x y : ℝ} {P Q : O K dep}
    (hP : P ∈ M * weightedDegreeLE p dep K ω x) (hQ : Q ∈ weightedDegreeLE p dep K ω y) : P * Q ∈ M * weightedDegreeLE p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * weightedDegreeLE p dep K ω x * weightedDegreeLE p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact mem_mul_of_le le_rfl (dLe_mul_dLe_le x y) h1

theorem mul_mem_mul_dLe_left (M : Submodule K (O K dep)) {x y : ℝ} {P Q : O K dep}
    (hP : P ∈ weightedDegreeLE p dep K ω x) (hQ : Q ∈ M * weightedDegreeLE p dep K ω y) : P * Q ∈ M * weightedDegreeLE p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact mul_mem_mul_dLe_right M hQ hP

theorem mul_mem_mul_mul_dLe (A B : Submodule K (O K dep)) {x y : ℝ} {P Q : O K dep}
    (hP : P ∈ A * weightedDegreeLE p dep K ω x) (hQ : Q ∈ B * weightedDegreeLE p dep K ω y) : P * Q ∈ (A * B) * weightedDegreeLE p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * weightedDegreeLE p dep K ω x * (B * weightedDegreeLE p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact mem_mul_of_le le_rfl (dLe_mul_dLe_le x y) h1

theorem mem_mul_dLe_mono (M : Submodule K (O K dep)) {x y : ℝ} {P : O K dep} (hP : P ∈ M * weightedDegreeLE p dep K ω x)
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

theorem prod_mem_mul_dLe_sup {α : Type} [DecidableEq α] (M : Submodule K (O K dep)) (A : α → Submodule K (O K dep))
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
    refine ⟨Submodule.mul_le.2 fun x hx z hz => mem_dLe_of_le (dLe_mul (hA j hx) (ihA hz)) (by push_cast; linarith),
      ?_⟩
    obtain ⟨x1, hx1, x2, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨y1, hy1, y2, hy2, hyy⟩ := Submodule.mem_sup.1 (hy j)
    have hx1d : x1 ∈ weightedDegreeLE p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v hv => dLe_mul (ihA hu) hv) hx1
    have e1 : y j * (x1 + x2) = y1 * x1 + y2 * x1 + y j * x2 := by rw [← hyy]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_)
    · exact mem_mul_dLe_mono _ (mul_mem_mul_mul_dLe _ _ hy1 hx1) (by push_cast; linarith)
    · exact mem_mul_dLe_mono _ (mul_mem_mul_dLe_right M hy2 hx1d)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left hβ1 hn])
    · exact mem_mul_dLe_mono _ (mul_mem_mul_dLe_left M (hc j) hx2) (by push_cast; nlinarith)

theorem aeval_monomial_fin_two (U : Fin 2 → O K dep) (s : Fin 2 →₀ ℕ) (c : K) :
    aeval U (monomial s c) = c • (U 0 ^ s 0 * U 1 ^ s 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two, Algebra.smul_def]

theorem add_le_of_mem_support {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.totalDegree ≤ δ) {s : Fin 2 →₀ ℕ}
    (hs : s ∈ h.support) : s 0 + s 1 ≤ δ := by
  have := le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
  omega

theorem aeval_mem_dLe {e : ℝ} (he : 0 ≤ e) (U : Fin 2 → O K dep) (hU : ∀ i, U i ∈ weightedDegreeLE p dep K ω e)
    (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    aeval U h ∈ weightedDegreeLE p dep K ω (δ * e) := by
  rw [h.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial_fin_two]
  refine Submodule.smul_mem _ _ (mem_dLe_of_le (dLe_mul (dLe_pow (hU 0) _) (dLe_pow (hU 1) _)) ?_)
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast add_le_of_mem_support hh hs
  nlinarith [mul_le_mul_of_nonneg_right h2 he]

end general

theorem map_aeval_eq {K σ τ B : Type} [Field K] [CommRing B] [Algebra K B] (φ : MvPolynomial σ K →ₐ[K] B)
    (x : τ → MvPolynomial σ K) (h : MvPolynomial τ K) : φ (aeval x h) = aeval (fun i => φ (x i)) h := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem map_mem_map_mul {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) {M N : Submodule K A} {x : A} (hx : x ∈ M * N) :
    f x ∈ M.map f.toLinearMap * N.map f.toLinearMap := by
  rw [← Submodule.map_mul]; exact Submodule.mem_map_of_mem hx

section copies
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem bar_X_mem_dLe {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (y : ι) :
    bar p (fun _ : ι => m + 1) K (X y) ∈ weightedDegreeLE p (fun _ : ι => m + 1) K 1 1 := by
  simpa using PowerLocus.dLe_of_dEq (bar_mem_dEq (p := p) (dep := fun _ : ι => m + 1) (K := K)
    (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X K y))

variable (p K) in
def flatParts (r m k G : ℕ) (c γ : ℝ) (τ : Letter r → ℝ) (ρ : Fin 5 → MvPolynomial (Letter r) (WittVector p K)) :
    Set (O K (depOne r m)) :=
  {Q | Q ∈ (Submodule.span K {barVar p K r m Letter.lead ^ G} ⊔ relIdealOne p K r m k ρ) *
      weightedDegreeLE p (depOne r m) K 1 c ∧ Q ∈ weightedDegreeLE p (depOne r m) K 1 c ∧ Q ∈ weightedDegreeLE p (depOne r m) K τ γ}

theorem mem_sup_of_first {r m k G g : ℕ} {c γ κ : ℝ} {τ : Letter r → ℝ}
    {ρ : Fin 5 → MvPolynomial (Letter r) (WittVector p K)} {y β : O K (depOne r m)}
    (hβ : β ∈ weightedDegreeLE p (depOne r m) K 1 1) {n : ℕ} (Pt A : Fin n → O K (depOne r m))
    (h1 : y - ∑ j, β ^ g * Pt j * A j ∈ relIdealOne p K r m k ρ * weightedDegreeLE p (depOne r m) K 1 c)
    (h2 : ∀ j, A j ∈ weightedDegreeLE p (depOne r m) K 1 κ ∧ Pt j ∈ flatParts p K r m k G c γ τ ρ) :
    y ∈ Submodule.span K (flatParts p K r m k G c γ τ ρ) * weightedDegreeLE p (depOne r m) K 1 (g + κ) ⊔
      relIdealOne p K r m k ρ * weightedDegreeLE p (depOne r m) K 1 c := by
  rw [← sub_add_cancel y (∑ j, β ^ g * Pt j * A j)]
  refine add_mem (Submodule.mem_sup_right h1) (Submodule.mem_sup_left (Submodule.sum_mem _ fun j _ => ?_))
  rw [show β ^ g * Pt j * A j = Pt j * (β ^ g * A j) by ring]
  exact Submodule.mul_mem_mul (Submodule.subset_span (h2 j).2)
    (mem_dLe_of_le (dLe_mul (dLe_pow hβ g) (h2 j).1) (by simp))

theorem bar_aeval_mem_dLe {r m δ : ℕ} (f : MvPolynomial (Fin 2) K) (hf : f.totalDegree ≤ δ) :
    bar p (depOne r m) K (aeval ![X Letter.numer, X Letter.denom] f) ∈ weightedDegreeLE p (depOne r m) K 1 ((δ : ℝ) * 1) := by
  rw [map_aeval_eq]
  refine aeval_mem_dLe zero_le_one _ (fun j => ?_) f δ hf
  fin_cases j
  · exact bar_X_mem_dLe m Letter.numer
  · exact bar_X_mem_dLe m Letter.denom

theorem copy_first (hRen : CopyMapFacts) (d r m A : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    copyMap p K d r m i (barVar p K r m Letter.numer ^ A *
        bar p (depOne r m) K (aeval ![X Letter.numer, X Letter.denom] (h i))) =
      bar p (depConj d r m) K (firstFactor K d r A h i) := by
  have e1 : barVar p K r m Letter.numer ^ A * bar p (depOne r m) K (aeval ![X Letter.numer, X Letter.denom] (h i)) =
      bar p (depOne r m) K (X Letter.numer ^ A * aeval ![X Letter.numer, X Letter.denom] (h i)) := by
    rw [map_mul, map_pow]; rfl
  rw [e1, (hRen p K d r m 0 (fun _ _ => 0) i).2.1, firstFactor, binFormAt, map_mul, map_pow, rename_X,
    map_aeval_eq]
  congr 3
  congr 1
  funext j
  fin_cases j <;> simp

end copies

section copies2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem map_copy_dLe_le (hRen : CopyMapFacts) (d r m : ℕ) (i : Fin d) (x : ℝ) :
    (weightedDegreeLE p (depOne r m) K 1 x).map (copyMap p K d r m i).toLinearMap ≤ weightedDegreeLE p (depConj d r m) K 1 x :=
  Submodule.map_le_iff_le_comap.2 fun Q hQ => (hRen p K d r m 0 (fun _ _ => 0) i).2.2 1 x Q hQ

theorem copy_mem_sup (hRen : CopyMapFacts) (d r m k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (Letter r) (WittVector p K))
    (i : Fin d) (S : Set (O K (depOne r m))) (a b : ℝ) {x : O K (depOne r m)}
    (hx : x ∈ Submodule.span K S * weightedDegreeLE p (depOne r m) K 1 a ⊔ relIdealOne p K r m k (ρ i) * weightedDegreeLE p (depOne r m) K 1 b) :
    copyMap p K d r m i x ∈ Submodule.span K ((copyMap p K d r m i).toLinearMap '' S) * weightedDegreeLE p (depConj d r m) K 1 a ⊔
      relIdealConj p K d r m k ρ * weightedDegreeLE p (depConj d r m) K 1 b := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · have := map_mem_map_mul (copyMap p K d r m i) hu
    rw [Submodule.map_span] at this
    exact mem_mul_of_le le_rfl (map_copy_dLe_le hRen d r m i a) this
  · exact mem_mul_of_le (hRen p K d r m k ρ i).1 (map_copy_dLe_le hRen d r m i b) (map_mem_map_mul _ hv)

theorem copy_mem_lead (hRen : CopyMapFacts) (d r m k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (Letter r) (WittVector p K))
    (i : Fin d) (G : ℕ) (x : ℝ) {Q : O K (depOne r m)}
    (hQ : Q ∈ (Submodule.span K {barVar p K r m Letter.lead ^ G} ⊔ relIdealOne p K r m k (ρ i)) *
      weightedDegreeLE p (depOne r m) K 1 x) :
    copyMap p K d r m i Q ∈ (Submodule.span K {bar p (depConj d r m) K (X (Letter.lead, i)) ^ G} ⊔
      relIdealConj p K d r m k ρ) * weightedDegreeLE p (depConj d r m) K 1 x := by
  refine mem_mul_of_le ?_ (map_copy_dLe_le hRen d r m i x) (map_mem_map_mul (copyMap p K d r m i) hQ)
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  refine sup_le_sup (le_of_eq ?_) (hRen p K d r m k ρ i).1
  rw [AlgHom.toLinearMap_apply, map_pow, barVar, (hRen p K d r m k ρ i).2.1, rename_X]

omit [Fact p.Prime] in
theorem mem_null_succ {ι κ φ : Type} {n k : ℕ} {rr : Pt p κ (O K fun _ : ι => n)}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → O K fun _ : ι => n} {j : ℕ} {x : O K fun _ : ι => n}
    (h1 : x ∈ weightedDegreeLE p (fun _ : ι => n) K 1 k) (h2 : x ∈ weightedDegreeLE p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ null₀ p K n k rr ⊔ AbcNumberFields.null p K n k rr τ γ U j) *
      weightedDegreeLE p (fun _ : ι => n) K 1 k) :
    x ∈ AbcNumberFields.null p K n k rr τ γ U (j + 1) := by
  rw [AbcNumberFields.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem prod_mem_stage_one {d r m k : ℕ} (ρ : Fin d → Fin 5 → MvPolynomial (Letter r) (WittVector p K))
    (τ : Letter r → ℝ) (γ : ℕ → ℝ) (E : ℕ → ℕ) {c γ₀ : ℝ} (hk : d * (E 0 + c) ≤ (k : ℝ))
    (hγ : d * γ₀ ≤ γ 0) (g : Fin d → O K (depConj d r m))
    (hg : ∀ i, g i ∈ weightedDegreeLE p (depConj d r m) K 1 c ∧ g i ∈ weightedDegreeLE p (depConj d r m) K (fun x => τ x.1) γ₀ ∧
      g i ∈ (Submodule.span K {bar p (depConj d r m) K (X (Letter.lead, i)) ^ E 0} ⊔ relIdealConj p K d r m k ρ) *
        weightedDegreeLE p (depConj d r m) K 1 c) :
    ∏ i, g i ∈ stageSpace p K d r m k ρ τ γ E 1 := by
  classical
  have hG : (0 : ℝ) ≤ E 0 := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i : Fin d, Submodule.span K {bar p (depConj d r m) K (X (Letter.lead, i)) ^ E 0} ≤
      weightedDegreeLE p (depConj d r m) K 1 (E 0 : ℝ) := fun i =>
    (Submodule.span_singleton_le_iff_mem _ _).2 (mem_dLe_of_le (dLe_pow (bar_X_mem_dLe m (Letter.lead, i)) _) (by simp))
  have hy : ∀ i, g i ∈ Submodule.span K {bar p (depConj d r m) K (X (Letter.lead, i)) ^ E 0} *
        weightedDegreeLE p (depConj d r m) K 1 c ⊔ relIdealConj p K d r m k ρ * weightedDegreeLE p (depConj d r m) K 1 c := fun i => by
    rw [← Submodule.sup_mul]; exact (hg i).2.2
  have hP := (prod_mem_mul_dLe_sup (relIdealConj p K d r m k ρ) _ g (β := (E 0 : ℝ) + c)
    le_rfl (by linarith) (by linarith) hA hy (fun i => (hg i).1) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hU : ∏ i : Fin d, bar p (depConj d r m) K (X (Letter.lead, i)) ^ E 0 =
      (∏ i, bar p (depConj d r m) K (X (place r 0, i))) ^ E 0 := by
    rw [Finset.prod_pow]; rfl
  refine mem_null_succ (j := 0) ?_ ?_ fun f => ?_
  · refine mem_dLe_of_le (prod_mem_dLe _ g _ fun i _ => (hg i).1) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg hd0 hG]
  · refine mem_dLe_of_le (prod_mem_dLe _ g _ fun i _ => (hg i).2.1) ?_
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hγ
  · obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 hP
    rw [← huv]
    refine add_mem (mem_mul_of_le ?_ (dLe_mono (by nlinarith [mul_nonneg hd0 hG])) hu)
      (mem_mul_of_le (le_sup_right.trans le_sup_left) (dLe_mono (by linarith)) hv)
    rw [Submodule.prod_span_singleton, hU]
    exact le_sup_left.trans le_sup_left

end copies2

theorem size_facts {q s l m κ d r : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    d * sizeBound 1 q r s l m κ ≤ sizeBound d q r s l m κ ∧
    2 * oneCap q r s l m κ + betaExp r s l m + κ + aExp q s l m ≤ sizeBound 1 q r s l m κ / 2 ∧
    leadExp s l m + 2 * oneCap q r s l m κ ≤ sizeBound 1 q r s l m κ := by
  have hB : stageExp 1 q s l m κ (1 + 1) ≤ stageExp d q s l m κ (d + 1) := by
    simp only [stageExp]
    refine Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by norm_num) (by omega : 1 + 1 ≤ d + 1)).trans
      (Nat.pow_le_pow_left (by omega) _))
  have hκ : κ ≤ stageExp 1 q s l m κ (1 + 1) := by
    simp only [stageExp, stepBase]
    rw [show (8 * 1) ^ (1 + 1) = 64 by norm_num]; omega
  have hlead : leadExp s l m ≤ aExp q s l m := by
    unfold aExp leadPow; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hbeta : betaExp r s l m ≤ r * clearExp s l m := by
    have h1 : betaExp r s l m ≤ r * (TT m * l) := by
      unfold betaExp
      calc TT m * ((r - 1) * l - (s + 1) * r) ≤ TT m * (r * l) :=
            Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right l (Nat.sub_le r 1)))
        _ = r * (TT m * l) := by ring
    have h2 : TT m * l ≤ clearExp s l m := by
      unfold clearExp degBound
      have e : 2 * TT m * (l + s) = TT m * l + (TT m * l + 2 * TT m * s) := by ring
      calc TT m * l ≤ 2 * TT m * (l + s) := by rw [e]; exact Nat.le_add_right _ _
        _ ≤ (m + 1) * (2 * TT m * (l + s)) := Nat.le_mul_of_pos_left _ (by omega)
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  set X₁ := leadPow q m + clearExp s l m + aExp q s l m + stageExp 1 q s l m κ (1 + 1) with hX₁
  have hr4 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have hbP : betaExp r s l m ≤ r ^ 4 * X₁ := hbeta.trans (Nat.mul_le_mul hr4 (by omega))
  have hXP : X₁ ≤ r ^ 4 * X₁ := Nat.le_mul_of_pos_left _ (by positivity)
  have hPq : r ^ 4 * X₁ ≤ q * (r ^ 4 * X₁) := Nat.le_mul_of_pos_left _ (by omega)
  have hS1 : sizeBound 1 q r s l m κ = 100 * (q * (r ^ 4 * X₁)) := by
    simp only [sizeBound, hX₁]; ring
  have hSd : sizeBound d q r s l m κ = 100 * d * q * r ^ 4 *
      (leadPow q m + clearExp s l m + aExp q s l m + stageExp d q s l m κ (d + 1)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hS1, hSd]
    have : X₁ ≤ leadPow q m + clearExp s l m + aExp q s l m + stageExp d q s l m κ (d + 1) := by omega
    calc d * (100 * (q * (r ^ 4 * X₁))) = 100 * d * q * r ^ 4 * X₁ := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  · unfold oneCap; rw [hS1]; omega
  · unfold oneCap; rw [hS1]; omega

end FirstStageOf

open FirstStageOf in
theorem firstStageOf : FirstStageOf := by
  intro _ _ _ _ _ _ _ _ hOne hIso hBeta hPsi hBar hRen q s l m κ d r k hd hq hr hl hk p _ _ L h δ hh τ hτ
  classical
  obtain ⟨hS, hS2, hS3⟩ := size_facts (s := s) (l := l) (m := m) (κ := κ) hd hq hr
  have hk1 : sizeBound 1 q r s l m κ ≤ k := (Nat.le_mul_of_pos_left _ hd).trans (hS.trans hk)
  set ρ := L.relations r (leadPow q m)
  set c : ℝ := 2 * (oneCap q r s l m κ : ℝ) with hc
  set γ₀ : ℝ := (aExp q s l m + degBound s l m) * pointWeight q r τ - betaExp r s l m * τ Letter.beta
  let y : Fin d → O (JetTheory.Kb p) (depOne r m) := fun i => barVar p _ r m Letter.numer ^ aExp q s l m *
    bar p (depOne r m) _ (aeval ![X Letter.numer, X Letter.denom] (h i))
  let S : Fin d → Set (O (JetTheory.Kb p) (depOne r m)) := fun i =>
    flatParts p (JetTheory.Kb p) r m k (leadExp s l m) c γ₀ τ (ρ i)
  have hone : ∀ i, y i ∈ Submodule.span _ (S i) * weightedDegreeLE p (depOne r m) _ 1 (betaExp r s l m + (κ : ℝ)) ⊔
      relIdealOne p _ r m k (ρ i) * weightedDegreeLE p (depOne r m) _ 1 c := by
    intro i
    obtain ⟨n, Pt, A, h1, h2⟩ := hOne hIso hBeta hPsi hBar q s l m κ r k hq hr hl hk1 p (JetTheory.Kb p) (L.lead i)
      (L.root i) (L.unitConst i 0) (L.unitConst i 1) (L.unitConst i 2) (L.lead_unit i) (L.root_distinct i)
      (L.const_unit i 0) (L.const_unit i 1) (L.const_unit i 2) (h i) (δ i) (hh i).1 (hh i).2.1 (hh i).2.2
    exact mem_sup_of_first (bar_X_mem_dLe m Letter.beta) Pt A h1
      fun j => ⟨(h2 j).1, (h2 j).2.2.2, (h2 j).2.1, (h2 j).2.2.1 τ hτ⟩
  have hdeg : ∀ i, y i ∈ weightedDegreeLE p (depOne r m) (JetTheory.Kb p) 1 (aExp q s l m + (κ : ℝ)) := by
    intro i
    refine mem_dLe_of_le (dLe_mul (dLe_pow (bar_X_mem_dLe m Letter.numer) _)
      (bar_aeval_mem_dLe (h i) (hh i).1.totalDegree_le)) ?_
    · have : ((δ i : ℕ) : ℝ) ≤ κ := by exact_mod_cast (hh i).2.1
      linarith
  have hcopy : ∀ i, copyMap p _ d r m i (y i) ∈
      Submodule.span _ ((copyMap p _ d r m i).toLinearMap '' S i) *
        weightedDegreeLE p (depConj d r m) _ 1 (betaExp r s l m + (κ : ℝ)) ⊔
      relIdealConj p _ d r m k ρ * weightedDegreeLE p (depConj d r m) _ 1 c := fun i =>
    copy_mem_sup hRen d r m k ρ i (S i) _ _ (hone i)
  have hF : bar p (depConj d r m) _ (stageForm (JetTheory.Kb p) d r (aExp q s l m) (stageExp d q s l m κ) h δ 0) =
      ∏ i, copyMap p _ d r m i (y i) := by
    rw [Finset.prod_congr rfl fun i _ => copy_first hRen d r m (aExp q s l m) h i, ← map_prod]
    congr 1
    simp [stageForm]
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hg0 : (0 : ℝ) ≤ betaExp r s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ aExp q s l m := Nat.cast_nonneg _
  have hκ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hAi : ∀ i, Submodule.span (JetTheory.Kb p) ((copyMap p _ d r m i).toLinearMap '' S i) ≤
      weightedDegreeLE p (depConj d r m) _ 1 c := fun i =>
    Submodule.span_le.2 (by rintro _ ⟨Q, hQ, rfl⟩; exact (hRen p _ d r m k ρ i).2.2 1 c Q hQ.2.1)
  have hP := (prod_mem_mul_dLe_sup (relIdealConj p _ d r m k ρ)
    (fun i => Submodule.span (JetTheory.Kb p) ((copyMap p _ d r m i).toLinearMap '' S i))
    (fun i => copyMap p _ d r m i (y i)) (β := c + betaExp r s l m + κ + aExp q s l m)
    (by linarith) (by linarith) (by linarith) hAi hcopy
    (fun i => (hRen p _ d r m k ρ i).2.2 1 _ _ (hdeg i)) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hAll : ∏ i, Submodule.span (JetTheory.Kb p) ((copyMap p _ d r m i).toLinearMap '' S i) ≤
      stageSpace p (JetTheory.Kb p) d r m k ρ τ (stageSize d q r s l m κ τ) (stageExp d q s l m κ) 1 := by
    rw [Submodule.prod_span]
    refine Submodule.span_le.2 fun z hz => ?_
    rw [Set.mem_finsetProd] at hz
    obtain ⟨g, hg, rfl⟩ := hz
    have hN : d * (leadExp s l m + 2 * oneCap q r s l m κ) ≤ k := (Nat.mul_le_mul_left d hS3).trans (hS.trans hk)
    refine prod_mem_stage_one ρ τ _ _ (c := c) (γ₀ := γ₀) ?_ le_rfl g fun i => ?_
    · show (d : ℝ) * ((leadExp s l m : ℕ) + c) ≤ k
      rw [hc]; exact_mod_cast hN
    · obtain ⟨Q, hQ, hQg⟩ := hg (Finset.mem_univ i)
      rw [← hQg]
      exact ⟨(hRen p _ d r m k ρ i).2.2 1 c Q hQ.2.1, (hRen p _ d r m k ρ i).2.2 τ γ₀ Q hQ.2.2,
        copy_mem_lead hRen d r m k ρ i _ _ hQ.1⟩
  have hN : d * (2 * oneCap q r s l m κ + betaExp r s l m + κ + aExp q s l m) ≤ sizeBound d q r s l m κ / 2 :=
    (Nat.mul_le_mul_left d hS2).trans ((Nat.mul_div_le_mul_div_assoc d _ 2).trans (Nat.div_le_div_right hS))
  have hR : (d : ℝ) * (c + betaExp r s l m + κ + aExp q s l m) ≤ ((sizeBound d q r s l m κ / 2 : ℕ) : ℝ) := by
    rw [hc]; exact_mod_cast hN
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 hP
  rw [hF, ← huv]
  refine add_mem (mem_mul_of_le (hAll.trans le_sup_left) (dLe_mono ?_) hu)
    (mem_mul_of_le le_sup_right (dLe_mono hR) hv)
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hd0) hR

end AbcNumberFields.BinaryForm.AlgebraAtPrime
