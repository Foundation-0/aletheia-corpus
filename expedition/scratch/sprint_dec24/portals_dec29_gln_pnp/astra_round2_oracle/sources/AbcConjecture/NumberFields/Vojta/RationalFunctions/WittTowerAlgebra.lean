module
public import AbcConjecture.NumberFields.Vojta.RationalFunctions.Statement
public import AbcConjecture.NumberFields.SharpDiscriminant.ProductFormula.ThreeStepElimination
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Elimination.PowerSubstitution
public import AbcConjecture.Foundations.WittJets.WittPolynomials.HopfTaylorExpansion

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.V.Rational.StagesAlgebraBasic
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.SharpDiscriminant.Rat AbcNumberFields.SharpDiscriminant.Master

section bars
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

def botVar (m : ℕ) (l : ι) : Var fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem uni_coeff_zero_succ (m : ℕ) (l : ι) :
    (uni p (fun _ : ι => m + 1) K l).coeff 0 = X (botVar m l) := by
  simp only [uni, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  rfl

theorem bar_X_succ (m : ℕ) (l : ι) :
    bar p (fun _ : ι => m + 1) K (X l) = X (botVar m l) ^ p ^ m := by
  rw [bar, aeval_X, uni_coeff_zero_succ, Nat.add_sub_cancel]

theorem cast_pow_mul_varDegree_botVar (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * dv p (botVar m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [dv, botVar, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem coeff_zero_pow_mem_null₀ (m : ℕ) {κ : Type} (r : Pt p κ (O K fun _ : ι => m + 1)) (k : ℕ) (i : κ)
    (hk : 1 ≤ k) : (r i).coeff 0 ^ p ^ m ∈ null₀ p K (m + 1) k r := by
  have hd : deg p (1 : κ → ℝ)
      (Finsupp.single (botVar m i) (p ^ m)) = 1 := by
    rw [deg, Finsupp.weight_single, nsmul_eq_mul]
    exact cast_pow_mul_varDegree_botVar m 1 i
  have hs : ∀ a ∈ (X (botVar m i) ^ p ^ m :
      O K fun _ : κ => m + 1).support, a = Finsupp.single (botVar m i) (p ^ m) := by
    intro a ha
    rw [X_pow_eq_monomial] at ha
    exact Finset.mem_singleton.1 (support_monomial_subset ha)
  refine Submodule.mem_map.2 ⟨X (botVar m i) ^ p ^ m, Submodule.mem_inf.2 ⟨mem_dGe.2 fun a ha => ?_, mem_dLe.2 fun a ha => ?_⟩, ?_⟩
  · rw [hs a ha, hd]
  · rw [hs a ha, hd]
    exact_mod_cast hk
  · change ev K (fun _ : κ => m + 1) r (X (botVar m i) ^ p ^ m) = (r i).coeff 0 ^ p ^ m
    rw [map_pow, ev, aeval_X]
    try rfl

theorem bar_mem_dLe_mul_totalDegree (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ) (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    bar p (fun _ : ι => m + 1) K F ∈ weightedDegreeLE p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine mem_dLe.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := Elimination.exists_of_mem_support
    (f := fun l => botVar m l) (e := fun _ => p ^ m)
    (fun l => bar_X_succ m l) hb
  have hw : deg p τ (Elimination.up (fun l => botVar m l)
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    Elimination.weight_up (fun l => cast_pow_mul_varDegree_botVar m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht
end bars

section frobenius
variable {p : ℕ} [Fact p.Prime]

def botPow (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem botPow_apply (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    botPow R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem botPow_eval₂_uni {ι γ : Type} (m : ℕ) (y : γ → ι) (P : MvPolynomial γ (WittVector p K)) :
    botPow (O K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => uni p (fun _ : ι => m + 1) K (y l)) P) =
      bar p (fun _ : ι => m + 1) K (rename y (map (botPow K m) P)) := by
  have h : (botPow (O K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => uni p (fun _ : ι => m + 1) K (y l)) =
      (bar p (fun _ : ι => m + 1) K).toRingHom.comp ((rename y).toRingHom.comp (map (botPow K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, botPow_apply, WittVector.map_coeff, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, bar, aeval_C, MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', botPow_apply, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, bar, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

theorem denBar_eq_bar {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    denBar p K (m + 1) (β := β) den = bar p _ K (rename Sum.inl (map (botPow K m) den)) := by
  rw [← botPow_eval₂_uni m Sum.inl den, botPow_apply, denBar, wittEval, MvPolynomial.algebraMap_eq, Nat.add_sub_cancel,
    coe_eval₂Hom]

theorem xBar_eq_bar {α β : Type} (n : ℕ) (a : α) : xBar p K n (β := β) a = bar p _ K (X (.inl a)) := by
  rw [xBar, bar, aeval_X]

theorem bar_rel_mem_null₀ {ι κ γ : Type} (m k : ℕ) (hk : 1 ≤ k) (Rel : κ → MvPolynomial γ (WittVector p K))
    (y : κ → γ → ι) (q : κ) :
    bar p (fun _ : ι => m + 1) K (rename (y q) (map (botPow K m) (Rel q))) ∈
      null₀ p K (m + 1) k
        (fun q => eval₂ (WittVector.map C) (fun l => uni p (fun _ : ι => m + 1) K (y q l)) (Rel q)) := by
  rw [← botPow_eval₂_uni, botPow_apply]
  exact coeff_zero_pow_mem_null₀ m _ k q hk

theorem totalDegree_map_le {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (P : MvPolynomial γ R) :
    (map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem bar_X_mem_dLe {ι : Type} (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    bar p (fun _ : ι => m + 1) K (X l) ∈ weightedDegreeLE p _ K τ (τ l) := by
  have h := bar_mem_dLe_mul_totalDegree (p := p) (K := K) m (X l) τ (τ l) hl (fun l' hl' => by
    rw [vars_X, Finset.mem_singleton] at hl'
    rw [hl'])
  rwa [totalDegree_X, Nat.cast_one, mul_one] at h
end frobenius

section pull
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem pull_C {σ ι : Type} (n : ℕ) (e : σ → ι) (c : K) : pull p K n e (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq]
  exact (pull p K n e).commutes c

theorem map_pull_uni {σ ι : Type} (n : ℕ) (e : σ → ι) (l : σ) :
    WittVector.map (pull p K n e).toRingHom (uni p (fun _ : σ => n) K l) = uni p (fun _ : ι => n) K (e l) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · have hX : (uni p (fun _ : σ => n) K l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [uni, WittVector.coeff_mk, h, ↓reduceDIte]
    rw [hX, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, pull]
    exact ev_X _ _
  · simp only [uni, WittVector.coeff_mk, h, ↓reduceDIte, map_zero]

theorem map_pull_eval₂ {σ ι γ : Type} (n : ℕ) (e : σ → ι) (y : γ → σ) (P : MvPolynomial γ (WittVector p K)) :
    WittVector.map (pull p K n e).toRingHom
        (eval₂ (WittVector.map C) (fun l => uni p (fun _ : σ => n) K (y l)) P) =
      eval₂ (WittVector.map C) (fun l => uni p (fun _ : ι => n) K (e (y l))) P := by
  rw [eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun w => ?_
    ext j
    simp only [RingHom.coe_comp, Function.comp_apply, WittVector.map_coeff, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, pull_C]
  · funext l
    exact map_pull_uni n e (y l)
end pull

section products
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem prod_mem_dLe {ι' : Type} {ω : ι → ℝ} (S : Finset ι') (f : ι' → O K dep) (b : ι' → ℝ)
    (h : ∀ i ∈ S, f i ∈ weightedDegreeLE p dep K ω (b i)) : ∏ i ∈ S, f i ∈ weightedDegreeLE p dep K ω (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact one_mem_dLe le_rfl
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact dLe_mul (h j (Finset.mem_insert_self j S)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem prod_sub_prod_mem {ι' : Type} {M : Submodule K (O K dep)} (S : Finset ι') (f g : ι' → O K dep) {c s : ℝ}
    (hc : 0 ≤ c) (hf : ∀ i ∈ S, f i ∈ weightedDegreeLE p dep K 1 c) (hg : ∀ i ∈ S, g i ∈ weightedDegreeLE p dep K 1 c)
    (hfg : ∀ i ∈ S, f i - g i ∈ M * weightedDegreeLE p dep K 1 s) :
    ∏ i ∈ S, f i - ∏ i ∈ S, g i ∈ M * weightedDegreeLE p dep K 1 (s + S.card * c) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hf' : ∀ i ∈ S, f i ∈ weightedDegreeLE p dep K 1 c := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hg' : ∀ i ∈ S, g i ∈ weightedDegreeLE p dep K 1 c := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hfg' : ∀ i ∈ S, f i - g i ∈ M * weightedDegreeLE p dep K 1 s := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have hgS : ∏ i ∈ S, g i ∈ weightedDegreeLE p dep K 1 (S.card * c) := by
      have := prod_mem_dLe S g (fun _ => c) hg'
      rwa [Finset.sum_const, nsmul_eq_mul] at this
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have e : f j * ∏ i ∈ S, f i - g j * ∏ i ∈ S, g i =
        (∏ i ∈ S, f i - ∏ i ∈ S, g i) * f j + (f j - g j) * ∏ i ∈ S, g i := by ring
    rw [e]
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    refine add_mem ?_ ?_
    · refine mem_mul_dLe_of_le le_rfl ?_ (mul_mem_mul_dLe (ih hf' hg' hfg') (hf j (Finset.mem_insert_self j S)))
      push_cast
      linarith
    · refine mem_mul_dLe_of_le le_rfl ?_ (mul_mem_mul_dLe (hfg j (Finset.mem_insert_self j S)) hgS)
      push_cast
      linarith

theorem pow_sub_pow_mem {M : Submodule K (O K dep)} {x y : O K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ weightedDegreeLE p dep K 1 c)
    (hy : y ∈ weightedDegreeLE p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) : x ^ E - y ^ E ∈ M * weightedDegreeLE p dep K 1 (2 * E * c) := by
  rw [← (Commute.all x y).geom_sum₂_mul E, mul_comm (∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i))]
  refine Submodule.mul_mem_mul hxy (Submodule.sum_mem _ fun i hi => ?_)
  have hi' : i ≤ E := (Finset.mem_range.1 hi).le
  refine dLe_mono_right ?_ (dLe_mul (dLe_pow hx i) (dLe_pow hy (E - 1 - i)))
  have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
  have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
  linarith

theorem span_singleton_mul_le {M : Submodule K (O K dep)} {y : O K dep} {s t : ℝ} (hy : y ∈ M * weightedDegreeLE p dep K 1 s) :
    Submodule.span K {y} * weightedDegreeLE p dep K 1 t ≤ M * weightedDegreeLE p dep K 1 (s + t) := by
  refine Submodule.mul_le.2 fun a ha b hb => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ c (mul_mem_mul_dLe hy hb)

theorem prod_update_eq {ι' : Type} [Fintype ι'] [DecidableEq ι'] (g z : ι' → O K dep) (j : ι') (y : O K dep) :
    ∏ i, g i * Function.update z j y i = y * ∏ i, g i * Function.update z j 1 i := by
  have h1 : ∀ y' : O K dep,
      ∏ i, g i * Function.update z j y' i = g j * y' * ∏ i ∈ Finset.univ.erase j, g i * z i := by
    intro y'
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h1 y, h1 1]
  ring

theorem prod_mem_sup_mul_aux {ι' : Type} [Fintype ι'] [DecidableEq ι'] (V : ι' → Submodule K (O K dep))
    (N Z : Submodule K (O K dep)) (g : ι' → O K dep) {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ weightedDegreeLE p dep K 1 c₁) (hg : ∀ i, g i ∈ weightedDegreeLE p dep K 1 c₂)
    (hZ : ∀ q : ι' → O K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z) (S : Finset ι') :
    ∀ z : ι' → O K dep, (∀ i, z i ∈ weightedDegreeLE p dep K 1 c₁) → (∀ i ∈ S, z i ∈ (V i ⊔ N) * weightedDegreeLE p dep K 1 c) →
      (∀ i ∉ S, z i ∈ V i) →
      ∏ i, g i * z i ∈ (Z ⊔ N) * weightedDegreeLE p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
  have hA : (0 : ℝ) ≤ Fintype.card ι' * (c₁ + c₂) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  induction S using Finset.induction_on with
  | empty =>
    intro z _ _ hz
    refine mem_mul_dLe_of_mem (by simpa using hA) (Submodule.mem_sup_left (hZ z fun i => hz i ?_))
    exact Finset.notMem_empty i
  | insert j S hj ih =>
    intro z hz₁ hzS hzV
    have hφ : ∏ i, g i * Function.update z j 1 i ∈ weightedDegreeLE p dep K 1 (Fintype.card ι' * (c₁ + c₂)) := by
      have := prod_mem_dLe Finset.univ (fun i => g i * Function.update z j 1 i) (fun _ => c₂ + c₁) fun i _ => by
        refine dLe_mul (hg i) ?_
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self]
          exact one_mem_dLe hc₁
        · rw [Function.update_of_ne hij]
          exact hz₁ i
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      rwa [add_comm c₂] at this
    have hcard : ((insert j S).card : ℝ) = S.card + 1 := by
      rw [Finset.card_insert_of_notMem hj]
      push_cast
      ring
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    have key : z j * ∏ i, g i * Function.update z j 1 i ∈
        (Z ⊔ N) * weightedDegreeLE p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)) := by
      refine Submodule.mul_induction_on (C := fun y => y * ∏ i, g i * Function.update z j 1 i ∈
          (Z ⊔ N) * weightedDegreeLE p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)))
        (hzS j (Finset.mem_insert_self j S)) (fun v hv b hb => ?_) (fun x y hx hy => ?_)
      · obtain ⟨v₁, hv₁, n₁, hn₁, rfl⟩ := Submodule.mem_sup.1 hv
        have e : (v₁ + n₁) * b * ∏ i, g i * Function.update z j 1 i =
            (v₁ * ∏ i, g i * Function.update z j 1 i) * b + (n₁ * ∏ i, g i * Function.update z j 1 i) * b := by
          ring
        rw [e]
        refine add_mem ?_ ?_
        · have h1 : v₁ * ∏ i, g i * Function.update z j 1 i ∈
              (Z ⊔ N) * weightedDegreeLE p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
            rw [← prod_update_eq]
            refine ih (Function.update z j v₁) (fun i => ?_) (fun i hi => ?_) (fun i hi => ?_)
            · by_cases hij : i = j
              · subst hij
                rw [Function.update_self]
                exact hV i hv₁
              · rw [Function.update_of_ne hij]
                exact hz₁ i
            · have hij : i ≠ j := fun h => hj (h ▸ hi)
              rw [Function.update_of_ne hij]
              exact hzS i (Finset.mem_insert_of_mem hi)
            · by_cases hij : i = j
              · subst hij
                rw [Function.update_self]
                exact hv₁
              · rw [Function.update_of_ne hij]
                exact hzV i fun h => hi ((Finset.mem_insert.1 h).resolve_left hij)
          refine mem_mul_dLe_of_le le_rfl ?_ (mul_mem_mul_dLe h1 hb)
          rw [hcard]
          linarith
        · have h2 : n₁ * ∏ i, g i * Function.update z j 1 i ∈
              (Z ⊔ N) * weightedDegreeLE p dep K 1 (Fintype.card ι' * (c₁ + c₂)) :=
            mem_mul_dLe_of_le le_sup_right le_rfl (Submodule.mul_mem_mul hn₁ hφ)
          refine mem_mul_dLe_of_le le_rfl ?_ (mul_mem_mul_dLe h2 hb)
          rw [hcard]
          linarith
      · rw [add_mul]
        exact add_mem hx hy
    have e : ∏ i, g i * z i = z j * ∏ i, g i * Function.update z j 1 i := by
      rw [← prod_update_eq, Function.update_eq_self]
    rw [e]
    exact key

theorem prod_mem_sup_mul {ι' : Type} [Fintype ι'] [DecidableEq ι'] (V : ι' → Submodule K (O K dep))
    (N Z : Submodule K (O K dep)) (g z : ι' → O K dep) {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ weightedDegreeLE p dep K 1 c₁) (hg : ∀ i, g i ∈ weightedDegreeLE p dep K 1 c₂)
    (hZ : ∀ q : ι' → O K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z)
    (hz : ∀ i, z i ∈ (V i ⊔ N) * weightedDegreeLE p dep K 1 c) (hz₁ : ∀ i, z i ∈ weightedDegreeLE p dep K 1 c₁) :
    ∏ i, g i * z i ∈ (Z ⊔ N) * weightedDegreeLE p dep K 1 (Fintype.card ι' * (c + c₁ + c₂)) := by
  have h := prod_mem_sup_mul_aux V N Z g hc hc₁ hc₂ hV hg hZ Finset.univ z hz₁ (fun i _ => hz i)
    (fun i hi => absurd (Finset.mem_univ i) hi)
  rw [Finset.card_univ] at h
  refine mem_mul_dLe_of_le le_rfl (le_of_eq ?_) h
  ring
end products

end AbcNumberFields.V.Rational.StagesAlgebraBasic
