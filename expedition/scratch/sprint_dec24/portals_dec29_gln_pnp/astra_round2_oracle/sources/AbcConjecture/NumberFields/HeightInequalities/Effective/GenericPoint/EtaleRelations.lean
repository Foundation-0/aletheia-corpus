module
public import AbcConjecture.NumberFields.Vojta.EffectiveSharp.RationalAdjunction
public import AbcConjecture.NumberFields.Vojta.Effective.Bound.Lemmas
public import AbcConjecture.NumberFields.HeightInequalities.Effective.PolynomialBounds.PolynomialSizes
public import AbcConjecture.NumberFields.HeightInequalities.Effective.Size.LowestCoefficientVanishes

public section

noncomputable section
namespace AbcNumberFields.V.EffSharp.Adjunction
open AbcVojtaHyperbolicity MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities
open Fintype (card)

namespace EtaleRelativeOf

def paramSplit {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι (MvPolynomial π ℤ) :=
  sumAlgEquiv ℤ ι π (rename Sum.swap Q)

theorem subst_eq_map {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ) :
    subst p Q = map (aeval p).toRingHom (paramSplit Q) := by
  unfold subst paramSplit
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k hP =>
    simp only [map_mul, hP]
    congr 1
    rcases k with k | i <;> simp

theorem coeff_subst {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ) (m : ι →₀ ℕ) :
    (subst p Q).coeff m = aeval p ((paramSplit Q).coeff m) := by
  rw [subst_eq_map, coeff_map]
  rfl

theorem coeff_coeff_sumAlgEquiv {R S₁ S₂ : Type} [CommSemiring R] (V : MvPolynomial (S₁ ⊕ S₂) R)
    (β : S₁ →₀ ℕ) (γ : S₂ →₀ ℕ) :
    ((sumAlgEquiv R S₁ S₂ V).coeff β).coeff γ = V.coeff (Finsupp.sumElim β γ) := by
  simp [sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv]

theorem degree_sumElim {S₁ S₂ : Type} (β : S₁ →₀ ℕ) (γ : S₂ →₀ ℕ) :
    (Finsupp.sumElim β γ).degree = β.degree + γ.degree := by
  have hsplit : Finsupp.sumElim β γ = β.mapDomain Sum.inl + γ.mapDomain Sum.inr := by
    ext (x | x) <;> simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]
  rw [hsplit, map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain]

theorem totalDegree_coeff_sumAlgEquiv_le {R S₁ S₂ : Type} [CommSemiring R] (V : MvPolynomial (S₁ ⊕ S₂) R)
    (β : S₁ →₀ ℕ) : ((sumAlgEquiv R S₁ S₂ V).coeff β).totalDegree ≤ V.totalDegree := by
  refine Finset.sup_le fun γ hγ => ?_
  rw [mem_support_iff, coeff_coeff_sumAlgEquiv] at hγ
  have hle : (Finsupp.sumElim β γ).degree ≤ V.totalDegree := le_totalDegree (mem_support_iff.2 hγ)
  rw [degree_sumElim] at hle
  change γ.degree ≤ _
  omega

theorem paramSplit_coeff_eq_zero {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) (m : ι →₀ ℕ) (i : ι)
    (hm : Q.totalDegree < m i) : (paramSplit Q).coeff m = 0 := by
  ext γ
  have key : (rename Sum.swap Q).coeff (Finsupp.sumElim m γ) = 0 := by
    by_contra h
    have h1 : (Finsupp.sumElim m γ).degree ≤ (rename Sum.swap Q).totalDegree := le_totalDegree (mem_support_iff.2 h)
    have h2 := totalDegree_rename_le Sum.swap Q
    have h3 := Finsupp.le_degree (Sum.inl i) (Finsupp.sumElim m γ)
    simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h3
    omega
  simpa [paramSplit, BoundedLaws.coeff_coeff_sumAlgEquiv] using key

theorem bounded_paramSplit_coeff {π ι : Type} {g : ℕ} {Q : MvPolynomial (π ⊕ ι) ℤ} (hQ : Bounded g Q)
    (m : ι →₀ ℕ) : Bounded g ((paramSplit Q).coeff m) :=
  BoundedLaws.bounded_coeff_sumAlgEquiv (BoundedLaws.bounded_rename hQ _) m

def jacobianOff {ι F : Type} [CommRing F] (T : Finset ι) (q : ι → MvPolynomial ι F) :
    Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι F) :=
  Matrix.of fun i j => pderiv (j : ι) (q i)

theorem sum_eq_sum_off {ι F : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid F] (T : Finset ι)
    (f : ι → F) (hf : ∀ l ∈ T, f l = 0) : ∑ l, f l = ∑ j : {i // i ∉ T}, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f]
  simp [hf]

theorem jacobianOff_det_ne_zero {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (q : ι → MvPolynomial ι F) (x : ι → F) (hx : EtaleAt T q x) : aeval x (jacobianOff T q).det ≠ 0 := by
  intro hdet
  set M := (jacobianOff T q).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← hdet, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → F := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [sum_eq_sum_off T _ fun l hl => by simp [w, hl]]
    have hvi := congrFun hv ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, jacobianOff, Matrix.of_apply,
      Pi.zero_apply] at hvi
    rw [← hvi]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine hv0 (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this

theorem exists_derivations {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (q : ι → MvPolynomial ι F) : ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι F) (MvPolynomial ι F),
      ∀ k j : {i // i ∉ T}, D k (q j) = if k = j then (jacobianOff T q).det else 0 := by
  refine ⟨fun k => ∑ l, (jacobianOff T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ, fun k j => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate (jacobianOff T q)) j) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  change (∑ l, (jacobianOff T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ) (q j) = _
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  by_cases hkj : k = j
  · subst hkj
    simpa [jacobianOff, mul_comm] using h
  · simpa [jacobianOff, mul_comm, hkj, Ne.symm hkj] using h

theorem eval_map_sumAlgEquiv {N R ι F : Type} [CommRing F] (z : N → MvPolynomial ι F) (e : R → ι)
    (W : MvPolynomial (N ⊕ R) F) :
    eval z (map (rename e).toRingHom (sumAlgEquiv F N R W)) = aeval (Sum.elim z fun r => X (e r)) W := by
  induction W using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P n hP =>
    simp only [map_mul, hP]
    congr 1
    rcases n with n | r <;> simp

def exponent {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} (β : κ → Fin (D + 1)) : κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (β j : ℕ)

theorem exponent_injective {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} :
    Function.Injective (exponent : (κ → Fin (D + 1)) → κ →₀ ℕ) := fun β β' h =>
  funext fun j => Fin.ext (by simpa [exponent] using DFunLike.congr_fun h j)

def linearRelation {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ} (a : (κ → Fin (D + 1)) → F) :
    MvPolynomial κ F :=
  ∑ β, monomial (exponent β) (a β)

theorem coeff_exponent {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ} (a : (κ → Fin (D + 1)) → F)
    (β : κ → Fin (D + 1)) : (linearRelation a).coeff (exponent β) = a β := by
  classical
  rw [linearRelation, coeff_sum, Finset.sum_eq_single β]
  · simp
  · intro β' _ hβ'
    rw [coeff_monomial]
    exact ite_eq_right_iff.2 fun h => absurd (exponent_injective h) hβ'
  · simp

theorem coeff_linearRelation {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ} (a : (κ → Fin (D + 1)) → F)
    (α : κ →₀ ℕ) : (linearRelation a).coeff α = 0 ∨ ∃ β, (linearRelation a).coeff α = a β := by
  classical
  by_cases h : ∃ β : κ → Fin (D + 1), exponent β = α
  · obtain ⟨β, rfl⟩ := h
    exact .inr ⟨β, coeff_exponent a β⟩
  · refine .inl ?_
    rw [linearRelation, coeff_sum]
    exact Finset.sum_eq_zero fun β _ => by
      rw [coeff_monomial]
      exact ite_eq_right_iff.2 fun h' => (h ⟨β, h'⟩).elim

theorem totalDegree_linearRelation {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) : (linearRelation a).totalDegree ≤ card κ * D := by
  classical
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun β _ => (totalDegree_monomial_le _ _).trans ?_)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ j, (exponent β) j = ∑ j, (β j : ℕ) := by simp [exponent]
    _ ≤ ∑ _j : κ, D := Finset.sum_le_sum fun j _ => Nat.lt_succ_iff.1 (β j).2
    _ = card κ * D := by simp

theorem aeval_linearRelation {κ F A : Type} [Fintype κ] [DecidableEq κ] [CommRing F] [CommRing A] [Algebra F A] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) (v : κ → A) :
    aeval v (linearRelation a) = ∑ β, a β • ∏ j, v j ^ (β j : ℕ) := by
  simp [linearRelation, aeval_monomial, Finsupp.prod_fintype, exponent, Algebra.smul_def]

theorem linearRelation_ne_zero {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ} {a : (κ → Fin (D + 1)) → F}
    (ha : a ≠ 0) : linearRelation a ≠ 0 := by
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 ha
  intro h
  have hc := coeff_exponent a β
  rw [h] at hc
  exact hβ (by simpa using hc.symm)


def generator {π ι : Type} (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) :
    {i // i ∉ T} ⊕ Option T → MvPolynomial (π ⊕ ι) ℤ
  | .inl i => ρ i
  | .inr o => X (.inr (o.elim l Subtype.val))

def generatorProd {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) : MvPolynomial (π ⊕ ι) ℤ :=
  ∏ j, generator T ρ l j ^ (β j : ℕ)

theorem bounded_generatorProd {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {g D : ℕ} (hg : 1 ≤ g) (hρ : ∀ i, Bounded g (ρ i))
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    Bounded (card ({i // i ∉ T} ⊕ Option T) * (D * g)) (generatorProd T ρ l β) := by
  have hgen : ∀ j, Bounded g (generator T ρ l j) := by
    rintro (i | o)
    · exact hρ i
    · exact BoundedLaws.bounded_mono hg (BoundedLaws.bounded_X _)
  have := BoundedLaws.bounded_prod Finset.univ (fun j => generator T ρ l j ^ (β j : ℕ)) fun j _ =>
    BoundedLaws.bounded_mono (Nat.mul_le_mul_right g (Nat.lt_succ_iff.1 (β j).2))
      (BoundedLaws.bounded_pow (hgen j) (β j : ℕ))
  simpa [generatorProd] using this

theorem subst_generatorProd {π ι F : Type} [Fintype ι] [DecidableEq ι] [CommRing F] (p : π → F) (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {D : ℕ} (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    subst p (generatorProd T ρ l β) = ∏ j, Sum.elim (fun i : {i // i ∉ T} => subst p (ρ i))
      (fun o : Option T => X (o.elim l Subtype.val)) j ^ (β j : ℕ) := by
  simp only [subst, generatorProd, map_prod, map_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases j with i | o <;> simp [generator]

theorem exists_kernel {ι E F : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [Field F] (ε : E → MvPolynomial ι F)
    (n : ℕ) (hε : ∀ β (m : ι →₀ ℕ) i, n < m i → (ε β).coeff m = 0) (hcard : card (ι → Fin (n + 1)) < card E) :
    ∃ a : E → F, a ≠ 0 ∧ ∑ β, a β • ε β = 0 := by
  classical
  set M : Matrix (ι → Fin (n + 1)) E F := Matrix.of fun m β => (ε β).coeff (exponent m)
  have hker : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_fintype_fun_eq_card] using hcard)
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨a, ha0, ?_⟩
  ext m
  rw [coeff_sum]
  refine (?_ : _ = (0 : F)).trans (by simp)
  by_cases hm : ∀ i, m i ≤ n
  · have hme : m = exponent fun i => (⟨m i, Nat.lt_succ_of_le (hm i)⟩ : Fin (n + 1)) := by
      ext i; simp [exponent]
    have := congrFun (LinearMap.mem_ker.1 ha) fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩
    rw [hme]
    simpa [M, Matrix.mulVec, dotProduct, mul_comm] using this
  · simp only [not_forall, not_le] at hm
    obtain ⟨i, hi⟩ := hm
    exact Finset.sum_eq_zero fun β _ => by rw [coeff_smul, hε β m i hi, smul_zero]

theorem ht_nonneg {F : Type} [Field F] [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)

theorem ht_zero {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht]

theorem hasRelation_of_relation {π ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [NumberField F] (p : π → F)
    (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F) (l : ι) {D : ℕ}
    (a : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → F) (r : ℝ) (hx : EtaleAt T (fun i => subst p (ρ i)) x)
    (ha : a ≠ 0) (hr : ∀ β, ht (a β) ≤ r) (hr0 : 0 ≤ r)
    (hsum : ∑ β, a β • subst p (generatorProd T ρ l β) = 0) :
    HasRelation (card ({i // i ∉ T} ⊕ Option T) * D) r fun o : Option T => o.elim (x l) fun t => x t := by
  set q : ι → MvPolynomial ι F := fun i => subst p (ρ i) with hq
  set e : Option T → ι := fun o => o.elim l Subtype.val with he
  set W := linearRelation a with hWdef
  have hW : aeval (Sum.elim (fun j : {i // i ∉ T} => q j) fun o => X (e o)) W = 0 := by
    rw [hWdef, aeval_linearRelation, ← hsum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [subst_generatorProd]
  set W' := sumAlgEquiv F {i // i ∉ T} (Option T) W with hW'
  have hne : W' ≠ 0 := fun h => linearRelation_ne_zero ha ((sumAlgEquiv F _ _).injective (h.trans (map_zero _).symm))
  obtain ⟨β, hβ, hmin⟩ := W'.support.exists_min_image Finsupp.degree (support_nonempty.2 hne)
  obtain ⟨Dr, hDr⟩ := exists_derivations T q
  have key := AbcNumberFields.Extra.Effective.Size.lowestCoeffVanishes (MvPolynomial ι F) F {i // i ∉ T}
    (aeval x).toRingHom (fun j => q j) (jacobianOff T q).det Dr (map (rename e).toRingHom W') β
    (fun j => hx.1 j j.2) (jacobianOff_det_ne_zero T q x hx) hDr
    (by rw [hW', eval_map_sumAlgEquiv]; exact hW) (fun β' hβ' => hmin β' (support_map_subset _ _ hβ'))
  refine ⟨W'.coeff β, mem_support_iff.1 hβ, ?_, fun α => ?_, ?_⟩
  · exact (totalDegree_coeff_sumAlgEquiv_le W β).trans (totalDegree_linearRelation a)
  · rw [hW', coeff_coeff_sumAlgEquiv]
    rcases coeff_linearRelation a (Finsupp.sumElim β α) with h | ⟨β', h⟩
    · rw [h, ht_zero]; exact hr0
    · rw [h]; exact hr β'
  · rw [coeff_map] at key
    change aeval x (rename e (W'.coeff β)) = 0 at key
    rw [aeval_rename] at key
    have hpt : (fun o : Option T => o.elim (x l) fun t => x t) = x ∘ e := by
      funext o
      cases o <;> rfl
    rw [← coe_aeval_eq_eval, hpt]
    exact key

end EtaleRelativeOf
open EtaleRelativeOf in
theorem etaleRelativeOf : EtaleRelativeOf := by
  classical
  intro G G' hL hK g F π ι _ _ _ _ p T ρ x hcard hρ hx l
  have hG := hL.1
  have hg1 : 1 ≤ g := (Fintype.card_pos_iff.2 ⟨l⟩).trans_le hcard
  have hJ : card ({i // i ∉ T} ⊕ Option T) = card ι + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
    have := T.card_le_univ
    omega
  set cJ := card ({i // i ∉ T} ⊕ Option T) with hcJ
  set D := (cJ * g + 1) ^ card ι with hD
  set n := cJ * (D * g) with hn
  have hbd : ∀ β : {i // i ∉ T} ⊕ Option T → Fin (D + 1), Bounded n (generatorProd T ρ l β) :=
    fun β => bounded_generatorProd T ρ l hg1 hρ β
  set A : (ι →₀ ℕ) → ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → MvPolynomial π ℤ :=
    fun m β => (paramSplit (generatorProd T ρ l β)).coeff m with hA
  have hAeval : ∀ m β, aeval p (A m β) = (subst p (generatorProd T ρ l β)).coeff m :=
    fun m β => (coeff_subst _ _ _).symm
  have hcount : card (ι → Fin (n + 1)) < card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    have hle : n + 1 ≤ (cJ * g + 1) * (D + 1) := by
      calc n + 1 ≤ cJ * (D * g) + (cJ * g + D + 1) := by omega
        _ = (cJ * g + 1) * (D + 1) := by ring
    calc (n + 1) ^ card ι ≤ ((cJ * g + 1) * (D + 1)) ^ card ι := Nat.pow_le_pow_left hle _
      _ = D * (D + 1) ^ card ι := by rw [mul_pow]
      _ < (D + 1) * (D + 1) ^ card ι := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self D) (by positivity)
      _ = (D + 1) ^ cJ := by rw [hJ, pow_succ']
  obtain ⟨a₀, ha₀, hsum₀⟩ := exists_kernel (fun β => subst p (generatorProd T ρ l β)) n
    (fun β m i hi => by rw [coeff_subst, paramSplit_coeff_eq_zero _ m i ((hbd β).1.trans_lt hi), map_zero])
    hcount
  have hex : ∃ a : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → F, a ≠ 0 ∧
      ∀ m, ∑ β, aeval p (A m β) * a β = 0 := by
    refine ⟨a₀, ha₀, fun m => ?_⟩
    have := congrArg (fun P : MvPolynomial ι F => P.coeff m) hsum₀
    rw [coeff_sum] at this
    have h0 : (0 : MvPolynomial ι F).coeff m = 0 := by simp
    rw [h0] at this
    rw [← this]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, hAeval, mul_comm]
  set g₁ := (D + 1) ^ cJ + n with hg₁
  obtain ⟨a, ha, hht, hsys⟩ := hK g₁ F π (ι →₀ ℕ) _ p A
    (by simp only [Fintype.card_fun, Fintype.card_fin, hg₁]; convert Nat.le_add_right _ n using 2)
    (fun m β => BoundedLaws.bounded_mono (by omega) (bounded_paramSplit_coeff (hbd β) m)) hex
  have hsum : ∑ β, a β • subst p (generatorProd T ρ l β) = 0 := by
    ext m
    rw [coeff_sum]
    refine (?_ : _ = (0 : F)).trans (by simp)
    rw [← hsys m]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, hAeval, mul_comm]
  have hr0 : (0 : ℝ) ≤ 1 + ∑ k, ht (p k) :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => ht_nonneg (p k))
  obtain ⟨H, hH0, hHdeg, hHht, hHev⟩ :=
    hasRelation_of_relation p T ρ x l a _ hx ha hht (mul_nonneg (Nat.cast_nonneg _) hr0) hsum
  have hcJ1 : cJ ≤ G^[1] g := by
    rw [hJ]
    exact hG.add_le (i := 0) hcard hg1
  have h4 : D ≤ G^[4] g :=
    hG.pow_le (hG.add_le (hG.mul_le hcJ1 (hG.le_iterate 1 g)) (hG.up (i := 0) hg1 (by norm_num)))
      (hG.up (i := 0) hcard (by norm_num))
  have h5 : D + 1 ≤ G^[5] g := hG.add_le h4 (hG.up (i := 0) hg1 (by norm_num))
  have h7 : g₁ ≤ G^[7] g :=
    hG.add_le (hG.pow_le h5 (hG.up hcJ1 (by norm_num)))
      (hG.mul_le (hG.up hcJ1 (by norm_num)) (hG.mul_le h4 (hG.le_iterate 4 g)))
  have hlev : G g₁ ≤ G' g := hL.le (hG.apply_le h7) (by norm_num)
  have hdeg : cJ * D ≤ G' g := hL.le (hG.mul_le (hG.up hcJ1 (by norm_num)) h4) (by norm_num)
  exact ⟨H, hH0, hHdeg.trans hdeg,
    fun α => (hHht α).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlev) hr0), hHev⟩

end AbcNumberFields.V.EffSharp.Adjunction
