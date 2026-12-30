import AbcConjecture.NumberFields.AlgebraicPoints.FrameStatements
import AbcConjecture.NumberFields.Vojta.Effective.Polynomials.IteratedPartialDerivatives

noncomputable section
namespace AbcNumberFields.Points
open AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Vojta
open MvPolynomial NumberField AbcVojtaHyperbolicity Height AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.Derivatives
open AbcNumberFields.V.EffSharp.Adjunction (subst)
open Fintype (card)
open AbcNumberFields.Relative (At TangentTo height)
variable {F : Type} [Field F]

private def exponent {s g : ℕ} (E : Fin s → Fin (g + 1)) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (E i : ℕ)

private def locusRelation (γ : Type) {σ : Type} {s : ℕ} (e : Fin s → σ) (g : ℕ) :
    MvPolynomial ((γ ⊕ (Fin s → Fin (g + 1))) ⊕ σ) ℤ :=
  ∑ E, X (Sum.inl (Sum.inr E)) * rename (Sum.inr ∘ e) (monomial (exponent E) 1)

private theorem sum_monomial_exponent {s g : ℕ} (P : MvPolynomial (Fin s) F) (hP : P.totalDegree ≤ g) :
    ∑ E : Fin s → Fin (g + 1), monomial (exponent E) (P.coeff (exponent E)) = P := by
  classical
  have hinj : Function.Injective (exponent (s := s) (g := g)) := fun E E' h =>
    funext fun i => Fin.ext (by simpa [exponent] using DFunLike.congr_fun h i)
  rw [← Finset.sum_image (f := fun d => monomial d (P.coeff d)) fun E _ E' _ h => hinj h]
  conv_rhs => rw [P.as_sum]
  refine (Finset.sum_subset (fun d hd => ?_) fun d _ hd => ?_).symm
  · have hd' : ∀ i, d i < g + 1 := fun i =>
      Nat.lt_succ_of_le ((Finsupp.le_degree i d).trans ((le_totalDegree hd).trans hP))
    exact Finset.mem_image.2 ⟨fun i => ⟨d i, hd' i⟩, Finset.mem_univ _, by ext i; simp [exponent]⟩
  · simp [notMem_support_iff.1 hd]

private theorem subst_locusRelation {γ σ : Type} {s g : ℕ} (c : γ → F) (e : Fin s → σ)
    (P : MvPolynomial (Fin s) F) (hP : P.totalDegree ≤ g) :
    subst (Sum.elim c fun E => P.coeff (exponent E)) (locusRelation γ e g) = rename e P := by
  conv_rhs => rw [← sum_monomial_exponent P hP]
  simp only [subst, locusRelation, map_sum, map_mul, aeval_X, aeval_rename, Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun E _ => ?_
  simp [monomial_eq, Function.comp_def]

private theorem rename_derivAlong {α β R : Type} [CommRing R] {f : α → β} (hf : Function.Injective f)
    (ℓ : List α) (P : MvPolynomial α R) :
    rename f (derivAlong ℓ P) = derivAlong (ℓ.map f) (rename f P) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => rw [derivAlong_cons, List.map_cons, derivAlong_cons, ← ih, pderiv_rename hf]

private theorem totalDegree_locusRelation_le {γ σ : Type} {s g : ℕ} (e : Fin s → σ) :
    (locusRelation γ e g).totalDegree ≤ s * g + 1 := by
  refine totalDegree_finsetSum_le fun E _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X, add_comm]
  refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans ?_)) 1
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ i, id (exponent E i) ≤ ∑ _i : Fin s, g :=
        Finset.sum_le_sum fun i _ => by simpa [exponent] using Nat.lt_succ_iff.1 (E i).2
    _ = s * g := by simp

private theorem coeffSum_locusRelation_le {γ σ : Type} {s g : ℕ} (e : Fin s → σ) :
    coeffSum (locusRelation γ e g) ≤ (g + 1) ^ s := by
  calc _ ≤ ∑ _E : Fin s → Fin (g + 1), 1 :=
        (coeffSum_sum_le _ _).trans (Finset.sum_le_sum fun E _ => by
          rw [rename_monomial, X, monomial_mul_monomial, one_mul, coeffSum_monomial_one])
    _ = (g + 1) ^ s := by simp

private theorem fair_le_of_step {a : ℕ} {G G' : ℕ → ℕ} (hG : Step a G G') (g : ℕ) : fair a g ≤ G' g := by
  have hself : ∀ b, b ≤ G b := fun b =>
    ((by omega : b ≤ a + b + 2).trans (Nat.le_self_pow (by positivity) _)).trans (hG.1.2 b)
  have hit : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun b => le_rfl
    | succ n ih => exact fun b => by rw [Function.iterate_succ_apply]; exact (hself b).trans (ih _)
  calc fair a g ≤ G g := hG.1.2 g
    _ ≤ G^[8] (G g) := hit 8 _
    _ = G^[9] g := (Function.iterate_succ_apply G 8 g).symm
    _ ≤ G' g := hG.2 g

private theorem locus_sizes_le_leastPolyDominating {a g s : ℕ} (hs : s ≤ a) :
    g + (g + 1) ^ s + (s * g + 1) * (g + 1) ≤ fair a g := by
  show _ ≤ (a + g + 2) ^ (a + 10) ^ 2
  set m := a + g + 2 with hm
  have h1 : (g + 1) ^ s ≤ m ^ (a + 3) :=
    ((Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by omega) hs)).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (s * g + 1) * (g + 1) ≤ m ^ 3 := by
    have h : s * g + 1 ≤ m * m := by nlinarith
    calc (s * g + 1) * (g + 1) ≤ (m * m) * m := Nat.mul_le_mul h (by omega)
      _ = m ^ 3 := by ring
  have h3 : m ^ 3 ≤ m ^ (a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : g ≤ m ^ (a + 3) := (by omega : g ≤ m).trans (Nat.le_self_pow (by omega) m)
  calc _ ≤ 4 * m ^ (a + 3) := by omega
    _ ≤ m ^ 2 * m ^ (a + 3) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = m ^ (a + 5) := by ring
    _ ≤ m ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by nlinarith)

private theorem zero_le_ht [NumberField F] (q : F) : 0 ≤ ht q :=
  div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)

private theorem evalAt_rename_map {γ δ ι S : Type} [CommRing S] (c : γ → S) (d : δ → S) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : evalAt (Sum.elim c d) x (rename (Sum.map Sum.inl id) P) = evalAt c x P := by
  simp only [evalAt, coe_eval₂Hom, eval₂_rename]
  congr 1
  funext k
  rcases k with k | k <;> rfl

private theorem subst_rename_map {γ δ ι F : Type} [CommRing F] (c : γ → F) (d : δ → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : subst (Sum.elim c d) (rename (Sum.map Sum.inl id) P) = subst c P := by
  simp only [subst, aeval_rename]
  congr 2
  funext k
  rcases k with k | k <;> rfl

private theorem pderiv_rename_map {γ δ ι : Type} (l : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv (Sum.inr l) (rename (Sum.map (Sum.inl : γ → γ ⊕ δ) id) P) =
      rename (Sum.map Sum.inl id) (pderiv (Sum.inr l) P) :=
  pderiv_rename (Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩) (Sum.inr l) P

private theorem aeval_pderiv_subst {γ σ : Type} (c : γ → F) (t : σ → F) (l : σ) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval t (pderiv l (subst c P)) = evalAt c t (pderiv (Sum.inr l) P) := by
  show aeval t (pderiv l (aeval (Sum.elim (fun j => C (c j)) X) P)) = _
  rw [← aeval_pderiv_inr, aeval_aeval_sumElim, aeval_def, algebraMap_int_eq]
  rfl

private theorem sum_mul_sub_smul {ι κ : Type} [Fintype ι] (w : ι → F) (u v : κ → F) (t : F) (f : ι → κ) :
    ∑ l, w l * (u - t • v) (f l) = ∑ l, w l * u (f l) - t * ∑ l, w l * v (f l) := by
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem at_of_cut {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} {𝓛 𝓛' : Locus σ r}
    {c₀ : 𝓛.γ → F} {c' : 𝓛'.γ → F}
    {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
    (hAt : At 𝓛 c₀ x V A) (j₀ : Fin 𝓛.s) (index : Fin 𝓛'.s → Fin 𝓛.s) (hindex : Function.Injective index)
    (hne : ∀ k, index k ≠ j₀) (he : ∀ k, 𝓛'.e k = 𝓛.e (index k)) (hcover : ∀ k, k ≠ j₀ → ∃ k', index k' = k)
    (hzero : ∀ i, evalAt c' x (𝓛'.ρ i) = evalAt c₀ x (𝓛.ρ i))
    (hsubst : (fun i => subst c' (𝓛'.ρ i)) = fun i => subst c₀ (𝓛.ρ i))
    (htan : ∀ v, TangentTo 𝓛' c' x v ↔ TangentTo 𝓛 c₀ x v)
    (hetale : EtaleAt (Finset.univ.map 𝓛'.e) (fun i => subst c' (𝓛'.R i)) (x ∘ Sum.inl))
    (hrow : ∀ i, i ≠ 𝓛.e j₀ → ∀ l, evalAt c' (x ∘ Sum.inl) (pderiv (Sum.inr l) (𝓛'.R i)) =
      evalAt c₀ (x ∘ Sum.inl) (pderiv (Sum.inr l) (𝓛.R i))) :
    ∃ A', At 𝓛' c' x V A' := by
  classical
  set L : (σ ⊕ Fin r → F) → F := fun v =>
    ∑ l, evalAt c' (x ∘ Sum.inl) (pderiv (Sum.inr l) (𝓛'.R (𝓛.e j₀))) * v (Sum.inl l)
  have hout : ∀ i, i ∉ Finset.univ.map 𝓛'.e → i ≠ 𝓛.e j₀ → i ∉ Finset.univ.map 𝓛.e := by
    intro i hi hij hi'
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hi'
    obtain ⟨k', rfl⟩ := hcover k fun h => hij (h ▸ rfl)
    exact hi (Finset.mem_map.2 ⟨k', Finset.mem_univ _, he k'⟩)
  have hL : L (A j₀) ≠ 0 := by
    intro h0
    have hv := hetale.2 (fun l => A j₀ (Sum.inl l)) (fun l hl => ?_) (fun i hi => ?_)
    · have h1 := congrFun hv (𝓛.e j₀)
      simp [hAt.dual'] at h1
    · obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hl
      rw [he, hAt.dual']
      simp [Ne.symm (hne k)]
    · simp only [aeval_pderiv_subst]
      by_cases hij : i = 𝓛.e j₀
      · subst hij
        rw [← h0]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      · simp only [hrow i hij]
        rw [← (hAt.tangent' j₀).2 i (hout i hi hij)]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine ⟨fun k => A (index k) - (L (A (index k)) / L (A j₀)) • A j₀,
    ⟨hAt.ne_zero, fun i => (hzero i).trans (hAt.zero i), by rw [hsubst]; exact hAt.jacobian_ne, hetale,
      hAt.dual, fun i => (htan _).2 (hAt.tangent i), fun i k => ?_, fun k => ⟨(htan _).2 fun i => ?_, fun i hi => ?_⟩⟩⟩
  · simp [he, hAt.dual', hindex.eq_iff, (hne k).symm]
  · have h := sum_mul_sub_smul (fun l => evalAt c₀ x (pderiv (Sum.inr l) (𝓛.ρ i))) (A (index k)) (A j₀)
      (L (A (index k)) / L (A j₀)) id
    simp only [id] at h
    rw [h, (hAt.tangent' _).1 i, (hAt.tangent' j₀).1 i, mul_zero, sub_zero]
  · by_cases hij : i = 𝓛.e j₀
    · subst hij
      rw [sum_mul_sub_smul]
      change L (A (index k)) - L (A (index k)) / L (A j₀) * L (A j₀) = 0
      rw [div_mul_cancel₀ _ hL, sub_self]
    · simp only [hrow i hij]
      rw [sum_mul_sub_smul, (hAt.tangent' _).2 i (hout i hi hij), (hAt.tangent' j₀).2 i (hout i hi hij),
        mul_zero, sub_zero]

theorem nextLocusOf : NextLocusOf := by
  intro cut a G G' hG F _ _ σ _ _ r g 𝓛 c₀ x V A h hσ hS hAt hrel
  classical
  obtain ⟨H, hH0, hHdeg, hHht, hHz⟩ := hrel
  have hN := fair_le_of_step hG g
  have hsa : 𝓛.s ≤ a := by
    have := Fintype.card_le_of_embedding 𝓛.e
    rw [Fintype.card_fin] at this
    exact this.trans hσ
  have hsz := locus_sizes_le_leastPolyDominating (g := g) hsa
  have h0 : 0 ≤ h := (zero_le_ht _).trans (hHht 0)
  let toT : Fin 𝓛.s → Finset.univ.map 𝓛.e := fun i => ⟨𝓛.e i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩
  have htoT : Function.Injective toT := fun i i' hii => 𝓛.e.injective (congrArg Subtype.val hii)
  obtain ⟨ℓ, j, hℓ, hcut⟩ := cut σ F F (Finset.univ.map 𝓛.e) (fun i => subst c₀ (𝓛.R i)) (x ∘ Sum.inl)
    (rename toT H) hAt.etale
    (by
      rw [Algebra.algebraMap_self, map_id]
      exact fun h' => hH0 (rename_injective _ htoT (by rw [h', map_zero])))
    (by rw [aeval_rename]; exact hHz)
  obtain ⟨j₀, -, hj₀⟩ := Finset.mem_map.1 j.2
  rw [← hj₀] at hcut
  have hlen : ℓ.length ≤ g := hℓ.trans ((totalDegree_rename_le _ _).trans hHdeg)
  set J := (Finset.univ : Finset (Fin 𝓛.s)).erase j₀
  let index : Fin J.card → Fin 𝓛.s := fun k => (J.equivFin.symm k : Fin 𝓛.s)
  have hindex : Function.Injective index := fun k k' hk => J.equivFin.symm.injective (Subtype.ext hk)
  have hne : ∀ k, index k ≠ j₀ := fun k => (Finset.mem_erase.1 (J.equivFin.symm k).2).1
  have hcover : ∀ k, k ≠ j₀ → ∃ k', index k' = k := fun k hk =>
    ⟨J.equivFin ⟨k, Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩⟩, by simp [index]⟩
  let c' : 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1)) → F := Sum.elim c₀ fun E => H.coeff (exponent E)
  let D := derivAlong ((ℓ.map Subtype.val).map Sum.inr) (locusRelation 𝓛.γ 𝓛.e g)
  let 𝓛' : Locus σ r :=
    { γ := 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1))
      c := 0
      s := J.card
      e := ⟨fun k => 𝓛.e (index k), 𝓛.e.injective.comp hindex⟩
      R := Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D
      ρ := fun i => rename (Sum.map Sum.inl id) (𝓛.ρ i) }
  let c₁ : 𝓛'.γ → F := c'
  have hmap : Finset.univ.map 𝓛'.e = (Finset.univ.map 𝓛.e).erase (𝓛.e j₀) := by
    ext y
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨fun h' => hne k (𝓛.e.injective h'), index k, rfl⟩
    · rintro ⟨hy, k, rfl⟩
      obtain ⟨k', hk'⟩ := hcover k fun h' => hy (h' ▸ rfl)
      exact ⟨k', show 𝓛.e (index k') = 𝓛.e k by rw [hk']⟩
  have hR : (fun i => subst c₁ (𝓛'.R i)) = Function.update (fun i => subst c₀ (𝓛.R i)) (𝓛.e j₀)
      (rename Subtype.val (List.foldr (fun i P => pderiv i P) (rename toT H) ℓ)) := by
    funext i
    rcases eq_or_ne i (𝓛.e j₀) with rfl | hi
    · rw [Function.update_self]
      show subst c' (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D (𝓛.e j₀)) = _
      rw [Function.update_self]
      show aeval (Sum.elim (fun k => C (c' k)) X) (derivAlong ((ℓ.map Subtype.val).map Sum.inr)
        (locusRelation 𝓛.γ 𝓛.e g)) = rename Subtype.val (derivAlong ℓ (rename toT H))
      rw [aeval_derivAlong_inr, rename_derivAlong Subtype.val_injective, rename_rename]
      exact congrArg _ (subst_locusRelation c₀ 𝓛.e H hHdeg)
    · rw [Function.update_of_ne hi]
      show subst c' (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D i) = _
      rw [Function.update_of_ne hi, subst_rename_map]
  have hzero : ∀ i, evalAt c₁ x (𝓛'.ρ i) = evalAt c₀ x (𝓛.ρ i) := fun i => by
    show evalAt c' x (rename (Sum.map Sum.inl id) (𝓛.ρ i)) = _
    simp only [c', evalAt_rename_map]
  have hsubst : (fun i => subst c₁ (𝓛'.ρ i)) = fun i => subst c₀ (𝓛.ρ i) :=
    funext fun i => by
      show subst c' (rename (Sum.map Sum.inl id) (𝓛.ρ i)) = _
      simp only [c', subst_rename_map]
  have htan : ∀ v, TangentTo 𝓛' c₁ x v ↔ TangentTo 𝓛 c₀ x v := fun v => by
    unfold TangentTo
    refine forall_congr' fun i => ?_
    show ∑ l, evalAt c' x (pderiv (Sum.inr l) (rename (Sum.map Sum.inl id) (𝓛.ρ i))) * v l = 0 ↔ _
    simp only [c', pderiv_rename_map, evalAt_rename_map]
  have hetale : EtaleAt (Finset.univ.map 𝓛'.e) (fun i => subst c₁ (𝓛'.R i)) (x ∘ Sum.inl) := by
    rw [hmap, hR]; exact hcut
  have hrow : ∀ i, i ≠ 𝓛.e j₀ → ∀ l, evalAt c₁ (x ∘ Sum.inl) (pderiv (Sum.inr l) (𝓛'.R i)) =
      evalAt c₀ (x ∘ Sum.inl) (pderiv (Sum.inr l) (𝓛.R i)) := fun i hi l => by
    show evalAt c' _ (pderiv _ (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D i)) = _
    rw [Function.update_of_ne hi, pderiv_rename_map, evalAt_rename_map]
  obtain ⟨A', hA'⟩ := at_of_cut (𝓛' := 𝓛') hAt j₀ index hindex hne (fun k => rfl) hcover hzero hsubst htan hetale hrow
  have hB : Bounded ((g + 1) ^ 𝓛.s + (𝓛.s * g + 1)) (locusRelation 𝓛.γ 𝓛.e g) :=
    ⟨(totalDegree_locusRelation_le _).trans (Nat.le_add_left _ _),
      (coeffSum_locusRelation_le _).trans ((Nat.lt_two_pow_self).le.trans
        (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)))⟩
  have hinj : Function.Injective (Sum.map (Sum.inl : 𝓛.γ → 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1))) (id : σ → σ)) :=
    Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩
  have hinj' : Function.Injective (Sum.map (Sum.inl : 𝓛.γ → 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1)))
      (id : σ ⊕ Fin r → σ ⊕ Fin r)) :=
    Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩
  have hgN : g ≤ G' g := by omega
  refine ⟨𝓛', c₁, A', ⟨?_, fun i => ?_, fun i => ?_⟩, hA', ?_, ?_, fun i f hf => ?_⟩
  · show card (𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1))) ≤ G' g
    rw [Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have := hS.1
    omega
  · show Bounded (G' g) (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D i)
    rcases eq_or_ne i (𝓛.e j₀) with rfl | hi
    · rw [Function.update_self]
      refine bounded_mono ?_ (bounded_derivAlong hB (totalDegree_locusRelation_le _) _)
      simp only [List.length_map]
      have : (𝓛.s * g + 1) + (𝓛.s * g + 1) * ℓ.length ≤ (𝓛.s * g + 1) * (g + 1) :=
        calc _ = (𝓛.s * g + 1) * (ℓ.length + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      omega
    · rw [Function.update_of_ne hi]
      exact (bounded_rename_iff hinj).2 (bounded_mono hgN (hS.2.1 i))
  · exact (bounded_rename_iff hinj').2 (bounded_mono hgN (hS.2.2 i))
  · show J.card < 𝓛.s
    have := Finset.card_erase_lt_of_mem (Finset.mem_univ j₀)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  · show 1 + ∑ k, ht (c' k) ≤ 1 + ∑ k, ht (c₀ k) + G' g * h
    rw [Fintype.sum_sum_type]
    simp only [c', Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ E : Fin 𝓛.s → Fin (g + 1), ht (H.coeff (exponent E)) ≤ ((g + 1) ^ 𝓛.s : ℕ) * h := by
      refine (Finset.sum_le_sum fun E _ => hHht _).trans ?_
      simp
    have h2 : (((g + 1) ^ 𝓛.s : ℕ) : ℝ) * h ≤ G' g * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : (g + 1) ^ 𝓛.s ≤ G' g)) h0
    linarith
  · show rename (Sum.map Sum.inl id) (𝓛.ρ i) = _
    rw [hf, rename_rename]
    rfl

end AbcNumberFields.Points
