module
public import AbcConjecture.NumberFields.Vojta.Bertini.Statement

@[expose] public section

namespace AbcNumberFields.V.Bertini

namespace Contract

section Field

variable {A : Type} [Field A] [CharZero A]

theorem algebraicIndependent_bot_iff {β : Type} (y : β → A) :
    AlgebraicIndependent (⊥ : IntermediateField ℚ A) y ↔ AlgebraicIndependent ℚ y :=
  ⟨fun h => h.restrictScalars (K := (⊥ : IntermediateField ℚ A)) (algebraMap ℚ _).injective,
    fun h => h.extendScalars _⟩

theorem isTranscendenceBasis_bot_iff {β : Type} (y : β → A) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ A) y ↔ IsTranscendenceBasis ℚ y := by
  unfold IsTranscendenceBasis
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(algebraicIndependent_bot_iff y).1 h1, fun s hs hsub =>
      h2 s ((algebraicIndependent_bot_iff (fun x : s => (x : A))).2 hs) hsub⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(algebraicIndependent_bot_iff y).2 h1, fun s hs hsub =>
      h2 s ((algebraicIndependent_bot_iff (fun x : s => (x : A))).1 hs) hsub⟩

def evalAt (x : A) : Derivation ℚ A A →ₗ[A] A where
  toFun D := D x
  map_add' _ _ := Derivation.add_apply x
  map_smul' _ _ := rfl

theorem sum_smul_apply {β : Type} (S : Finset β) (g : β → A) (D : β → Derivation ℚ A A) (x : A) :
    (∑ i ∈ S, g i • D i) x = ∑ i ∈ S, g i * D i x := by
  change evalAt x _ = _
  rw [map_sum]
  simp [evalAt]

end Field

theorem apply_ringHom_eq_sum (ext : DerivationExt) {K₀ K : Type} [Field K₀] [CharZero K₀] [Field K] [CharZero K]
    (ι : K₀ →+* K) {β : Type} [Fintype β] [DecidableEq β] (t : β → K₀)
    (ht : IsTranscendenceBasis (⊥ : IntermediateField ℚ K₀) t) (d : β → Derivation ℚ K₀ K₀)
    (hd : IsDual ⊥ d t) (E : Derivation ℚ K K) (x : K₀) :
    E (ι x) = ∑ l, E (ι (t l)) * ι (d l x) := by
  letI : Algebra K₀ K := ι.toAlgebra
  let f : K₀ →ₗ[ℚ] K := E.toLinearMap.comp ι.toRatAlgHom.toLinearMap -
    ∑ l, E (ι (t l)) • ι.toRatAlgHom.toLinearMap.comp (d l).toLinearMap
  have hf : ∀ y, f y = E (ι y) - ∑ l, E (ι (t l)) * ι (d l y) := fun y => by simp [f]
  let F : Derivation ℚ K₀ K := Derivation.mk' f fun a b => by
    rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra, hf, hf, hf, map_mul, Derivation.leibniz]
    have hs : ∑ l, E (ι (t l)) * ι (d l (a * b)) =
        ι a * ∑ l, E (ι (t l)) * ι (d l b) + ι b * ∑ l, E (ι (t l)) * ι (d l a) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      ring
    rw [hs, smul_eq_mul, smul_eq_mul]
    ring
  have hF0 : ∀ y, F y = f y := fun y => rfl
  have hF : F = 0 := ext K₀ ⊥ K β t ht F (fun y hy => ?_) (fun i => ?_)
  · have h0 := congrArg (fun G : Derivation ℚ K₀ K => G x) hF
    simp only [hF0, hf, Derivation.zero_apply, sub_eq_zero] at h0
    exact h0
  · obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hy
    exact F.map_algebraMap q
  · rw [hF0, hf]
    simp [hd.2, apply_ite, Finset.sum_ite_eq']

theorem exists_linearIndependent_completion {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {s : ℕ} {α : Type} (W : Fin s ⊕ α → V) (hW : LinearIndependent K (W ∘ Sum.inl))
    (hspan : Submodule.span K (Set.range W) = ⊤) :
    ∃ (c : ℕ) (σ : Fin c → α), c + s = Module.finrank K V ∧
      LinearIndependent K (Sum.elim (W ∘ Sum.inr ∘ σ) (W ∘ Sum.inl)) := by
  classical
  have h0 : LinearIndepOn K W (Set.range Sum.inl) := by
    have h := hW.comp (Equiv.ofInjective (Sum.inl : Fin s → Fin s ⊕ α) Sum.inl_injective).symm
      (Equiv.injective _)
    show LinearIndependent K (fun x : Set.range (Sum.inl : Fin s → Fin s ⊕ α) => W x)
    convert h using 1
    funext x
    simp only [Function.comp_apply, Equiv.apply_ofInjective_symm]
  obtain ⟨b, -, hsb, hspanb, hb⟩ := exists_linearIndepOn_extension h0 (Set.subset_univ _)
  have hb' : LinearIndependent K (fun x : b => W x) := hb
  let Aι := {a : α // Sum.inr a ∈ b}
  haveI : Finite b := hb'.finite
  haveI : Finite Aι := Finite.of_injective (fun a : Aι => (⟨Sum.inr a.1, a.2⟩ : b))
    (fun x y h => Subtype.ext (Sum.inr_injective (congrArg Subtype.val h)))
  letI : Fintype Aι := Fintype.ofFinite Aι
  let σ0 : Fin (Fintype.card Aι) ≃ Aι := (Fintype.equivFin Aι).symm
  let g : Fin (Fintype.card Aι) ⊕ Fin s → b :=
    Sum.elim (fun i => ⟨Sum.inr (σ0 i).1, (σ0 i).2⟩) (fun j => ⟨Sum.inl j, hsb ⟨j, rfl⟩⟩)
  have hg : Function.Injective g := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (σ0.injective (Subtype.ext (Sum.inr_injective (congrArg Subtype.val h))))
    · exact absurd (congrArg Subtype.val h) Sum.inr_ne_inl
    · exact absurd (congrArg Subtype.val h) Sum.inl_ne_inr
    · exact congrArg Sum.inr (Sum.inl_injective (congrArg Subtype.val h))
  have hfam : Sum.elim (W ∘ Sum.inr ∘ fun i => (σ0 i).1) (W ∘ Sum.inl) = (fun x : b => W x) ∘ g := by
    funext k
    cases k <;> rfl
  have hind : LinearIndependent K (Sum.elim (W ∘ Sum.inr ∘ fun i => (σ0 i).1) (W ∘ Sum.inl)) := by
    rw [hfam]
    exact hb'.comp g hg
  refine ⟨Fintype.card Aι, fun i => (σ0 i).1, le_antisymm ?_ ?_, hind⟩
  · simpa using hind.fintype_card_le_finrank
  · have htop : Submodule.span K (Set.range (Sum.elim (W ∘ Sum.inr ∘ fun i => (σ0 i).1) (W ∘ Sum.inl))) = ⊤ := by
      rw [eq_top_iff, ← hspan, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      refine Submodule.span_mono ?_ (hspanb ⟨x, Set.mem_univ _, rfl⟩)
      rintro _ ⟨y, hy, rfl⟩
      rcases y with j | a
      · exact ⟨Sum.inr j, rfl⟩
      · refine ⟨Sum.inl (σ0.symm ⟨a, hy⟩), ?_⟩
        simp
    have h := finrank_range_le_card (R := K)
      (b := Sum.elim (W ∘ Sum.inr ∘ fun i => (σ0 i).1) (W ∘ Sum.inl))
    rw [Set.finrank, htop, finrank_top] at h
    simpa using h

theorem logJacobian_comp_eq {K₀ K : Type} [Field K₀] [CharZero K₀] [Field K] [CharZero K] (ι : K₀ →+* K)
    {n : ℕ} {κι : Type} [Fintype κι] [DecidableEq κι] (e : κι ≃ Fin n)
    (der : Fin n → Derivation ℚ K₀ K₀) (E : κι → Derivation ℚ K K) (M : κι → Fin n → K)
    (hM : ∀ k x, E k (ι x) = ∑ j, M k j * ι (der j x)) (u : Fin n → K₀) :
    logJacobian E (ι ∘ u ∘ e) = (Matrix.of fun i k => M k (e i)).det * ι (logJacobian der u) := by
  have hmat : (Matrix.of fun i k => E k ((ι ∘ u ∘ e) i) / (ι ∘ u ∘ e) i) =
      ((Matrix.of fun i j => der j (u i) / u i).map ι).submatrix e e * Matrix.of fun i k => M k (e i) := by
    ext i k
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.map_apply, Function.comp_apply,
      hM, map_div₀]
    rw [Finset.sum_div]
    exact (Fintype.sum_equiv e _ _ fun x => by ring).symm
  unfold logJacobian
  rw [hmat, Matrix.det_mul, Matrix.det_submatrix_equiv_self, RingHom.map_det, RingHom.mapMatrix_apply, mul_comm]

theorem det_ne_zero_of_linearIndependent {K₀ K : Type} [Field K₀] [CharZero K₀] [Field K] [CharZero K]
    (ι : K₀ →+* K) {n : ℕ} {κι β : Type} [Fintype κι] [DecidableEq κι] [Fintype β] (e : κι ≃ Fin n)
    (der : Fin n → Derivation ℚ K₀ K₀) (E : κι → Derivation ℚ K K) (M : κι → Fin n → K)
    (hM : ∀ k x, E k (ι x) = ∑ j, M k j * ι (der j x)) (t : β → K₀)
    (hV : LinearIndependent K fun k l => E k (ι (t l))) :
    (Matrix.of fun i k => M k (e i)).det ≠ 0 := by
  have hcol : LinearIndependent K (Matrix.of fun i k => M k (e i)).col := by
    refine LinearIndependent.of_comp (Matrix.of fun l i => ι (der (e i) (t l))).mulVecLin ?_
    convert hV using 1
    funext k l
    simp only [Function.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.col_apply,
      Matrix.of_apply, hM]
    exact Fintype.sum_equiv e _ _ fun i => mul_comm _ _
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hcol)).ne_zero

end Contract

open Contract in
theorem contractionOf : ContractionOf := by
  intro dual ext K _ _ κ K₀ _ _ _ hκ ι n s der T D hT hD
  obtain ⟨t0, ht0⟩ := exists_isTranscendenceBasis (⊥ : IntermediateField ℚ K₀) K₀
  classical
  obtain ⟨d, hd⟩ := dual K₀ ⊥ t0 Subtype.val ht0
  have hdli : LinearIndependent K₀ d := by
    refine linearIndependent_iff'.2 fun S g hg i hi => ?_
    have h := congrArg (fun D0 : Derivation ℚ K₀ K₀ => D0 (i : K₀)) hg
    simpa [sum_smul_apply, hd.2, hi] using h
  haveI : Module.Finite K₀ (Derivation ℚ K₀ K₀) := Module.Finite.of_basis der
  haveI : Finite t0 := hdli.finite
  letI : Fintype t0 := Fintype.ofFinite t0
  have hcard : Fintype.card t0 = n := by
    refine le_antisymm ?_ ?_
    · simpa [Module.finrank_eq_card_basis der] using hdli.fintype_card_le_finrank
    · have hsp : Submodule.span K₀ (Set.range d) = ⊤ := by
        refine Submodule.eq_top_iff'.2 fun D0 => ?_
        have hD0 : D0 = ∑ l : t0, D0 (l : K₀) • d l := Derivation.ext fun x => by
          rw [sum_smul_apply]
          simpa using apply_ringHom_eq_sum ext (RingHom.id K₀) Subtype.val ht0 d hd D0 x
        rw [hD0]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      have h := finrank_range_le_card (R := K₀) (b := d)
      rwa [Set.finrank, hsp, finrank_top, Module.finrank_eq_card_basis der, Fintype.card_fin] at h
  haveI : Algebra.EssFiniteType ℚ κ := IntermediateField.essFiniteType_iff.2 hκ
  obtain ⟨sτ, hsτ⟩ := IntermediateField.exists_finset_maximalFor_isTranscendenceBasis_separableClosure ℚ κ
  have hτ : IsTranscendenceBasis ℚ (Subtype.val : ↥(sτ : Set κ) → κ) := by
    have h := hsτ.1
    beta_reduce at h
    exact h
  have hτ' := (isTranscendenceBasis_bot_iff _).2 hτ
  obtain ⟨dκ, hdκ⟩ := dual κ ⊥ (sτ : Set κ) Subtype.val hτ'
  let B : Fin s ⊕ (sτ : Set κ) → K := Sum.elim (ι ∘ T) (algebraMap κ K ∘ Subtype.val)
  have hB : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) B :=
    (isTranscendenceBasis_bot_iff _).2 (hτ.sumElim_comp hT)
  obtain ⟨D2, hD2⟩ := dual K ⊥ (Fin s ⊕ (sτ : Set κ)) B hB
  have hDT : ∀ j i, D j (ι (T i)) = if j = i then 1 else 0 := hD.2
  have hDκ : ∀ j, ∀ x ∈ κ, D j x = 0 := hD.1
  have hD2l : ∀ j, D2 (Sum.inl j) = D j := fun j => Derivation.ext fun x => by
    have h := apply_ringHom_eq_sum ext (RingHom.id K) B hB D2 hD2 (D j) x
    rw [Fintype.sum_sum_type] at h
    simpa [B, hDT, hDκ] using h.symm
  have hpres : ∀ b, Preserves κ (D2 (Sum.inr b)) := fun b x hx => by
    have h := apply_ringHom_eq_sum ext (algebraMap κ K) Subtype.val hτ' dκ hdκ (D2 (Sum.inr b)) ⟨x, hx⟩
    have hb : ∀ b' : (sτ : Set κ), D2 (Sum.inr b) (algebraMap κ K (b' : κ)) = if b = b' then 1 else 0 :=
      fun b' => by simpa [B] using hD2.2 (Sum.inr b) (Sum.inr b')
    simp only [hb, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    have hx' : algebraMap κ K ⟨x, hx⟩ = x := rfl
    rw [hx'] at h
    rw [h]
    exact (dκ b ⟨x, hx⟩).2
  have hti : AlgebraicIndependent ℚ (fun l : t0 => ι l) :=
    ((isTranscendenceBasis_bot_iff _).1 ht0).1.map' (f := ι.toRatAlgHom) ι.injective
  obtain ⟨B', hB'sub, hB'⟩ :=
    exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range fun l : t0 => ι l) hti.to_subtype_range
  obtain ⟨Ed, hEd⟩ := dual K ⊥ B' Subtype.val ((isTranscendenceBasis_bot_iff _).2 hB')
  let El : t0 → Derivation ℚ K K := fun l => Ed ⟨ι l, hB'sub ⟨l, rfl⟩⟩
  have hEl : ∀ l m : t0, El l (ι m) = if l = m then 1 else 0 := fun l m => by
    have h := hEd.2 ⟨ι l, hB'sub ⟨l, rfl⟩⟩ ⟨ι m, hB'sub ⟨m, rfl⟩⟩
    by_cases hlm : l = m
    · subst hlm
      simp only [if_pos rfl]
      simpa using h
    · rw [if_neg hlm]
      rw [if_neg fun h' => hlm (Subtype.ext (ι.injective (congrArg Subtype.val h')))] at h
      exact h
  let V : Derivation ℚ K K → t0 → K := fun E l => E (ι l)
  let W : Fin s ⊕ (sτ : Set κ) → t0 → K := fun g => V (D2 g)
  have hexp : ∀ E : Derivation ℚ K K, V E = ∑ g, E (B g) • W g := fun E => funext fun m => by
    have h := apply_ringHom_eq_sum ext (RingHom.id K) B hB D2 hD2 E (ι m)
    simpa [V, W, Finset.sum_apply] using h
  have hspan : Submodule.span K (Set.range W) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    have hv : v = ∑ l, v l • V (El l) := by
      funext m
      simp [V, hEl, Finset.sum_apply]
    rw [hv]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    rw [hexp]
    exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  have hWl : LinearIndependent K (W ∘ Sum.inl) := by
    refine linearIndependent_iff'.2 fun S a ha i hi => ?_
    have h1 : ∀ l : t0, ∑ j ∈ S, a j * D j (ι l) = 0 := fun l => by
      have := congrFun ha l
      simpa [W, V, hD2l, Finset.sum_apply] using this
    have h2 : ∑ j ∈ S, a j * D j (ι (T i)) = 0 := by
      have hc : ∀ j, D j (ι (T i)) = ∑ l : t0, D j (ι l) * ι (d l (T i)) := fun j =>
        apply_ringHom_eq_sum ext ι Subtype.val ht0 d hd (D j) (T i)
      simp_rw [hc, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, h1]
    simpa [hDT, hi] using h2
  obtain ⟨c, σ, hcs, hli⟩ := exists_linearIndependent_completion W hWl hspan
  rw [Module.finrank_fintype_fun_eq_card, hcard] at hcs
  let δ : Fin c → Derivation ℚ K K := fun a => D2 (Sum.inr (σ a))
  let e : Fin c ⊕ Fin s ≃ Fin n := finSumFinEquiv.trans (finCongr hcs)
  let M : Fin c ⊕ Fin s → Fin n → K := fun k j => ∑ l : t0, Sum.elim δ D k (ι l) * ι (der.repr (d l) j)
  have hdx : ∀ l x, d l x = ∑ j, der.repr (d l) j * der j x := fun l x => by
    conv_lhs => rw [← der.sum_repr (d l)]
    exact sum_smul_apply _ _ _ x
  have hM : ∀ k x, Sum.elim δ D k (ι x) = ∑ j, M k j * ι (der j x) := fun k x => by
    rw [apply_ringHom_eq_sum ext ι Subtype.val ht0 d hd (Sum.elim δ D k) x]
    simp only [M, hdx, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hV : LinearIndependent K fun k (l : t0) => Sum.elim δ D k (ι l) := by
    convert hli using 1
    funext k
    rcases k with a | j
    · rfl
    · simp [W, V, hD2l]
  exact ⟨c, e, δ, _, det_ne_zero_of_linearIndependent ι e der _ M hM Subtype.val hV, fun a => hpres _,
    fun u => logJacobian_comp_eq ι e der _ M hM u⟩

end AbcNumberFields.V.Bertini
