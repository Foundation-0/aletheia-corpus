/- Reading edition
Shows ring maps commute with iterated derivations and derivation determinants, builds the
sum-complement equivalence for an embedding of finite types, and uses dual coordinates to
reduce a determinant to fewer variables.
-/

module

public import P.Arithmetic.L.LocalAndAffineFrameStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.Complete2

open IsLocalRing

namespace LocalFrameReduction

theorem map_iterDeriv {A B ι κ : Type} [CommRing A] [CommRing B] (φ : A →+* B) (d : ι → Derivation ℤ A A)
    (δ : ι → Derivation ℤ B B) (hδ : ∀ l a, δ l (φ a) = φ (d l a)) (c : κ → ι) (L : List κ) (h : A) :
    φ (iterDeriv d (L.map c) h) = iterDeriv (δ ∘ c) L (φ h) := by
  induction L with
  | nil => simp [iterDeriv]
  | cons i L ih =>
    simp only [iterDeriv, List.map_cons, List.foldr_cons, Function.comp_apply] at ih ⊢
    rw [← ih, hδ]

theorem map_derivDet {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (φ : A →+* B) (d : Fin n → Derivation ℤ A A)
    (δ : Fin n → Derivation ℤ B B) (hδ : ∀ l a, δ l (φ a) = φ (d l a)) (p : Fin n → A) :
    φ (jacobianDet4 d p) = jacobianDet4 δ fun i => φ (p i) := by
  simp only [jacobianDet4, RingHom.map_det]
  congr 1
  ext i j
  simp [hδ]

def embeddingSumComplEquiv {r n : ℕ} (l : Fin r ↪ Fin n) : Fin r ⊕ {i // i ∉ Set.range l} ≃ Fin n :=
  haveI := Classical.decPred (· ∈ Set.range l)
  (Equiv.sumCongr (Equiv.ofInjective l l.injective) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range l))

@[simp] theorem embeddingSumComplEquiv_inl {r n : ℕ} (l : Fin r ↪ Fin n) (m : Fin r) : embeddingSumComplEquiv l (Sum.inl m) = l m := by
  simp [embeddingSumComplEquiv]

@[simp] theorem embeddingSumComplEquiv_inr {r n : ℕ} (l : Fin r ↪ Fin n) (c : {i // i ∉ Set.range l}) :
    embeddingSumComplEquiv l (Sum.inr c) = c.1 := by
  simp [embeddingSumComplEquiv]

theorem derivDet_eq_of_dual_coords {B : Type} [CommRing B] {r n : ℕ} (l : Fin r ↪ Fin n) (δ : Fin n → Derivation ℤ B B)
    (u : Fin n → B) (g : Fin r → B) (hu : ∀ m, u (l m) = g m)
    (hw : ∀ i, i ∉ Set.range l → ∀ j, δ j (u i) = if i = j then 1 else 0) : jacobianDet4 δ u = jacobianDet4 (δ ∘ l) g := by
  unfold jacobianDet4
  rw [← Matrix.det_submatrix_equiv_self (embeddingSumComplEquiv l)]
  have hSubmatrixEq : (Matrix.of fun i j => δ j (u i)).submatrix (embeddingSumComplEquiv l) (embeddingSumComplEquiv l) =
      Matrix.fromBlocks (Matrix.of fun m m' => (δ ∘ l) m' (g m)) (Matrix.of fun m c => δ c.1 (g m)) 0 1 := by
    ext (s | s) (t | t)
    · simp [hu]
    · simp [hu]
    · have hNonzero : s.1 ≠ l t := fun h => s.2 ⟨t, h.symm⟩
      simp [hw s.1 s.2, hNonzero]
    · simp [hw s.1 s.2, Matrix.one_apply, Subtype.ext_iff]
  rw [hSubmatrixEq, Matrix.det_fromBlocks_zero₂₁]
  simp

end LocalFrameReduction

open LocalFrameReduction in
theorem local_frame_reduction : LocalFrameReduction := by
  intro hB hS hC hV hP A K _ _ _ ρ O n d y p h hdom hy hp hpProp hpAux hN
  obtain ⟨R, _, _, _, _, hIntegralLift, hEvalSmul, hmax, r, z, hz, hRes⟩ := hN
  let B := AdicCompletion (maximalIdeal R) R
  let _ : Algebra ℤ B := Ring.toIntAlgebra B
  let φ : A →+* B := algebraMap A B
  have hφ : ∀ a, φ a = algebraMap R B (algebraMap A R a) := fun a => IsScalarTower.algebraMap_apply A R B a
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin n → Derivation ℤ B B, ∀ l a, δ l (φ a) = φ (d l a) := by
    choose preimage6 hPreimageEq3 using fun l => hS A R (d l)
    choose auxMap4 hDeltaAux14 using fun l => hC R (maximalIdeal R) (preimage6 l)
    exact ⟨auxMap4, fun l a => by rw [hφ, hφ, ← hPreimageEq3]; exact hDeltaAux14 l _⟩
  have : Module.Flat A B := Module.Flat.trans A R B
  have : IsLocalHom φ := by
    refine ⟨fun a ha => ?_⟩
    by_contra hna
    have h1 : algebraMap A R a ∈ maximalIdeal R :=
      hmax ▸ Ideal.mem_map_of_mem _ ((IsLocalRing.mem_maximalIdeal _).2 hna)
    rw [hφ] at ha
    exact (IsLocalRing.mem_maximalIdeal _).1 h1 (isUnit_of_map_unit _ _ ha)
  obtain ⟨F, _, O', ι, ρ', hcomm, hValSub, hcomap⟩ := hV A B K ρ O hdom
  have hRhoComm : ∀ a, ρ' (φ a) = ι (ρ a) := fun a => RingHom.congr_fun hcomm a
  have hSpanMaximal : Ideal.span (Set.range fun i => φ (p i)) = maximalIdeal B := by
    have hMapMaximal : Ideal.map φ (maximalIdeal A) = maximalIdeal B := by
      rw [AdicCompletion.maximalIdeal_eq_map, ← congrArg (Ideal.map (algebraMap R B)) hmax, Ideal.map_map,
        ← IsScalarTower.algebraMap_eq]
    rw [← hMapMaximal, ← hp, Ideal.map_span, ← Set.range_comp]
    rfl
  have hunit : IsUnit (jacobianDet4 δ fun i => φ (p i)) := by
    have := hpProp.map φ
    rwa [map_derivDet φ d δ hδ] at this
  obtain ⟨l, hl⟩ := hP B n r δ (fun i => φ (p i)) z hSpanMaximal hunit hz
  let v := O'.valuation.comap ρ'
  have hAssociatedProd : Associated (φ h) (∏ i, z i) := by rw [hφ]; exact hRes
  have hv1 : ∀ a, v a ≤ 1 := fun a => (O'.valuation_le_one_iff _).2 (hValSub.1 a)
  have hz' : ∀ i, v (z i) ≠ 0 ∧ v (z i) < 1 := by
    intro i
    refine ⟨?_, hValSub.2 (z i) (hz.1 i)⟩
    obtain ⟨w, hw⟩ := hAssociatedProd
    have hProdNeZero : ρ' (∏ i, z i) ≠ 0 := by
      rw [← hw, map_mul, hRhoComm]
      exact mul_ne_zero ((map_ne_zero ι).2 hpAux) ((w.isUnit.map ρ').ne_zero)
    rw [map_prod, Finset.prod_ne_zero_iff] at hProdNeZero
    exact (Valuation.ne_zero_iff O'.valuation).2 (hProdNeZero i (Finset.mem_univ i))
  obtain ⟨witnessList, hlen, hNonzero, hineq⟩ := hB B O'.ValueGroup v r (δ ∘ l) z (φ h) hv1 hz' hl hAssociatedProd
  let u : Fin n → A := fun i => Sum.elim (fun m => iterDeriv d ((witnessList m).map l) h) (fun c => y c.1)
    ((embeddingSumComplEquiv l).symm i)
  have hul : ∀ m, u (l m) = iterDeriv d ((witnessList m).map l) h := by
    intro m
    simp only [u, ← embeddingSumComplEquiv_inl l m, Equiv.symm_apply_apply, Sum.elim_inl]
  have huc : ∀ c : {i // i ∉ Set.range l}, u c.1 = y c.1 := by
    intro c
    simp only [u, ← embeddingSumComplEquiv_inr l c, Equiv.symm_apply_apply, Sum.elim_inr]
  have hMapDetEq : φ (jacobianDet4 d u) = jacobianDet4 (δ ∘ l) fun m => iterDeriv (δ ∘ l) (witnessList m) (φ h) := by
    rw [map_derivDet φ d δ hδ]
    refine derivDet_eq_of_dual_coords l δ _ _ (fun m => by rw [hul, map_iterDeriv φ d δ hδ]) ?_
    intro i hi j
    rw [show i = (⟨i, hi⟩ : {i // i ∉ Set.range l}).1 from rfl, huc, hδ, hy]
    split_ifs <;> simp
  have hrn : r ≤ n := by simpa using Fintype.card_le_of_embedding l
  refine ⟨u, fun i => ?_, fun h0 => hNonzero ?_, ?_⟩
  · rcases hs : (embeddingSumComplEquiv l).symm i with m | c
    · exact Or.inr ⟨(witnessList m).map l, by simpa using (hlen m).trans_le hrn, by simp [u, hs]⟩
    · exact Or.inl ⟨c.1, by simp [u, hs]⟩
  · change O'.valuation (ρ' _) = 0
    rw [← hMapDetEq, hRhoComm, h0, map_zero, map_zero]
  · have hequiv : (O'.valuation.comap ι).IsEquiv O.valuation :=
      Valuation.isEquiv_of_val_le_one fun x => by
        rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff,
          ValuationSubring.valuation_le_one_iff, ← hcomap, ValuationSubring.mem_comap]
    rw [← map_prod O.valuation, ← map_prod ρ, ← map_mul O.valuation, ← map_mul ρ]
    refine (hequiv _ _).1 ?_
    simp only [Valuation.comap_apply, map_mul, ← hRhoComm, hMapDetEq]
    change v (φ (∏ i, u i)) ≤ v (φ h) * v (jacobianDet4 (δ ∘ l) fun m => iterDeriv (δ ∘ l) (witnessList m) (φ h))
    rw [map_prod, map_prod, ← (embeddingSumComplEquiv l).prod_comp, Fintype.prod_sum_type]
    simp only [embeddingSumComplEquiv_inl, embeddingSumComplEquiv_inr, hul, huc, map_iterDeriv φ d δ hδ]
    calc _ ≤ ∏ m, v (iterDeriv (δ ∘ l) (witnessList m) (φ h)) :=
          mul_le_of_le_one_right' (Finset.prod_le_one fun c _ => hv1 _)
      _ ≤ _ := hineq

end ArithmeticCore.Complete2
