module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.IntegralDirections.Slopes

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal.IntegralDirections.Generic
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four
open Fintype (card)
open AbcNumberFields.Extra.Towers.Normal.IntegralDirections.Slopes

section Bottom

theorem algebraicIndependent_bot_iff {F ι : Type} [Field F] [CharZero F] (x : ι → F) :
    AlgebraicIndependent (⊥ : IntermediateField ℚ F) x ↔ AlgebraicIndependent ℚ x := by
  have h := algebraicIndependent_ringHom_iff_of_comp_eq (x := x) (R := ℚ) (S := (⊥ : IntermediateField ℚ F))
    (A := F) (B := F) (IntermediateField.botEquiv ℚ F).symm.toRingEquiv (RingHom.id F) (fun _ _ h => h)
    (RingHom.ext_rat _ _)
  simpa using h

theorem isTranscendenceBasis_bot_iff {F ι : Type} [Field F] [CharZero F] (x : ι → F) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ F) x ↔ IsTranscendenceBasis ℚ x := by
  simp only [IsTranscendenceBasis, AlgebraicIndepOn, algebraicIndependent_bot_iff]

theorem isAlgebraic_adjoin_of_top {k : Type} [Field k] [CharZero k] (G : Set k)
    (hG : IntermediateField.adjoin ℚ G = ⊤) : Algebra.IsAlgebraic (Algebra.adjoin ℚ G) k := by
  constructor
  intro x
  have hx : x ∈ IntermediateField.adjoin ℚ G := hG ▸ IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  by_cases h0 : s = 0
  · rw [h0, div_zero]
    exact isAlgebraic_zero
  · refine ⟨Polynomial.C (⟨s, hs⟩ : Algebra.adjoin ℚ G) * Polynomial.X - Polynomial.C ⟨r, hr⟩, ?_, ?_⟩
    · intro h
      have h1 := congrArg (fun p => Polynomial.coeff p 1) h
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, ite_true,
        Polynomial.coeff_zero] at h1
      apply h0
      have h2 := congrArg Subtype.val h1
      simpa using h2
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change s * (r / s) - r = 0
      field_simp
      ring

end Bottom

section Generic
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] [CharZero k] {s r : ℕ}
  (𝒮 : Sheet γ s (σ ⊕ Fin r)) (ck : γ → k)

abbrev GenericField (k : Type) [Field k] (s : ℕ) : Type := AlgebraicClosure (FractionRing (MvPolynomial (Fin s) k))

def genericT : Fin s → GenericField k s := fun i => algebraMap (MvPolynomial (Fin s) k) _ (X i)

theorem exists_derivation_extending (hDual : Bertini.DualDerivations) (hExt : Bertini.DerivationExt)
    (hfg : (⊤ : IntermediateField ℚ k).FG) (D : Derivation ℚ k k) (K : Type) [Field K] [CharZero K] [Algebra k K] :
    ∃ δ : Derivation ℚ K K, ∀ x, δ (algebraMap k K x) = algebraMap k K (D x) := by
  classical
  have : IsScalarTower ℚ k K := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  obtain ⟨G, hG⟩ := hfg
  have := isAlgebraic_adjoin_of_top (G : Set k) hG
  obtain ⟨t, htG, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (A := k) (G : Set k)
  have : Fintype t := ((G.finite_toSet).subset htG).fintype
  obtain ⟨T', hT'⟩ := exists_isTranscendenceBasis k K
  have hx := ht.sumElim_comp (A := K) hT'
  rw [← isTranscendenceBasis_bot_iff] at hx
  obtain ⟨part, hpart⟩ := hDual K ⊥ _ _ hx
  have hp : ∀ j i : t, part (Sum.inr j) (algebraMap k K i) = if j = i then 1 else 0 := fun j i => by
    simpa using hpart.2 (Sum.inr j) (Sum.inr i)
  let δ : Derivation ℚ K K := ∑ i : t, algebraMap k K (D i) • part (Sum.inr i)
  refine ⟨δ, ?_⟩
  let d1 : Derivation ℚ k K := δ.compAlgebraMap k
  let d2 : Derivation ℚ k K := (Algebra.linearMap k K).compDer D
  have key := hExt k ⊥ K t (↑) ((isTranscendenceBasis_bot_iff _).mpr ht) (d1 - d2) ?_ ?_
  · intro x
    have := congrArg (fun d : Derivation ℚ k K => d x) key
    simpa [sub_eq_zero, d1, d2] using this
  · intro x hx
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact Derivation.map_algebraMap _ q
  · intro i
    simp [d1, d2, δ, hp, Algebra.smul_def]

theorem logSlope_derivation {γ' σ' S : Type} [Fintype γ'] [Fintype σ'] [DecidableEq σ'] [Field S] {s' r' : ℕ}
    (𝒯 : Sheet γ' s' (σ' ⊕ Fin r')) (hSlope : DerivationSlope) (d : Derivation ℤ S S) (c : γ' → S)
    (t : Fin s' → S) (ϑ : S) (hW : evalRoot c t ϑ 𝒯.W = 0) (hW' : evalRoot c t ϑ (Polynomial.derivative 𝒯.W) ≠ 0)
    (hB : evalRoot c t ϑ 𝒯.B ≠ 0) (l : σ' ⊕ Fin r') (hA : evalRoot c t ϑ (𝒯.A l) ≠ 0) :
    𝒯.logSlope c t ϑ (Sum.elim (d ∘ c) (d ∘ t)) l = d (𝒯.coord c t ϑ l) / 𝒯.coord c t ϑ l := by
  unfold Sheet.logSlope Sheet.coord
  rw [← hSlope γ' σ' S s' r' 𝒯 d c t ϑ _ hW hW', ← hSlope γ' σ' S s' r' 𝒯 d c t ϑ _ hW hW',
    Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem isIntegral_adjoin_of_mem_range {k' K : Type} [Field k'] [Field K] [CharZero K] [Algebra k' K]
    (κ' : IntermediateField ℚ K) (hκ' : ∀ x, x ∈ κ' → x ∈ Set.range (algebraMap k' K)) (R : Set K) (x : K)
    (h : IsIntegral (Algebra.adjoin κ' R) x) : IsIntegral (Algebra.adjoin k' R) x := by
  have hle : ∀ y ∈ Algebra.adjoin κ' R, y ∈ Algebra.adjoin k' R := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem z hz => exact Algebra.subset_adjoin hz
    | algebraMap z =>
      obtain ⟨a, ha⟩ := hκ' z z.2
      change (z : K) ∈ _
      rw [← ha]
      exact Subalgebra.algebraMap_mem _ a
    | add y z _ _ hy hz => exact add_mem hy hz
    | mul y z _ _ hy hz => exact mul_mem hy hz
  let φ : Algebra.adjoin κ' R →+* Algebra.adjoin k' R :=
    { toFun := fun a => ⟨a, hle a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact IsIntegral.map_of_comp_eq φ (RingHom.id K) (by ext; rfl) h

theorem isIntegral_of_logPlace (hLog : Bertini.LogPlace) (hSlope : DerivationSlope) {K : Type} [Field K]
    [CharZero K] [Algebra k K] (κ' : IntermediateField ℚ K) (hκ' : ∀ x, x ∈ κ' ↔ x ∈ Set.range (algebraMap k K))
    (hfg : (⊤ : IntermediateField κ' K).FG) (D : Derivation ℚ k k) (δ : Derivation ℚ K K)
    (hδ : ∀ x, δ (algebraMap k K x) = algebraMap k K (D x)) (t : Fin s → K) (ϑ : K)
    (hW : aeval (point t ϑ) (subst ck 𝒮.W) = 0) (I : Fin s → σ ⊕ Fin r)
    (hd : aeval (point t ϑ) (slopeDen 𝒮 ck * minorNum 𝒮 ck I) ≠ 0) (l : σ ⊕ Fin r) :
    IsIntegral (Algebra.adjoin k (Set.range fun I' =>
        aeval (point t ϑ) (minorNum 𝒮 ck I') / aeval (point t ϑ) (minorNum 𝒮 ck I)))
      (aeval (point t ϑ) (reducedNum 𝒮 ck (fun g => D (ck g)) I l) /
        aeval (point t ϑ) (slopeDen 𝒮 ck * minorNum 𝒮 ck I)) := by
  classical
  have hP : aeval (point t ϑ) (slopeDen 𝒮 ck) ≠ 0 := by
    rw [map_mul] at hd; exact left_ne_zero_of_mul hd
  have hμ : aeval (point t ϑ) (minorNum 𝒮 ck I) ≠ 0 := by
    rw [map_mul] at hd; exact right_ne_zero_of_mul hd
  have hP' := hP
  simp only [slopeDen, map_mul, map_prod] at hP'
  have hW' : evalRoot (algebraMap k K ∘ ck) t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 := by
    rw [evalRoot_eq_aeval]; exact left_ne_zero_of_mul (left_ne_zero_of_mul hP')
  have hB : evalRoot (algebraMap k K ∘ ck) t ϑ 𝒮.B ≠ 0 := by
    rw [evalRoot_eq_aeval]; exact right_ne_zero_of_mul (left_ne_zero_of_mul hP')
  have hA : ∀ l', evalRoot (algebraMap k K ∘ ck) t ϑ (𝒮.A l') ≠ 0 := by
    intro l'; rw [evalRoot_eq_aeval]
    exact (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hP')) l' (Finset.mem_univ _)
  have hW0 : evalRoot (algebraMap k K ∘ ck) t ϑ 𝒮.W = 0 := by rw [evalRoot_eq_aeval]; exact hW
  have hmin : ∀ J, 𝒮.minor (algebraMap k K ∘ ck) t ϑ J * aeval (point t ϑ) (slopeDen 𝒮 ck) ^ s =
      aeval (point t ϑ) (minorNum 𝒮 ck J) := fun J => minor_mul_slopeDen 𝒮 ck t ϑ hP J
  have hmI : 𝒮.minor (algebraMap k K ∘ ck) t ϑ I ≠ 0 := by
    intro h; apply hμ; rw [← hmin I, h, zero_mul]
  have hz : algebraMap k K ∘ (Sum.elim (fun g => D (ck g)) 0 : γ ⊕ Fin s → k) =
      Sum.elim (algebraMap k K ∘ fun g => D (ck g)) 0 := by
    funext x; cases x <;> simp
  have hlog : ∀ l', 𝒮.logSlope (algebraMap k K ∘ ck) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (ck g)) 0) l' *
      aeval (point t ϑ) (slopeDen 𝒮 ck) = aeval (point t ϑ) (logNum 𝒮 ck (Sum.elim (fun g => D (ck g)) 0) l') := by
    intro l'; rw [← hz]; exact logSlope_mul_slopeDen 𝒮 ck t ϑ _ hP l'
  have hV : aeval (point t ϑ) (reducedNum 𝒮 ck (fun g => D (ck g)) I l) /
      aeval (point t ϑ) (slopeDen 𝒮 ck * minorNum 𝒮 ck I) =
      (𝒮.logSlope (algebraMap k K ∘ ck) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (ck g)) 0) l *
          𝒮.minor (algebraMap k K ∘ ck) t ϑ I -
        ∑ i, 𝒮.logSlope (algebraMap k K ∘ ck) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (ck g)) 0) (I i) *
          𝒮.minor (algebraMap k K ∘ ck) t ϑ (Function.update I i l)) / 𝒮.minor (algebraMap k K ∘ ck) t ϑ I := by
    have hnum : aeval (point t ϑ) (reducedNum 𝒮 ck (fun g => D (ck g)) I l) =
        aeval (point t ϑ) (slopeDen 𝒮 ck) ^ (s + 1) *
        (𝒮.logSlope (algebraMap k K ∘ ck) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (ck g)) 0) l *
          𝒮.minor (algebraMap k K ∘ ck) t ϑ I -
        ∑ i, 𝒮.logSlope (algebraMap k K ∘ ck) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (ck g)) 0) (I i) *
          𝒮.minor (algebraMap k K ∘ ck) t ϑ (Function.update I i l)) := by
      simp only [reducedNum, map_sub, map_mul, map_sum, ← hlog, ← hmin]
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    have hden : aeval (point t ϑ) (slopeDen 𝒮 ck * minorNum 𝒮 ck I) =
        aeval (point t ϑ) (slopeDen 𝒮 ck) ^ (s + 1) * 𝒮.minor (algebraMap k K ∘ ck) t ϑ I := by
      rw [map_mul, ← hmin]; ring
    rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero _ hP)]
  by_contra hnot
  have hnot' : ¬ IsIntegral (Algebra.adjoin κ' (Set.range fun I' =>
      aeval (point t ϑ) (minorNum 𝒮 ck I') / aeval (point t ϑ) (minorNum 𝒮 ck I)))
      (aeval (point t ϑ) (reducedNum 𝒮 ck (fun g => D (ck g)) I l) /
        aeval (point t ϑ) (slopeDen 𝒮 ck * minorNum 𝒮 ck I)) :=
    fun h => hnot (isIntegral_adjoin_of_mem_range κ' (fun x hx => (hκ' x).1 hx) _ _ h)
  have hAfg : (Algebra.adjoin κ' (Set.range fun I' =>
      aeval (point t ϑ) (minorNum 𝒮 ck I') / aeval (point t ϑ) (minorNum 𝒮 ck I))).FG := by
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image]
    exact Subalgebra.fg_adjoin_finset _
  obtain ⟨O, hAO, hρO, hδO⟩ := hLog K κ' hfg _ hAfg _ hnot'
  have hpres : Bertini.Preserves κ' δ := by
    intro x hx
    obtain ⟨y, rfl⟩ := (hκ' x).1 hx
    rw [hδ]; exact (hκ' _).2 ⟨_, rfl⟩
  obtain ⟨E, hE, hEO⟩ := hδO δ hpres
  have hdc : ((δ - E).restrictScalars ℤ : Derivation ℤ K K) ∘ (algebraMap k K ∘ ck) =
      algebraMap k K ∘ fun g => D (ck g) := by
    funext g
    simp only [Function.comp_apply, Derivation.restrictScalars_apply, Derivation.coe_sub, Pi.sub_apply, hδ,
      hE _ ((hκ' _).2 ⟨_, rfl⟩), sub_zero]
  have hw : ∀ l', 𝒮.logSlope (algebraMap k K ∘ ck) t ϑ
      (Sum.elim (algebraMap k K ∘ fun g => D (ck g)) (((δ - E).restrictScalars ℤ : Derivation ℤ K K) ∘ t)) l' ∈ O := by
    intro l'
    rw [← hdc, logSlope_derivation 𝒮 hSlope _ _ t ϑ hW0 hW' hB l' (hA l')]
    exact hEO _
  apply hρO
  rw [hV, logSlope_reduced_eq 𝒮 (algebraMap k K ∘ ck) t ϑ I _ 0
    (((δ - E).restrictScalars ℤ : Derivation ℤ K K) ∘ t) l, sub_div, Finset.sum_div]
  refine sub_mem ?_ (sum_mem fun i _ => ?_)
  · rw [mul_div_assoc, div_self hmI, mul_one]; exact hw l
  · rw [mul_div_assoc]
    refine mul_mem (hw _) ?_
    have : 𝒮.minor (algebraMap k K ∘ ck) t ϑ (Function.update I i l) / 𝒮.minor (algebraMap k K ∘ ck) t ϑ I =
        aeval (point t ϑ) (minorNum 𝒮 ck (Function.update I i l)) / aeval (point t ϑ) (minorNum 𝒮 ck I) := by
      rw [← hmin, ← hmin, mul_div_mul_right _ _ (pow_ne_zero _ hP)]
    rw [this]
    exact hAO _ (Algebra.subset_adjoin ⟨_, rfl⟩)

abbrev genericSubfield (ϑ : GenericField k s) : IntermediateField k (GenericField k s) :=
  IntermediateField.adjoin k (Set.range genericT ∪ {ϑ})

def genericSubT (ϑ : GenericField k s) : Fin s → genericSubfield ϑ :=
  fun i => ⟨genericT i, IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)⟩

def genericSubRoot (ϑ : GenericField k s) : genericSubfield ϑ :=
  ⟨ϑ, IntermediateField.subset_adjoin _ _ (Or.inr rfl)⟩

omit [CharZero k] in
theorem val_comp_point (ϑ : GenericField k s) :
    (genericSubfield ϑ).val ∘ point (genericSubT ϑ) (genericSubRoot ϑ) = point genericT ϑ := by
  funext o
  cases o <;> rfl

omit [CharZero k] in
theorem val_aeval_point (ϑ : GenericField k s) (p : MvPolynomial (Option (Fin s)) k) :
    (genericSubfield ϑ).val (aeval (point (genericSubT ϑ) (genericSubRoot ϑ)) p) = aeval (point genericT ϑ) p := by
  rw [MvPolynomial.comp_aeval_apply, ← val_comp_point ϑ]
  rfl

abbrev baseField (K : Type) [Field K] [CharZero K] [Algebra k K] : IntermediateField ℚ K :=
  (⊥ : IntermediateField k K).restrictScalars ℚ

theorem mem_baseField {K : Type} [Field K] [CharZero K] [Algebra k K] (x : K) :
    x ∈ baseField (k := k) K ↔ x ∈ Set.range (algebraMap k K) := by
  rw [IntermediateField.mem_restrictScalars, IntermediateField.mem_bot]

theorem fg_genericSubfield (ϑ : GenericField k s) :
    (⊤ : IntermediateField (baseField (k := k) (genericSubfield ϑ)) (genericSubfield ϑ)).FG := by
  classical
  refine ⟨(Finset.univ.image (genericSubT ϑ)) ∪ {genericSubRoot ϑ}, ?_⟩
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  refine IntermediateField.adjoin_induction (p := fun y hy => (⟨y, hy⟩ : genericSubfield ϑ) ∈
    IntermediateField.adjoin (baseField (k := k) (genericSubfield ϑ))
      (↑((Finset.univ.image (genericSubT ϑ)) ∪ {genericSubRoot ϑ}) : Set (genericSubfield ϑ))) k ?_ ?_ ?_ ?_ ?_ hx
  · rintro y (⟨i, rfl⟩ | rfl)
    · exact IntermediateField.subset_adjoin _ _ (by simp [genericSubT])
    · exact IntermediateField.subset_adjoin _ _ (by simp [genericSubRoot])
  · intro a
    have hmem : (algebraMap k (genericSubfield ϑ) a) ∈ baseField (k := k) (genericSubfield ϑ) :=
      (mem_baseField _).2 ⟨a, rfl⟩
    exact IntermediateField.algebraMap_mem _ (⟨_, hmem⟩ : baseField (k := k) (genericSubfield ϑ))
  · intro y z hy hz py pz
    exact IntermediateField.add_mem _ py pz
  · intro y hy py
    exact IntermediateField.inv_mem _ py
  · intro y z hy hz py pz
    exact IntermediateField.mul_mem _ py pz

omit [CharZero k] in
theorem isIntegral_adjoin_map {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (f : A →ₐ[k] B)
    (R : Set A) {x : A} (hx : IsIntegral (Algebra.adjoin k R) x) : IsIntegral (Algebra.adjoin k (f '' R)) (f x) := by
  have hle : ∀ a : Algebra.adjoin k R, f a ∈ Algebra.adjoin k (f '' R) := fun a => by
    rw [← AlgHom.map_adjoin]
    exact ⟨a, a.2, rfl⟩
  refine IsIntegral.map_of_comp_eq (((f.comp (Algebra.adjoin k R).val).codRestrict _ hle).toRingHom)
    f.toRingHom ?_ hx
  ext a
  rfl

theorem isIntegral_generic (hLog : Bertini.LogPlace) (hDual : Bertini.DualDerivations)
    (hExt : Bertini.DerivationExt) (hSlope : DerivationSlope) (hfg : (⊤ : IntermediateField ℚ k).FG)
    (D : Derivation ℚ k k) (ϑ : GenericField k s) (hW : aeval (point genericT ϑ) (subst ck 𝒮.W) = 0)
    (I : Fin s → σ ⊕ Fin r) (hd : aeval (point genericT ϑ) (slopeDen 𝒮 ck * minorNum 𝒮 ck I) ≠ 0)
    (l : σ ⊕ Fin r) :
    IsIntegral (Algebra.adjoin k (Set.range fun I' =>
        aeval (point genericT ϑ) (minorNum 𝒮 ck I') / aeval (point genericT ϑ) (minorNum 𝒮 ck I)))
      (aeval (point genericT ϑ) (reducedNum 𝒮 ck (fun g => D (ck g)) I l) /
        aeval (point genericT ϑ) (slopeDen 𝒮 ck * minorNum 𝒮 ck I)) := by
  obtain ⟨δ, hδ⟩ := exists_derivation_extending hDual hExt hfg D (genericSubfield ϑ)
  have hW' : aeval (point (genericSubT ϑ) (genericSubRoot ϑ)) (subst ck 𝒮.W) = 0 := by
    apply Subtype.val_injective
    exact (val_aeval_point ϑ _).trans hW
  have hd' : aeval (point (genericSubT ϑ) (genericSubRoot ϑ)) (slopeDen 𝒮 ck * minorNum 𝒮 ck I) ≠ 0 := by
    intro h
    apply hd
    rw [← val_aeval_point, h]
    rfl
  have key := isIntegral_of_logPlace 𝒮 ck hLog hSlope (baseField (k := k) (genericSubfield ϑ)) mem_baseField
    (fg_genericSubfield ϑ) D δ hδ (genericSubT ϑ) (genericSubRoot ϑ) hW' I hd' l
  have hmap := isIntegral_adjoin_map (genericSubfield ϑ).val _ key
  have hset : (genericSubfield ϑ).val '' (Set.range fun I' =>
      aeval (point (genericSubT ϑ) (genericSubRoot ϑ)) (minorNum 𝒮 ck I') /
        aeval (point (genericSubT ϑ) (genericSubRoot ϑ)) (minorNum 𝒮 ck I)) =
      Set.range fun I' => aeval (point genericT ϑ) (minorNum 𝒮 ck I') / aeval (point genericT ϑ) (minorNum 𝒮 ck I) := by
    rw [← Set.range_comp]
    congr 1
    funext I'
    rw [Function.comp_apply, map_div₀, val_aeval_point, val_aeval_point]
  rw [hset, map_div₀, val_aeval_point, val_aeval_point] at hmap
  exact hmap
end Generic
end AbcNumberFields.Extra.Towers.Normal.IntegralDirections.Generic
