import Ising.Shared.HighField.Operator.LimitPush
import Ising.Shared.HighField.Operator.TorusRow

/-!
# AOO construction, stage S9: the reduction `ℤ² → (ℤ/L)²` on the union algebras

The reduction `π_L : ℤ² → (ℤ/L)²` (`aooLimitProj`) maps finite sets to finite sets
(`aooLimitImg`), compatibly with unions, and so induces continuous algebra homomorphisms of norm
at most one

* `aooLimitPi L` from the incoming algebra `𝒜` to the incoming algebra of the layer torus
  (the restriction of an incoming series to the `L`-periodic configurations), and
* `aooLimitPiMix L` between the mixed algebras.

This file records their compatibility with the activities (`aooLimitPi_aooAlpha`), with the
inclusion of the incoming algebra (`aooLimitPiMix_aooMixOfAlg`), with the constant coefficient
(`aooLimitPi_apply_empty`) and with the outgoing coefficients
(`aooLimit_slice_piMix`, `aooLimit_sum_slice_piMix`), and the injectivity of `π_L` on sets whose
coordinate differences are smaller than `L` (`aooLimitSmall`, `aooLimitProj_injOn`).
-/

open Finset

namespace Ising3D

noncomputable section

/-! ### The reduction modulo `L` -/

/-- The reduction `π_L : ℤ² → (ℤ/L)²` modulo `L`. -/
def aooLimitProj (L : ℕ) : AooL2 →+ AooTL L :=
  (Int.castAddHom (ZMod L)).prodMap (Int.castAddHom (ZMod L))

/-- The reduction modulo `L` in coordinates. -/
theorem aooLimitProj_apply (L : ℕ) (x : AooL2) :
    aooLimitProj L x = ((x.1 : ZMod L), (x.2 : ZMod L)) := rfl

/-- The image `π_L(A)` in the layer torus of a finite subset of the layer. -/
def aooLimitImg (L : ℕ) (A : Finset AooL2) : Finset (AooTL L) := A.image (aooLimitProj L)

/-- Membership in the image of a finite set. -/
theorem mem_aooLimitImg {L : ℕ} {A : Finset AooL2} {y : AooTL L} :
    y ∈ aooLimitImg L A ↔ ∃ a ∈ A, aooLimitProj L a = y := Finset.mem_image

/-- The image of the empty set. -/
@[simp]
theorem aooLimitImg_empty (L : ℕ) : aooLimitImg L ∅ = ∅ := Finset.image_empty _

/-- The image of a set is empty exactly when the set is empty. -/
theorem aooLimitImg_eq_empty {L : ℕ} {A : Finset AooL2} : aooLimitImg L A = ∅ ↔ A = ∅ :=
  Finset.image_eq_empty

/-- The image of a nonempty set is nonempty. -/
theorem aooLimitImg_nonempty {L : ℕ} {A : Finset AooL2} (hA : A.Nonempty) :
    (aooLimitImg L A).Nonempty := hA.image _

/-- The image of a union. -/
theorem aooLimitImg_union (L : ℕ) (A B : Finset AooL2) :
    aooLimitImg L (A ∪ B) = aooLimitImg L A ∪ aooLimitImg L B := Finset.image_union A B

/-- The image of a singleton. -/
theorem aooLimitImg_singleton (L : ℕ) (a : AooL2) :
    aooLimitImg L {a} = {aooLimitProj L a} := Finset.image_singleton _ a

/-- The image does not increase the cardinality. -/
theorem aooLimitImg_card_le (L : ℕ) (A : Finset AooL2) : (aooLimitImg L A).card ≤ A.card :=
  Finset.card_image_le

/-- The image of a translate is the translate of the image. -/
theorem aooLimitImg_aooShiftSet (L : ℕ) (x : AooL2) (A : Finset AooL2) :
    aooLimitImg L (aooShiftSet x A) = (aooLimitImg L A).image (· + aooLimitProj L x) := by
  unfold aooLimitImg aooShiftSet
  rw [Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun a _ ↦ ?_
  simp only [Function.comp_apply, map_add]

/-- A finite subset of the layer is `D`-small if its coordinate differences are at most `D`. -/
def aooLimitSmall (D : ℕ) (A : Finset AooL2) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a.1 - b.1 ≤ D ∧ a.2 - b.2 ≤ D

/-- Smallness is monotone in the bound. -/
theorem aooLimitSmall_mono {D D' : ℕ} (h : D ≤ D') {A : Finset AooL2}
    (hA : aooLimitSmall D A) : aooLimitSmall D' A := by
  intro a ha b hb
  have h1 := hA a ha b hb
  have h2 : (D : ℤ) ≤ D' := by exact_mod_cast h
  exact ⟨h1.1.trans h2, h1.2.trans h2⟩

/-- Smallness is invariant under translations. -/
theorem aooLimitSmall_aooShiftSet {D : ℕ} (x : AooL2) {A : Finset AooL2} :
    aooLimitSmall D (aooShiftSet x A) ↔ aooLimitSmall D A := by
  constructor
  · intro h a ha b hb
    have h1 := h (a + x) (mem_aooShiftSet.2 (by simpa using ha)) (b + x)
      (mem_aooShiftSet.2 (by simpa using hb))
    simpa using h1
  · intro h a ha b hb
    have h1 := h (a - x) (mem_aooShiftSet.1 ha) (b - x) (mem_aooShiftSet.1 hb)
    simpa using h1

/-- Subsets of small sets are small. -/
theorem aooLimitSmall_subset {D : ℕ} {A B : Finset AooL2} (h : A ⊆ B)
    (hB : aooLimitSmall D B) : aooLimitSmall D A :=
  fun a ha b hb ↦ hB a (h ha) b (h hb)

/-- The empty set is small. -/
theorem aooLimitSmall_empty (D : ℕ) : aooLimitSmall D ∅ := fun a ha ↦ by simp at ha

/-- Every finite set is small for a large enough bound. -/
theorem aooLimitSmall_exists (A : Finset AooL2) : ∃ D : ℕ, aooLimitSmall D A := by
  refine ⟨2 * A.sup (fun a ↦ a.1.natAbs + a.2.natAbs), fun a ha b hb ↦ ?_⟩
  have h1 : a.1.natAbs + a.2.natAbs ≤ A.sup (fun a ↦ a.1.natAbs + a.2.natAbs) :=
    Finset.le_sup (f := fun a : AooL2 ↦ a.1.natAbs + a.2.natAbs) ha
  have h2 : b.1.natAbs + b.2.natAbs ≤ A.sup (fun a ↦ a.1.natAbs + a.2.natAbs) :=
    Finset.le_sup (f := fun a : AooL2 ↦ a.1.natAbs + a.2.natAbs) hb
  push_cast
  omega

/-- **No collisions**: the reduction modulo `L` is injective on a `D`-small set when `D < L`. -/
theorem aooLimitProj_injOn {D L : ℕ} (hDL : D < L) {A : Finset AooL2}
    (hA : aooLimitSmall D A) : Set.InjOn (aooLimitProj L) A := by
  intro a ha b hb hab
  have hL : (D : ℤ) < L := by exact_mod_cast hDL
  have h1 := hA a ha b hb
  have h2 := hA b hb a ha
  have e1 : (a.1 : ZMod L) = b.1 := congrArg Prod.fst hab
  have e2 : (a.2 : ZMod L) = b.2 := congrArg Prod.snd hab
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e1 e2
  refine Prod.ext ?_ ?_
  · have h0 : b.1 - a.1 = 0 :=
      Int.eq_zero_of_abs_lt_dvd e1 (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  · have h0 : b.2 - a.2 = 0 :=
      Int.eq_zero_of_abs_lt_dvd e2 (abs_lt.2 ⟨by omega, by omega⟩)
    omega

/-- On a set without collisions, the image of the set minus a point is the image minus the
image of the point. -/
theorem aooLimitImg_erase {L : ℕ} {A : Finset AooL2} (hinj : Set.InjOn (aooLimitProj L) A)
    {i : AooL2} (hi : i ∈ A) :
    aooLimitImg L (A.erase i) = (aooLimitImg L A).erase (aooLimitProj L i) := by
  ext y
  simp only [mem_aooLimitImg, Finset.mem_erase]
  constructor
  · rintro ⟨a, ⟨hne, ha⟩, rfl⟩
    exact ⟨fun h ↦ hne (hinj ha hi h), a, ha, rfl⟩
  · rintro ⟨hne, a, ha, rfl⟩
    exact ⟨a, ⟨fun h ↦ hne (h ▸ rfl), ha⟩, rfl⟩

/-- On a set without collisions the image has the same cardinality. -/
theorem aooLimitImg_card {L : ℕ} {A : Finset AooL2} (hinj : Set.InjOn (aooLimitProj L) A) :
    (aooLimitImg L A).card = A.card := Finset.card_image_of_injOn hinj

/-! ### The induced homomorphisms -/

/-- The index morphism `B ↦ π_L(B)` of the incoming algebras. -/
def aooLimitHomIn (L : ℕ) : AooLimitHom (Finset AooL2) (Finset (AooTL L)) where
  toFun := aooLimitImg L
  map_bot := Finset.image_empty _
  map_sup := fun A B ↦ aooLimitImg_union L A B
  wt_le := fun A ↦ by
    rw [aooWt_finset, aooWt_finset]
    have h : ((aooLimitImg L A).card : ℝ) ≤ A.card := by
      exact_mod_cast aooLimitImg_card_le L A
    linarith

/-- The index morphism `(C, B) ↦ (π_L(C), π_L(B))` of the mixed algebras. -/
def aooLimitHomMix (L : ℕ) :
    AooLimitHom (Finset AooL2 × Finset AooL2) (Finset (AooTL L) × Finset (AooTL L)) where
  toFun := fun p ↦ (aooLimitImg L p.1, aooLimitImg L p.2)
  map_bot := Prod.ext (Finset.image_empty _) (Finset.image_empty _)
  map_sup := fun p q ↦ Prod.ext (aooLimitImg_union L p.1 q.1) (aooLimitImg_union L p.2 q.2)
  wt_le := fun p ↦ by
    rw [aooWt_prod, aooWt_prod]
    have h : ((aooLimitImg L p.2).card : ℝ) ≤ p.2.card := by
      exact_mod_cast aooLimitImg_card_le L p.2
    linarith

/-- The homomorphism `Π_L` from the incoming algebra to the incoming algebra of the layer
torus induced by the reduction modulo `L`: `n_B ↦ n_{π_L(B)}`. -/
abbrev aooLimitPi (L : ℕ) : AooAlg →L[ℂ] AooWl1 (Finset (AooTL L)) :=
  aooLimitPush (aooLimitHomIn L)

/-- The homomorphism between the mixed algebras induced by the reduction modulo `L`. -/
abbrev aooLimitPiMix (L : ℕ) :
    AooMix →L[ℂ] AooWl1 (Finset (AooTL L) × Finset (AooTL L)) :=
  aooLimitPush (aooLimitHomMix L)

/-- `Π_L` maps the occupancy monomial `n_B` to `n_{π_L(B)}`. -/
theorem aooLimitPi_aooMono (L : ℕ) (B : Finset AooL2) :
    aooLimitPi L (aooMono B) = aooWl1Single (aooLimitImg L B) :=
  aooLimitPush_single (aooLimitHomIn L) B

/-- **`Π_L` maps the activities to the torus activities**: `Π_L α_i = α_{π_L(i)}`. -/
theorem aooLimitPi_aooAlpha (L : ℕ) (w : ℝ) (z : ℂ) (i : AooL2) :
    aooLimitPi L (aooAlpha w z i) = aooTorusAlpha L w z (aooLimitProj L i) := by
  have hfac : ∀ j : Fin 3, aooLimitPi L (((w ^ 2 : ℝ) : ℂ) • (1 : AooAlg) +
      ((1 - w ^ 2 : ℝ) : ℂ) • aooMono {i + aooDir j}) =
      ((w ^ 2 : ℝ) : ℂ) • (1 : AooWl1 (Finset (AooTL L))) + ((1 - w ^ 2 : ℝ) : ℂ) •
        aooWl1Single {aooLimitProj L i + (((aooDir j).1 : ZMod L), ((aooDir j).2 : ZMod L))} := by
    intro j
    rw [map_add, map_smul, map_smul, aooLimitPush_one, aooLimitPi_aooMono,
      aooLimitImg_singleton, map_add, aooLimitProj_apply L (aooDir j)]
  unfold aooAlpha aooTorusAlpha
  rw [map_smul, ← aooLimitPushAlg_apply, map_prod]
  simp only [aooLimitPushAlg_apply, hfac]

/-- The constant coefficient is preserved by `Π_L`. -/
theorem aooLimitPi_apply_empty (L : ℕ) (g : AooAlg) : (aooLimitPi L g).1 ∅ = g.1 ∅ := by
  rw [aooLimitPush_apply, tsum_eq_single ∅]
  · simp [aooLimitHomIn]
  · intro B hB
    have h : ¬ (aooLimitHomIn L).toFun B = ∅ := fun h ↦ hB (aooLimitImg_eq_empty.1 h)
    simp [h]

/-! ### The inclusion of the incoming algebra -/

section Inr

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The inclusion of the incoming algebra maps `n_B` to `n_{(∅, B)}`. -/
theorem aooLimit_aooWl1Inr_single (B : Finset β) :
    aooWl1Inr (α := α) (aooWl1Single B) = aooWl1Single (∅, B) := by
  refine Subtype.ext (funext fun p ↦ ?_)
  rw [aooWl1Inr_apply, aooWl1Single_apply, aooWl1Single_apply]
  rcases p with ⟨C, B'⟩
  by_cases hC : C = ∅ <;> by_cases hB : B' = B <;> simp [hC, hB]

/-- The inclusion of the incoming algebra commutes with scalar multiplication. -/
theorem aooLimit_aooWl1Inr_smul (c : ℂ) (f : AooWl1 (Finset β)) :
    aooWl1Inr (α := α) (c • f) = c • aooWl1Inr (α := α) f := by
  refine Subtype.ext (funext fun p ↦ ?_)
  rw [aooWl1_smul_apply, aooWl1Inr_apply, aooWl1Inr_apply, aooWl1_smul_apply]
  split_ifs
  · rfl
  · rw [mul_zero]

/-- The inclusion of the incoming algebra into the mixed algebra as a continuous linear map. -/
def aooLimitInr : AooWl1 (Finset β) →L[ℂ] AooWl1 (Finset α × Finset β) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ aooWl1Inr (α := α) f
      map_add' := fun f g ↦ map_add _ f g
      map_smul' := fun c f ↦ aooLimit_aooWl1Inr_smul c f }
    1 fun f ↦ by
      rw [one_mul]
      exact (norm_aooWl1Inr f).le

/-- The continuous linear map `aooLimitInr` is the inclusion of the incoming algebra. -/
theorem aooLimitInr_apply (f : AooWl1 (Finset β)) :
    aooLimitInr (α := α) f = aooWl1Inr (α := α) f := rfl

end Inr

/-- **The reductions commute with the inclusion of the incoming algebra**:
`Π_L` of an outgoing-constant mixed series is the outgoing-constant series of `Π_L`. -/
theorem aooLimitPiMix_aooMixOfAlg (L : ℕ) (f : AooAlg) :
    aooLimitPiMix L (aooMixOfAlg f) = aooWl1Inr (aooLimitPi L f) := by
  have h : (aooLimitPiMix L).comp (aooLimitInr (α := AooL2)) =
      (aooLimitInr (α := AooTL L)).comp (aooLimitPi L) := by
    refine aooLimit_clm_ext fun B ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, aooLimitInr_apply,
      aooLimitInr_apply, aooLimit_aooWl1Inr_single, aooLimitPush_single, aooLimitPush_single,
      aooLimit_aooWl1Inr_single]
    rfl
  exact congrArg (fun Ψ ↦ Ψ f) h

/-! ### Outgoing coefficients -/

/-- The reductions of the outgoing coefficients of a mixed series have summable norms. -/
theorem aooLimit_summable_norm_pi_slice (L : ℕ) (F : AooMix) :
    Summable fun C : Finset AooL2 ↦ ‖aooLimitPi L (aooSlice F C)‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_aooLimitPush_le _ _)
    (summable_norm_aooSlice F)

/-- **Outgoing coefficients of a reduced mixed series**: the coefficient at the outgoing set
`C'` of the torus is the sum of the reductions of the coefficients at the outgoing sets `C` with
`π_L(C) = C'`. -/
theorem aooLimit_slice_piMix (L : ℕ) (F : AooMix) (C' : Finset (AooTL L)) :
    aooWl1Slice (aooLimitPiMix L F) C' = ∑' C : Finset AooL2,
      if aooLimitImg L C = C' then aooLimitPi L (aooSlice F C) else 0 := by
  have hsum : Summable fun C : Finset AooL2 ↦
      if aooLimitImg L C = C' then aooLimitPi L (aooSlice F C) else 0 := by
    refine Summable.of_norm_bounded (aooLimit_summable_norm_pi_slice L F) fun C ↦ ?_
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  refine Subtype.ext (funext fun B' ↦ ?_)
  have h1 := (aooLimitCoeff B').map_tsum hsum
  rw [aooLimitCoeff_apply] at h1
  rw [h1, aooWl1Slice_apply, aooLimitPush_apply,
    (aooLimitPush_summable_fibre (aooLimitHomMix L) F (C', B')).tsum_prod]
  refine tsum_congr fun C ↦ ?_
  by_cases hC : aooLimitImg L C = C'
  · simp only [hC, ↓reduceIte, aooLimitCoeff_apply]
    rw [aooLimitPush_apply]
    refine tsum_congr fun B ↦ ?_
    have e : ((aooLimitHomMix L).toFun (C, B) = (C', B')) ↔
        (aooLimitHomIn L).toFun B = B' := by
      show (aooLimitImg L C, aooLimitImg L B) = (C', B') ↔ aooLimitImg L B = B'
      rw [Prod.mk.injEq]
      exact and_iff_right hC
    simp only [e]
    rfl
  · have e : ∀ B : Finset AooL2, ¬ (aooLimitHomMix L).toFun (C, B) = (C', B') := by
      intro B h
      exact hC (congrArg Prod.fst h)
    simp only [hC, e, ↓reduceIte, tsum_zero, map_zero]

/-- **Pairing with the outgoing coefficients of a reduced mixed series**: for every family `T`
of incoming series of the torus,
`Σ_{C'} (Π_L F)_{C'} T(C') = Σ_C Π_L(F_C) T(π_L(C))`. -/
theorem aooLimit_sum_slice_piMix (L : ℕ) [NeZero L] (F : AooMix)
    (T : Finset (AooTL L) → AooWl1 (Finset (AooTL L))) :
    ∑ C' : Finset (AooTL L), aooWl1Slice (aooLimitPiMix L F) C' * T C' =
      ∑' C : Finset AooL2, aooLimitPi L (aooSlice F C) * T (aooLimitImg L C) := by
  have hsum : ∀ C' : Finset (AooTL L), Summable fun C : Finset AooL2 ↦
      if aooLimitImg L C = C' then aooLimitPi L (aooSlice F C) else 0 := by
    intro C'
    refine Summable.of_norm_bounded (aooLimit_summable_norm_pi_slice L F) fun C ↦ ?_
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  have h1 : ∀ C' : Finset (AooTL L), aooWl1Slice (aooLimitPiMix L F) C' * T C' =
      ∑' C : Finset AooL2,
        (if aooLimitImg L C = C' then aooLimitPi L (aooSlice F C) else 0) * T C' := by
    intro C'
    rw [aooLimit_slice_piMix, (hsum C').tsum_mul_right]
  rw [Finset.sum_congr rfl fun C' _ ↦ h1 C',
    ← Summable.tsum_finsetSum fun C' _ ↦ (hsum C').mul_right (T C')]
  refine tsum_congr fun C ↦ ?_
  rw [Finset.sum_eq_single (aooLimitImg L C)]
  · simp
  · intro C' _ hne
    have h : ¬ aooLimitImg L C = C' := fun h ↦ hne h.symm
    simp [h]
  · intro h
    exact absurd (Finset.mem_univ _) h

end

end Ising3D
