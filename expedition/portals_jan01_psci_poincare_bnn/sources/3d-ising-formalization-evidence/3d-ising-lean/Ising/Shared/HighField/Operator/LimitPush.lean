import Ising.Shared.HighField.Operator.Row

/-!
# AOO construction, stage S9 (generic part): pushforwards of weighted union algebras

Let `φ : ι → κ` be a map of index types of weighted `ℓ¹` union algebras that preserves the bottom
element and the joins and does not increase the weight (`AooLimitHom ι κ`). Then

`Φ f = Σ_a f_a n_{φ a}`

defines a continuous algebra homomorphism `AooWl1 ι → AooWl1 κ` of norm at most one
(`aooLimitPush`, `aooLimitPushAlg`): the substitution `n_a ↦ n_{φ a}`. It commutes with the
exponential and with `Y ↦ Y / (1 + Y)` on the unit ball, and its coefficients are the fibre sums
`(Φ f)_b = Σ_{φ a = b} f_a` (`aooLimitPush_apply`).

The file also contains the monomial expansion `f = Σ_a f_a n_a` of an element of a weighted union
algebra (`aooLimit_tsum_monomials`), the coefficient functionals (`aooLimitCoeff`), and the closed
subalgebra of the series supported on a set of indices that contains the bottom element and is
closed under joins (`aooLimitSupp`), which is stable under the exponential and under
`Y ↦ Y / (1 + Y)` on the unit ball.
-/

open Filter Topology

namespace Ising3D

noncomputable section

variable {ι : Type*} [SemilatticeSup ι] [OrderBot ι] [AooIndex ι] [DecidableEq ι]

/-! ### Coefficient functionals and the monomial expansion -/

/-- The coefficient functional `f ↦ f_a` of a weighted union algebra, a continuous linear
functional of norm at most one. -/
def aooLimitCoeff (a : ι) : AooWl1 ι →L[ℂ] ℂ :=
  LinearMap.mkContinuous ⟨⟨fun f ↦ f.1 a, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ 1 fun f ↦ by
    rw [one_mul]
    exact aooWl1_norm_apply_le f a

/-- The coefficient functional evaluates to the coefficient. -/
theorem aooLimitCoeff_apply (a : ι) (f : AooWl1 ι) : aooLimitCoeff a f = f.1 a := rfl

/-- The coefficients of an element of a weighted union algebra are absolutely summable. -/
theorem aooLimit_summable_norm (f : AooWl1 ι) : Summable fun a ↦ ‖f.1 a‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun a ↦ le_mul_of_one_le_left (norm_nonneg _) (AooIndex.one_le_wt a)) (aooWl1_summable f)

/-- The norms of the terms `f_a n_a` of the monomial expansion are summable. -/
theorem aooLimit_summable_norm_monomials (f : AooWl1 ι) :
    Summable fun a ↦ ‖f.1 a • aooWl1Single a‖ := by
  refine (aooWl1_summable f).congr fun a ↦ ?_
  rw [norm_smul, norm_aooWl1Single, mul_comm]

/-- The monomial expansion `Σ_a f_a n_a` converges. -/
theorem aooLimit_summable_monomials (f : AooWl1 ι) :
    Summable fun a ↦ f.1 a • aooWl1Single a :=
  (aooLimit_summable_norm_monomials f).of_norm

/-- **Monomial expansion**: `f = Σ_a f_a n_a` in the weighted union algebra. -/
theorem aooLimit_tsum_monomials (f : AooWl1 ι) : ∑' a, f.1 a • aooWl1Single a = f := by
  refine Subtype.ext (funext fun b ↦ ?_)
  have h := (aooLimitCoeff b).map_tsum (aooLimit_summable_monomials f)
  rw [aooLimitCoeff_apply] at h
  rw [h, tsum_eq_single b]
  · simp [aooLimitCoeff_apply, aooWl1Single_apply]
  · intro a ha
    simp [aooLimitCoeff_apply, aooWl1Single_apply, ha.symm]

/-- Two continuous linear maps on a weighted union algebra that agree on the monomials are
equal. -/
theorem aooLimit_clm_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ψ₁ Ψ₂ : AooWl1 ι →L[ℂ] E} (h : ∀ a, Ψ₁ (aooWl1Single a) = Ψ₂ (aooWl1Single a)) :
    Ψ₁ = Ψ₂ := by
  ext f
  have hs := aooLimit_summable_monomials f
  have h1 := Ψ₁.map_tsum hs
  have h2 := Ψ₂.map_tsum hs
  rw [aooLimit_tsum_monomials f] at h1 h2
  rw [h1, h2]
  refine tsum_congr fun a ↦ ?_
  rw [map_smul, map_smul, h]

/-! ### Morphisms of index types and the pushforward -/

variable {κ : Type*} [SemilatticeSup κ] [OrderBot κ] [AooIndex κ] [DecidableEq κ]

variable (ι κ) in
/-- A morphism of index types of weighted union algebras: a map that preserves the bottom
element and the joins and does not increase the weight. -/
structure AooLimitHom where
  /-- The underlying map of indices. -/
  toFun : ι → κ
  /-- The bottom element is preserved. -/
  map_bot : toFun ⊥ = ⊥
  /-- Joins are preserved. -/
  map_sup : ∀ a b : ι, toFun (a ⊔ b) = toFun a ⊔ toFun b
  /-- The weight does not increase. -/
  wt_le : ∀ a : ι, AooIndex.wt (toFun a) ≤ AooIndex.wt a

variable (φ : AooLimitHom ι κ)

/-- The terms `f_a n_{φ a}` of the pushforward have summable norms. -/
theorem aooLimitPush_summable_norm (f : AooWl1 ι) :
    Summable fun a ↦ ‖f.1 a • aooWl1Single (φ.toFun a)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ ?_) (aooWl1_summable f)
  rw [norm_smul, norm_aooWl1Single, mul_comm]
  exact mul_le_mul_of_nonneg_right (φ.wt_le a) (norm_nonneg _)

/-- The series `Σ_a f_a n_{φ a}` defining the pushforward converges. -/
theorem aooLimitPush_summable (f : AooWl1 ι) :
    Summable fun a ↦ f.1 a • aooWl1Single (φ.toFun a) :=
  (aooLimitPush_summable_norm φ f).of_norm

/-- The pushforward does not increase the norm: `‖Σ_a f_a n_{φ a}‖ ≤ ‖f‖`. -/
theorem aooLimitPush_norm_tsum_le (f : AooWl1 ι) :
    ‖∑' a, f.1 a • aooWl1Single (φ.toFun a)‖ ≤ ‖f‖ := by
  rw [aooWl1_norm_eq f]
  refine tsum_of_norm_bounded (aooWl1_summable f).hasSum fun a ↦ ?_
  rw [norm_smul, norm_aooWl1Single, mul_comm]
  exact mul_le_mul_of_nonneg_right (φ.wt_le a) (norm_nonneg _)

/-- **The pushforward** `Φ f = Σ_a f_a n_{φ a}` along a morphism of index types, a continuous
linear map of norm at most one between the weighted union algebras. -/
def aooLimitPush : AooWl1 ι →L[ℂ] AooWl1 κ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∑' a, f.1 a • aooWl1Single (φ.toFun a)
      map_add' := fun f g ↦ by
        rw [← (aooLimitPush_summable φ f).tsum_add (aooLimitPush_summable φ g)]
        refine tsum_congr fun a ↦ ?_
        rw [aooWl1_add_apply, add_smul]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← (aooLimitPush_summable φ f).tsum_const_smul c]
        refine tsum_congr fun a ↦ ?_
        rw [aooWl1_smul_apply, mul_smul] }
    1 fun f ↦ by
      rw [one_mul]
      exact aooLimitPush_norm_tsum_le φ f

/-- The pushforward is the sum of the pushed monomials. -/
theorem aooLimitPush_eq_tsum (f : AooWl1 ι) :
    aooLimitPush φ f = ∑' a, f.1 a • aooWl1Single (φ.toFun a) := rfl

/-- The pushforward does not increase the norm. -/
theorem norm_aooLimitPush_le (f : AooWl1 ι) : ‖aooLimitPush φ f‖ ≤ ‖f‖ :=
  aooLimitPush_norm_tsum_le φ f

/-- The pushforward of a monomial: `Φ n_a = n_{φ a}`. -/
theorem aooLimitPush_single (a : ι) :
    aooLimitPush φ (aooWl1Single a) = aooWl1Single (φ.toFun a) := by
  rw [aooLimitPush_eq_tsum, tsum_eq_single a]
  · rw [aooWl1Single_apply]
    simp
  · intro b hb
    rw [aooWl1Single_apply]
    simp [hb]

/-- The pushforward preserves the unit. -/
theorem aooLimitPush_one : aooLimitPush φ (1 : AooWl1 ι) = 1 := by
  show aooLimitPush φ (aooWl1Single ⊥) = aooWl1Single ⊥
  rw [aooLimitPush_single, φ.map_bot]

/-- **The pushforward is multiplicative** (check on monomials: `n_a n_b = n_{a ⊔ b}` and `φ`
preserves joins). -/
theorem aooLimitPush_mul (f g : AooWl1 ι) :
    aooLimitPush φ (f * g) = aooLimitPush φ f * aooLimitPush φ g := by
  have hfn := aooLimit_summable_norm_monomials f
  have hgn := aooLimit_summable_norm_monomials g
  have h0 : (∑' a, f.1 a • aooWl1Single a) * (∑' a, g.1 a • aooWl1Single a) = ∑' p : ι × ι,
      (f.1 p.1 • aooWl1Single p.1) * (g.1 p.2 • aooWl1Single p.2) :=
    tsum_mul_tsum_of_summable_norm hfn hgn
  rw [aooLimit_tsum_monomials f, aooLimit_tsum_monomials g] at h0
  have hs := summable_mul_of_summable_norm hfn hgn
  have h2 : ∀ p : ι × ι,
      aooLimitPush φ ((f.1 p.1 • aooWl1Single p.1) * (g.1 p.2 • aooWl1Single p.2)) =
        (f.1 p.1 • aooWl1Single (φ.toFun p.1)) * (g.1 p.2 • aooWl1Single (φ.toFun p.2)) := by
    intro p
    have e1 : (f.1 p.1 • aooWl1Single p.1) * (g.1 p.2 • aooWl1Single p.2) =
        (f.1 p.1 * g.1 p.2) • aooWl1Single (p.1 ⊔ p.2) := by
      rw [← aooWl1Single_mul]
      exact smul_mul_smul_comm _ _ _ _
    have e2 : (f.1 p.1 • aooWl1Single (φ.toFun p.1)) * (g.1 p.2 • aooWl1Single (φ.toFun p.2)) =
        (f.1 p.1 * g.1 p.2) • aooWl1Single (φ.toFun p.1 ⊔ φ.toFun p.2) := by
      rw [← aooWl1Single_mul]
      exact smul_mul_smul_comm _ _ _ _
    rw [e1, e2, map_smul, aooLimitPush_single, φ.map_sup]
  have h3 := (aooLimitPush φ).map_tsum hs
  rw [← h0] at h3
  rw [h3, aooLimitPush_eq_tsum, aooLimitPush_eq_tsum]
  rw [tsum_mul_tsum_of_summable_norm (aooLimitPush_summable_norm φ f)
    (aooLimitPush_summable_norm φ g)]
  exact tsum_congr h2

/-- The pushforward as an algebra homomorphism. -/
def aooLimitPushAlg : AooWl1 ι →ₐ[ℂ] AooWl1 κ :=
  AlgHom.ofLinearMap (aooLimitPush φ).toLinearMap (aooLimitPush_one φ) (aooLimitPush_mul φ)

/-- The algebra homomorphism `aooLimitPushAlg` is the pushforward. -/
theorem aooLimitPushAlg_apply (f : AooWl1 ι) : aooLimitPushAlg φ f = aooLimitPush φ f := rfl

/-- The pushforward commutes with powers. -/
theorem aooLimitPush_pow (f : AooWl1 ι) (n : ℕ) :
    aooLimitPush φ (f ^ n) = aooLimitPush φ f ^ n :=
  map_pow (aooLimitPushAlg φ) f n

/-- The pushforward commutes with the exponential. -/
theorem aooLimitPush_exp (f : AooWl1 ι) :
    aooLimitPush φ (NormedSpace.exp f) = NormedSpace.exp (aooLimitPush φ f) := by
  refine NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (aooLimitPushAlg φ)
    (aooLimitPush φ).continuous f ?_
  rw [NormedSpace.expSeries_radius_eq_top ℂ (AooWl1 ι)]
  exact edist_lt_top _ _

/-- The pushforward commutes with `Y ↦ Y / (1 + Y)` on the open unit ball. -/
theorem aooLimitPush_frac {Y : AooWl1 ι} (hY : ‖Y‖ < 1) :
    aooLimitPush φ (Y * Ring.inverse (1 + Y)) =
      aooLimitPush φ Y * Ring.inverse (1 + aooLimitPush φ Y) := by
  have hY' : ‖aooLimitPush φ Y‖ < 1 := (norm_aooLimitPush_le φ Y).trans_lt hY
  have h1 := Ring.mul_inverse_cancel _ (aoo_inverse_one_add hY).1
  have h2 := Ring.mul_inverse_cancel _ (aoo_inverse_one_add hY').1
  have h3 : (1 + aooLimitPush φ Y) * aooLimitPush φ (Ring.inverse (1 + Y)) = 1 := by
    have h := congrArg (aooLimitPush φ) h1
    rwa [aooLimitPush_mul, map_add, aooLimitPush_one] at h
  have h4 : aooLimitPush φ (Ring.inverse (1 + Y)) = Ring.inverse (1 + aooLimitPush φ Y) := by
    calc aooLimitPush φ (Ring.inverse (1 + Y))
        = Ring.inverse (1 + aooLimitPush φ Y) *
            ((1 + aooLimitPush φ Y) * aooLimitPush φ (Ring.inverse (1 + Y))) := by
          rw [← mul_assoc, mul_comm (Ring.inverse _), h2, one_mul]
      _ = Ring.inverse (1 + aooLimitPush φ Y) := by rw [h3, mul_one]
  rw [aooLimitPush_mul, h4]

/-- The fibre sums of the coefficients converge absolutely. -/
theorem aooLimitPush_summable_fibre (f : AooWl1 ι) (b : κ) :
    Summable fun a ↦ if φ.toFun a = b then f.1 a else 0 := by
  refine Summable.of_norm_bounded (aooLimit_summable_norm f) fun a ↦ ?_
  split_ifs
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

/-- **Coefficients of the pushforward**: `(Φ f)_b = Σ_{φ a = b} f_a`. -/
theorem aooLimitPush_apply (f : AooWl1 ι) (b : κ) :
    (aooLimitPush φ f).1 b = ∑' a, if φ.toFun a = b then f.1 a else 0 := by
  have h := (aooLimitCoeff b).map_tsum (aooLimitPush_summable φ f)
  refine h.trans (tsum_congr fun a ↦ ?_)
  rw [aooLimitCoeff_apply, aooWl1_smul_apply, aooWl1Single_apply]
  by_cases hab : φ.toFun a = b
  · simp [hab]
  · have hba : ¬ b = φ.toFun a := fun h ↦ hab h.symm
    simp [hab, hba]

/-! ### Series supported on a join-closed set of indices -/

/-- The subalgebra of the series supported on a set `P` of indices that contains the bottom
element and is closed under joins. -/
def aooLimitSupp (P : ι → Prop) (hbot : P ⊥) (hsup : ∀ a b, P a → P b → P (a ⊔ b)) :
    Subalgebra ℂ (AooWl1 ι) where
  carrier := {f | ∀ a, ¬ P a → f.1 a = 0}
  mul_mem' := by
    intro f g hf hg c hc
    rw [aooWl1_mul_apply]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hpc : p.1 ⊔ p.2 = c := mem_aooFiber.1 hp
    by_cases h1 : P p.1
    · have h2 : ¬ P p.2 := fun h2 ↦ hc (hpc ▸ hsup _ _ h1 h2)
      rw [hg _ h2, mul_zero]
    · rw [hf _ h1, zero_mul]
  add_mem' := by
    intro f g hf hg a ha
    rw [aooWl1_add_apply, hf a ha, hg a ha, add_zero]
  algebraMap_mem' := by
    intro r a ha
    have hne : a ≠ ⊥ := fun h ↦ ha (h ▸ hbot)
    rw [Algebra.algebraMap_eq_smul_one, aooWl1_smul_apply, aooWl1_one_apply]
    simp [hne]

/-- Membership in the subalgebra of the series supported on `P`. -/
theorem mem_aooLimitSupp {P : ι → Prop} {hbot : P ⊥} {hsup : ∀ a b, P a → P b → P (a ⊔ b)}
    {f : AooWl1 ι} : f ∈ aooLimitSupp P hbot hsup ↔ ∀ a, ¬ P a → f.1 a = 0 := Iff.rfl

/-- The subalgebra of the series supported on `P` is closed. -/
theorem aooLimitSupp_isClosed (P : ι → Prop) (hbot : P ⊥)
    (hsup : ∀ a b, P a → P b → P (a ⊔ b)) :
    IsClosed (aooLimitSupp P hbot hsup : Set (AooWl1 ι)) := by
  have hset : (aooLimitSupp P hbot hsup : Set (AooWl1 ι)) =
      ⋂ (a : ι) (_ : ¬ P a), {f | aooLimitCoeff a f = 0} := by
    ext f
    simp only [Set.mem_iInter]
    rfl
  rw [hset]
  exact isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦
    isClosed_eq (aooLimitCoeff a).continuous continuous_const

/-- A closed subalgebra of a weighted union algebra is stable under the exponential. -/
theorem aooLimit_exp_mem {S : Subalgebra ℂ (AooWl1 ι)} (hS : IsClosed (S : Set (AooWl1 ι)))
    {f : AooWl1 ι} (hf : f ∈ S) : NormedSpace.exp f ∈ S := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) f
  refine hS.mem_of_tendsto h.tendsto_sum_nat (Eventually.of_forall fun n ↦ ?_)
  exact S.sum_mem fun i _ ↦ S.smul_mem (S.pow_mem hf i) _

/-- A closed subalgebra of a weighted union algebra is stable under `Y ↦ Y / (1 + Y)` on the
open unit ball. -/
theorem aooLimit_frac_mem {S : Subalgebra ℂ (AooWl1 ι)} (hS : IsClosed (S : Set (AooWl1 ι)))
    {Y : AooWl1 ι} (hY : Y ∈ S) (hn : ‖Y‖ < 1) : Y * Ring.inverse (1 + Y) ∈ S := by
  have h' : ‖-Y‖ < 1 := by rwa [norm_neg]
  have h1 : (1 : AooWl1 ι) + Y = 1 - -Y := by rw [sub_neg_eq_add]
  have hsum := (summable_geometric_of_norm_lt_one h').hasSum
  rw [geom_series_eq_inverse _ h', ← h1] at hsum
  have hinv : Ring.inverse (1 + Y) ∈ S :=
    hS.mem_of_tendsto hsum.tendsto_sum_nat (Eventually.of_forall fun n ↦
      S.sum_mem fun i _ ↦ S.pow_mem (S.neg_mem hY) i)
  exact S.mul_mem hY hinv

end

end Ising3D
