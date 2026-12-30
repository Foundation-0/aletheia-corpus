import ZilberPink.Shimura.HermitianDomains.KillingForm
import ZilberPink.Shimura.SpecialSubdomains.Statements
import ZilberPink.Shimura.LieTheory.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ShimuraZilberPink.L
open Matrix Module
variable {n n' : ℕ} {U V : RationalSubspace₃ n} {y : CoordVector n ℝ}

theorem mem_span_cast {R : Type} [Field R] [CharZero R] {y : CoordVector n R} :
    y ∈ Submodule.span R ((fun x i => (x i : R)) '' (U : Set (CoordVector n ℚ))) ↔ ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ y ∈ U := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y h =>
      obtain ⟨x, h, rfl⟩ := h
      exact fun φ => (congrArg (· ∈ U) (funext fun i => ((mul_comm _ _).trans (φ.map_smul (x i) 1).symm).trans
        (congrArg φ (Rat.smul_one_eq_cast R _)))).mp (U.smul_mem (φ 1) h)
    | zero => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_zero)).mpr U.zero_mem
    | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_add _ _)).mpr (U.add_mem (hy φ) (hz φ))
    | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft ℚ c)
  · classical
    have b := Basis.ofVectorSpace ℚ R
    rw [show y = ∑ k ∈ Finset.univ.biUnion fun i => (b.repr (y i)).support, b k • fun i => (b.repr (y i) k : R) from
      funext fun i => (b.linearCombination_repr (y i)).symm.trans ((Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun i => (b.repr (y i)).support) (Finset.mem_univ i)) _ fun _ _ => by simp).trans
          (by simp [Rat.smul_def, mul_comm]))]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h (b.coord k), rfl⟩)
theorem mem_realSpan_iff : y ∈ rs U ↔ ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ y ∈ U := mem_span_cast
theorem mem_cs {y : CoordVector n ℂ} : y ∈ cs U ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, φ ∘ y ∈ U := mem_span_cast
theorem ratCast_mem_realSpan_of_mem {x : CoordVector n ℚ} (h : x ∈ U) : cq x ∈ rs U := Submodule.subset_span ⟨x, h, rfl⟩
theorem cq_mem_realSpan_iff {x : CoordVector n ℚ} : cq x ∈ rs U ↔ x ∈ U := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  exact ⟨fun h => (congrArg (· ∈ U) (funext fun i => LinearMap.congr_fun e (x i))).mp (mem_realSpan_iff.1 h φ), ratCast_mem_realSpan_of_mem⟩
theorem realSpan_le_iff {W : Submodule ℝ (CoordVector n ℝ)} : rs U ≤ W ↔ ∀ x ∈ U, cq x ∈ W := Submodule.span_le.trans Set.image_subset_iff
theorem realSpan_le_realSpan_iff : rs U ≤ rs V ↔ U ≤ V := realSpan_le_iff.trans (forall₂_congr fun _ _ => cq_mem_realSpan_iff)
theorem mem_realSpan_top : y ∈ rs ⊤ := mem_realSpan_iff.2 fun _ => trivial
theorem realSpan_inf₂ : rs (U ⊓ V) = rs U ⊓ rs V := Submodule.ext fun _ => by
  simp only [mem_realSpan_iff, Submodule.mem_inf, forall_and]
theorem cs_inf : cs (U ⊓ V) = cs U ⊓ cs V := Submodule.ext fun _ => by
  simp only [mem_cs, Submodule.mem_inf, forall_and]
theorem mem_realSpan_sInf {S : Set (RationalSubspace₃ n)} : y ∈ rs (sInf S) ↔ ∀ U ∈ S, y ∈ rs U := by
  simp only [mem_realSpan_iff, Submodule.mem_sInf]
  exact ⟨fun h U a φ => h φ U a, fun h φ U a => h U a φ⟩
theorem ratCast_vector_add (x x' : CoordVector n ℚ) : cq (x + x') = cq x + cq x' := funext fun _ => Rat.cast_add _ _
theorem realSpan_sup : rs (U ⊔ V) = rs U ⊔ rs V := by
  refine le_antisymm (realSpan_le_iff.2 fun x h => ?_) (sup_le (realSpan_le_realSpan_iff.2 le_sup_left) (realSpan_le_realSpan_iff.2 le_sup_right))
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
  exact ratCast_vector_add a b ▸ Submodule.add_mem_sup (ratCast_mem_realSpan_of_mem ha) (ratCast_mem_realSpan_of_mem hb)
theorem ratCast_mulVec_ratCast (α : Matrix (Fin n') (Fin n) ℚ) (x : CoordVector n ℚ) : qr α *ᵥ cq x = cq (α *ᵥ x) :=
  funext fun i => ((Rat.castHom ℝ).map_mulVec α x i).symm
theorem qr_mul {m : ℕ} (α : Matrix (Fin m) (Fin n') ℚ) (β : Matrix (Fin n') (Fin n) ℚ) : qr (α * β) = qr α * qr β :=
  Matrix.map_mul (f := Rat.castHom ℝ)
theorem qr_one : qr (1 : SquareMatrix₁₁ n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem phi_qr (φ : ℝ →ₗ[ℚ] ℚ) (α : Matrix (Fin n') (Fin n) ℚ) (y : CoordVector n ℝ) : φ ∘ (qr α *ᵥ y) = α *ᵥ (φ ∘ y) :=
  funext fun i => by simp [qr, mulVec, dotProduct, ← Rat.smul_def]
theorem mem_realSpan_comap {α : Matrix (Fin n') (Fin n) ℚ} {U' : RationalSubspace₃ n'} : y ∈ rs (U'.comap α.mulVecLin) ↔ qr α *ᵥ y ∈ rs U' := by
  simp only [mem_realSpan_iff, phi_qr, Submodule.mem_comap, mulVecLin_apply]
theorem realSpan_map₂ (α : Matrix (Fin n') (Fin n) ℚ) : rs (U.map α.mulVecLin) = (rs U).map (qr α).mulVecLin := by
  simp only [rs, Submodule.map_span, Submodule.map_coe, Set.image_image, mulVecLin_apply, ratCast_mulVec_ratCast]
theorem finrank_realSpan₂ : finrank ℝ (rs U) = finrank ℚ U := by
  have b := finBasis ℚ U
  have e : rs U = Submodule.span ℝ (Set.range fun k => cq (b k)) := le_antisymm (realSpan_le_iff.2 fun x h =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨fun k => b.repr ⟨x, h⟩ k, funext fun i => by
      simpa [cq, -Basis.sum_repr] using congrArg (fun z : U => (z.1 i : ℝ)) (b.sum_repr ⟨x, h⟩)⟩)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => ratCast_mem_realSpan_of_mem (b k).2))
  rw [e, finrank_span_eq_card, Fintype.card_fin]
  exact ((linearIndependent_algebraMap_comp_iff (S := ℝ)).2 (b.linearIndependent.map' U.subtype U.ker_subtype) :)

variable {L : LieLat n}
theorem ad_ratCast_eq (x : CoordVector n ℚ) : ad L ℝ (cq x) = qr (ad L ℚ x) := Matrix.ext fun i j => by
  simp [ad, qr, cq, Matrix.sum_apply]
theorem ad_cq_mulVec_cq (x x' : CoordVector n ℚ) : ad L ℝ (cq x) *ᵥ cq x' = cq (ad L ℚ x *ᵥ x') := by
  rw [ad_ratCast_eq, ratCast_mulVec_ratCast]
theorem phi_ad (φ : ℝ →ₗ[ℚ] ℚ) (y : CoordVector n ℝ) (x : CoordVector n ℚ) : φ ∘ (ad L ℝ y *ᵥ cq x) = ad L ℚ (φ ∘ y) *ᵥ x := by
  rw [ad_alt (φ ∘ y), ← phi_qr, ← ad_ratCast_eq, ad_alt y]
  exact funext fun i => φ.map_neg _
theorem bracket_mem_of_mem_realSpan {W : Submodule ℝ (CoordVector n ℝ)} (h : ∀ x ∈ U, ad L ℝ y *ᵥ cq x ∈ W) : ∀ x ∈ rs U, ad L ℝ y *ᵥ x ∈ W :=
  (realSpan_le_iff (W := W.comap (ad L ℝ y).mulVecLin)).2 h
theorem bracket_mem_of_mem_realSpan_of_mem_realSpan {W : Submodule ℝ (CoordVector n ℝ)} (h : ∀ x ∈ U, ∀ x' ∈ V, cq (ad L ℚ x *ᵥ x') ∈ W) :
    ∀ x ∈ rs U, ∀ x' ∈ rs V, ad L ℝ x *ᵥ x' ∈ W := by
  refine fun x a => bracket_mem_of_mem_realSpan fun x' b => ?_
  rw [ad_alt]
  refine neg_mem (bracket_mem_of_mem_realSpan (fun z c => ?_) x a)
  rw [ad_alt, ad_cq_mulVec_cq]
  exact neg_mem (h z c x' b)

variable {D : LieLatticeDatum} {U V : RationalSubspace₃ D.n} {x y : CoordVector D.n ℝ}
theorem subalgebra_realSpan (h : D.Sub U) : Lie.Sub D.L (rs U) := bracket_mem_of_mem_realSpan_of_mem_realSpan fun x a x' b => ratCast_mem_realSpan_of_mem (h x a x' b)
theorem mem_cen {z : CoordVector D.n ℚ} : z ∈ D.cen U ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ z = 0 := by
  simp [LieLatticeDatum.cen]
theorem mem_realSpan_centraliser : y ∈ rs (D.cen U) ↔ ∀ x ∈ rs U, ad D.L ℝ x *ᵥ y = 0 := by
  refine ⟨fun h x a => bracket_mem_of_mem_realSpan_of_mem_realSpan (W := ⊥) (fun x a z b => ?_) x a y h, fun h => mem_realSpan_iff.2 fun φ => mem_cen.2 fun x a => ?_⟩
  · rw [mem_cen.1 b x a]
    exact funext fun _ => Rat.cast_zero
  · rw [← phi_qr, ← ad_ratCast_eq, h _ (ratCast_mem_realSpan_of_mem a)]
    exact funext fun _ => φ.map_zero
theorem sub_sInf {S : Set (RationalSubspace₃ D.n)} (h : ∀ U ∈ S, D.Sub U) : D.Sub (sInf S) :=
  fun x a x' b => Submodule.mem_sInf.2 fun U c => h U c x (Submodule.mem_sInf.1 a U c) x' (Submodule.mem_sInf.1 b U c)
theorem admissible_mumfordTate (h : y ∈ D.X) : D.Adm (D.mt y) y := ⟨h, sub_sInf fun _ => And.left, mem_realSpan_sInf.2 fun _ => And.right⟩
theorem normalises_of_isAdmissible (h : D.Adm U y) : D.Nor U y := ⟨h.1, h.2.1, fun _ a => subalgebra_realSpan h.2.1 y h.2.2 _ (ratCast_mem_realSpan_of_mem a)⟩
theorem normalises_inf (h : D.Nor U y) (h' : D.Nor V y) : D.Nor (U ⊓ V) y :=
  ⟨h.1, fun x a z b => ⟨h.2.1 x a.1 z b.1, h'.2.1 x a.2 z b.2⟩, fun x a => realSpan_inf₂.ge ⟨h.2.2 x a.1, h'.2.2 x a.2⟩⟩
theorem ad_ad_eq_neg_of_mem_cartanComplement (h : y ∈ D.X) (a : x ∈ D.pp y) : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ x = -x := by
  obtain ⟨z, rfl⟩ := a
  rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, ← pow_three', (connectedComponentIn_subset _ _ h).1, neg_mulVec]
theorem finrank_realSpan_inf_cartanComplement (h : D.Nor U y) : finrank ℝ ↥(rs U ⊓ D.pp y) = 2 * D.md U y := by
  let J := (ad D.L ℝ y).mulVecLin.restrict (p := rs U ⊓ D.pp y) (q := rs U ⊓ D.pp y) fun x a =>
    ⟨bracket_mem_of_mem_realSpan h.2.2 x a.1, x, rfl⟩
  have e : J * J = (-1 : ℝ) • 1 := LinearMap.ext fun x => Subtype.ext ((ad_ad_eq_neg_of_mem_cartanComplement h.1 x.2.2).trans (neg_one_smul ℝ _).symm)
  have k := mul_self_nonneg (LinearMap.det J)
  rw [← map_mul, e, LinearMap.det_smul, map_one, mul_one] at k
  exact (Nat.two_mul_div_two_of_even (Nat.not_odd_iff_even.1 fun o => (k.trans_eq o.neg_one_pow).not_gt
    neg_one_lt_zero)).symm
theorem coord (hc : Lie.HarishChandraEmbedding) (co : Lie.DomainChartAgreement) (h : y ∈ D.X) (h' : x ∈ D.X) : ∃ b ∈ D.pp y, ∀ W, Lie.Sub D.L W →
    (∀ z ∈ W, ad D.L ℝ y *ᵥ z ∈ W) → (x - y ∈ W ↔ b ∈ W) := by
  obtain ⟨k1, -, -, -, -, -, k2⟩ := hc _ D.L y (connectedComponentIn_subset _ _ h)
  obtain ⟨b, b1, rfl⟩ := k1.surjOn ((co D y h).1.ge h')
  exact ⟨b, (co D y h).2.1.le b1.1, (k2 b b1).2.2⟩

end ShimuraZilberPink.L
