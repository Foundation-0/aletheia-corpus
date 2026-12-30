import PCurvature.ConjugateConnections.Family
import PCurvature.ConjugateConnections.ConjugateMonodromy

noncomputable section
namespace PCurvatureTheory.Conjugate
open Polynomial Matrix Filter Topology Real
open scoped PowerSeries
open NumberField

variable {F ι : Type} [Field F] [NumberField F] [IsGalois ℚ F] [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem exists_scaled (K : Hull.TheoremK) {e : F →+* ℂ} (he : ¬ComplexEmbedding.IsReal e) {S : (F ≃ₐ[ℚ] F) → Sys F ι} {q c}
    (h : ∀ τ, Has ((S τ).map e) q (conj e τ c)) (hG : ∀ τ, ((S τ).map e).IsG) (hI : ∀ τ, ((S τ).map e).Irred) (hT : ∀ τ, ((S τ).map e).Tame)
    (roots : ∀ z, IsAlgebraic ℚ z → q.eval z = 0 → z ∈ Set.range e) : ∃ T : (F ≃ₐ[ℚ] F) → Sys F ι, (T 1).fund = (S 1).fund ∧ Conjugates T := by
  classical
  have ne : q ≠ 0 := fun h0 => (h 1).1 (by simp [h0])
  have splits (τ) : (S τ).q.Splits := Splits.of_splits_map e (IsAlgClosed.splits _) fun z hz => by
    have root := (isRoot_of_mem_roots hz).eq_zero
    let _ := e.toAlgebra
    refine roots z (IsAlgebraic.restrictScalars ℚ (S := F) ⟨_, (S τ).q_ne_zero, by rwa [eval_map] at root⟩) (by_contra fun ne => ?_)
    obtain ⟨-, _, -, h⟩ := h τ
    exact (h z ne).1 root
  let s := q.roots.toFinset.preimage e e.injective.injOn
  have mem (x) : x ∈ s ↔ q.eval (e x) = 0 := by simp [s, ne]
  let d τ := (∏ x ∈ s, (X - C x)) * ∏ σ ∈ Finset.univ.erase τ, (S σ).q
  have unit (τ) : IsUnit ((d τ).coeff 0) := by
    simp only [d, coeff_zero_eq_eval_zero, eval_mul, eval_prod]
    refine (Finset.prod_ne_zero_iff.2 fun x hx h0 => (h 1).1 ?_).isUnit.mul (IsUnit.prod_iff.2 fun σ _ => (S σ).q.coeff_zero_eq_eval_zero ▸ (S σ).unit)
    obtain rfl : x = 0 := by simpa using h0
    simpa using (mem 0).1 hx
  let T τ := (S τ).scale (d τ) (unit τ)
  have fund (τ) : (T τ).fund = (S τ).fund := Sys.fund_scale ..
  have same (τ) : (T τ).q = (∏ x ∈ s, (X - C x)) * ∏ σ, (S σ).q :=
    (mul_assoc ..).trans (congrArg _ (Finset.prod_erase_mul _ _ (Finset.mem_univ τ)))
  refine ⟨T, fund 1, conjugates_of_has K he (q := q * (T 1).q.map e) (c := c) (fun τ => ?_)
    (fun τ => ⟨Sys.arithmetic _, fund τ ▸ ((Sys.isG_map e).1 (hG τ)).2⟩) (fun τ => by simpa only [Sys.Irred, fund] using (Sys.irred_map e).1 (hI τ))
    (fun τ => ((Sys.tame_map e (splits τ)).1 (hT τ)).scale ((Splits.prod fun _ _ => .X_sub_C _).mul (.prod fun σ _ => splits σ)) _)
    (fun τ => by rw [same, same]) fun z alg hz => ?_⟩
  · convert ((h τ).mono (dvd_mul_right q ((T 1).q.map e)) ?_).scale (d := (d τ).map e) ?_ (by simpa using unit τ)
    · simp [T, Sys.scale, Sys.map, ← Matrix.ext_iff]
    · rw [eval_mul]
      exact mul_ne_zero (h 1).1 (((T 1).q.map e).coeff_zero_eq_eval_zero ▸ ((T 1).map e).unit.ne_zero)
    exact (Polynomial.map_dvd e ⟨_, (same 1).trans (same τ).symm⟩).mul_left q
  obtain hz | hz := mul_eq_zero.1 (eval_mul.symm.trans hz)
  · obtain ⟨x, rfl⟩ := roots z alg hz
    rw [eval_map_apply, same, eval_mul, eval_prod, Finset.prod_eq_zero ((mem x).2 hz) (by simp), zero_mul, map_zero]
  exact hz

theorem exists_family (K : Hull.TheoremK) {S : Sys ℂ ι} (hG : S.IsG) (hI : S.Irred) (hT : S.Tame) (hA : S.AlgebraicMonodromy) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F) (e : F →+* ℂ) (T : (F ≃ₐ[ℚ] F) → Sys F ι),
      ((T 1).map e).fund = S.fund ∧ Conjugates T := by
  classical
  obtain ⟨E, B, _, hB⟩ := hA
  obtain ⟨c, has, mem⟩ := exists_has hB
  let b := Module.finBasis ℚ E
  obtain ⟨F, _, _, hF, T, rfl, -⟩ := hG.1.exists_field (insert .I (Finset.univ.image fun i => (b i).1)) (by
    simp only [Finset.forall_mem_insert, Finset.forall_mem_image]
    exact ⟨IsAlgebraic.of_pow two_pos (by rw [Complex.I_sq]; exact isAlgebraic_one.neg), fun i _ => (Algebra.IsAlgebraic.isAlgebraic (b i)).algHom E.subtype.toRatAlgHom⟩)
  have le (x : E) : x.1 ∈ F := by
    rw [← b.sum_repr x, ← E.subtype_apply, map_sum]
    exact sum_mem fun i _ => by rw [map_rat_smul]; exact F.smul_mem (hF _ (by simp))
  have real {F : IntermediateField ℚ ℂ} (h : .I ∈ F) : ¬ComplexEmbedding.IsReal (algebraMap F ℂ) := fun real => by
    have := congrArg Complex.im (RingHom.congr_fun real ⟨_, h⟩)
    change (-1 : ℝ) = 1 at this
    norm_num at this
  choose S one isG irred tame has using exists_conjugate K (real (hF _ (by simp))) (T := T)
    (c := fun a z => .of fun i j => ⟨c a z i j, le ⟨_, mem ..⟩⟩) has ((Sys.isG_map _).1 hG) hI hT
  obtain ⟨q, has⟩ := exists_common has
  choose t alg ht using fun τ => (isG τ).1.exists_finset
  let b' := Module.finBasis ℚ F
  obtain ⟨F', _, _, hF'⟩ := Fund.exists_galois (Finset.univ.biUnion t ∪ {z ∈ q.roots.toFinset | IsAlgebraic ℚ z} ∪ Finset.univ.image fun i => (b' i).1) (by
    simp only [Finset.forall_mem_union, Finset.forall_mem_image, Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨⟨fun z ⟨τ, _, h⟩ => (alg τ z h).extendScalars (algebraMap ℤ ℚ).injective_int, fun _ h => h.2⟩,
      fun i _ => (Algebra.IsAlgebraic.isAlgebraic (b' i)).algHom F.val⟩)
  simp only [Finset.forall_mem_union, Finset.forall_mem_image, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hF'
  have le' (x : F) : x.1 ∈ F' := by
    rw [← b'.sum_repr x, IntermediateField.coe_sum]
    exact sum_mem fun i _ => F'.smul_mem (hF'.2 trivial)
  let j : F →+* F' := (algebraMap F ℂ).codRestrict F' le'
  choose r hr using exists_restrict j
  choose V hV using fun τ => (S τ).exists_eq_map (algebraMap F' ℂ) fun k =>
    ⟨⟨⟨_, hF'.1.1 _ ⟨τ, (ht τ k).1⟩⟩, rfl⟩, fun i j => ⟨⟨_, hF'.1.1 _ ⟨τ, (ht τ k).2 i j⟩⟩, rfl⟩⟩
  obtain ⟨W, fund, h⟩ := exists_scaled K (real (le' ⟨.I, hF _ (by simp)⟩)) (S := fun τ => V (r τ)) (q := q)
    (c := fun a z => .of fun i k => j ⟨c a z i k, le ⟨_, mem ..⟩⟩)
    (fun τ => by rw [hV]; convert has (r τ) using 1; ext; exact (congrArg Subtype.val (hr τ _)).symm)
    (fun τ => hV _ ▸ isG _) (fun τ => hV _ ▸ irred _) (fun τ => hV _ ▸ tame _)
    fun z alg hz => ⟨⟨z, hF'.1.2 z ⟨Multiset.mem_toFinset.2 ((mem_roots fun h0 => (has 1).1 (by simp [h0])).2 hz), alg⟩⟩, rfl⟩
  refine ⟨F', _, ‹_›, ‹_›, algebraMap F' ℂ, W, ?_, h⟩
  rw [Sys.fund_map, fund, ← Sys.fund_map, hV, one _ (AlgEquiv.ext fun x => j.injective (hr 1 x))]

end PCurvatureTheory.Conjugate
