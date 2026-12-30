import AbcConjecture.NumberFields.AllDegrees.GeometryOfNumbers.GramSchmidtProjection
import AbcConjecture.NumberFields.AllDegrees.GeometryOfNumbers.ShortestVector
import AbcConjecture.NumberFields.AllDegrees.GeometryOfNumbers.PrimitiveBasis

namespace AbcNumberFields.DegreeFree
open scoped InnerProductSpace
open InnerProductSpace Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def projAway (v : E) : E →ₗ[ℝ] E where
  toFun x := x - (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v
  map_add' x y := by simp only [inner_add_right, add_div, add_smul]; abel
  map_smul' r x := by simp only [inner_smul_right, mul_div_assoc, mul_smul, smul_sub, RingHom.id_apply]

private theorem projAway_apply (v x : E) : projAway v x = x - (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v := rfl

private theorem inner_projAway {v : E} (hv : v ≠ 0) (x : E) : ⟪v, projAway v x⟫_ℝ = 0 := by
  have : ‖v‖ ^ 2 ≠ 0 := by positivity
  rw [projAway_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ this, sub_self]

private theorem projAway_self {v : E} (hv : v ≠ 0) : projAway v v = 0 := by
  have : ‖v‖ ^ 2 ≠ 0 := by positivity
  rw [projAway_apply, real_inner_self_eq_norm_sq, div_self this, one_smul, sub_self]

private theorem sub_projAway_mem (v x : E) : x - projAway v x ∈ ℝ ∙ v := by
  rw [projAway_apply, sub_sub_cancel]
  exact mem_span_singleton.2 ⟨_, rfl⟩

private theorem norm_projAway_le {v : E} (hv : v ≠ 0) (x : E) : ‖projAway v x‖ ≤ ‖x‖ := by
  have h0 : ⟪projAway v x, (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v⟫_ℝ = 0 := by
    rw [inner_smul_right, real_inner_comm v (projAway v x), inner_projAway hv, mul_zero]
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
  rw [projAway_apply, sub_add_cancel, ← projAway_apply] at h2
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, pow_two, pow_two]
  nlinarith [mul_self_nonneg ‖(⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v‖]

theorem existsKorkineZolotarev : ExistsKorkineZolotarev := by
  intro E _ _ d
  induction d with
  | zero => intro b hb; exact ⟨b, hb, rfl, fun i => i.elim0⟩
  | succ d ih =>
    intro b hb
    obtain ⟨v, hvL, hv0, hvmin⟩ := exists_norm_le_of_linearIndependent b hb d.succ_pos
    have hprim : ∀ t : ℝ, t • v ∈ span ℤ (Set.range b) → ∃ m : ℤ, t = m := by
      intro t ht
      refine ⟨round t, ?_⟩
      have hw : (t - round t) • v ∈ span ℤ (Set.range b) := by
        rw [sub_smul, Int.cast_smul_eq_zsmul]
        exact sub_mem ht (smul_mem _ _ hvL)
      by_contra hne
      have h1 := hvmin _ hw (smul_ne_zero (sub_ne_zero.2 hne) hv0)
      rw [norm_smul, Real.norm_eq_abs] at h1
      have h2 := abs_sub_round t
      have h3 : 0 < ‖v‖ := norm_pos_iff.2 hv0
      nlinarith
    obtain ⟨b', hb', hspan, hb'0⟩ := exists_basis_head_eq b hb v hvL hprim
    rw [← hspan] at hvL hvmin hprim
    have hcli : LinearIndependent ℝ fun j : Fin d => projAway v (b' j.succ) := by
      rw [Fintype.linearIndependent_iff] at hb' ⊢
      intro g hg
      have key := hb' (Fin.cons (-∑ j, g j * (⟪v, b' j.succ⟫_ℝ / ‖v‖ ^ 2)) g : Fin (d + 1) → ℝ) ?_
      · intro j; simpa using key j.succ
      rw [Fin.sum_univ_succ, ← hg]
      simp only [Fin.cons_zero, Fin.cons_succ, hb'0, projAway_apply, smul_sub, Finset.sum_sub_distrib,
        Finset.sum_smul, mul_smul, neg_smul]
      abel
    obtain ⟨c', hc'li, hc'span, hc'kz⟩ := ih _ hcli
    have hπL : ∀ x ∈ span ℤ (Set.range b'), projAway v x ∈ span ℤ (Set.range c') := by
      intro x hx
      rw [hc'span]
      induction hx using span_induction with
      | mem y hy =>
        obtain ⟨k, rfl⟩ := hy
        cases k using Fin.cases with
        | zero => rw [hb'0, projAway_self hv0]; exact zero_mem _
        | succ j => exact subset_span ⟨j, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
      | smul n y _ hy => rw [map_zsmul]; exact smul_mem _ n hy
    have hlift : ∀ y ∈ span ℤ (Set.range fun j : Fin d => projAway v (b' j.succ)),
        ∃ l ∈ span ℤ (Set.range b'), projAway v l = y := by
      intro y hy
      induction hy using span_induction with
      | mem y hy => obtain ⟨k, rfl⟩ := hy; exact ⟨b' k.succ, subset_span ⟨k.succ, rfl⟩, rfl⟩
      | zero => exact ⟨0, zero_mem _, map_zero _⟩
      | add y z _ _ hy hz =>
        obtain ⟨l, hl, rfl⟩ := hy
        obtain ⟨m, hm, rfl⟩ := hz
        exact ⟨l + m, add_mem hl hm, map_add _ _ _⟩
      | smul n y _ hy =>
        obtain ⟨l, hl, rfl⟩ := hy
        exact ⟨n • l, smul_mem _ n hl, map_zsmul _ _ _⟩
    choose l hlL hπl using fun j => hlift (c' j) (hc'span ▸ subset_span ⟨j, rfl⟩)
    obtain ⟨B, hB0, hBs⟩ : ∃ B : Fin (d + 1) → E, B 0 = v ∧ ∀ j, B j.succ = l j :=
      ⟨Fin.cons v l, rfl, fun j => rfl⟩
    have hspanB : span ℤ (Set.range B) = span ℤ (Set.range b') := by
      apply le_antisymm
      · rw [span_le]
        rintro _ ⟨k, rfl⟩
        cases k using Fin.cases with
        | zero => rw [hB0]; exact hvL
        | succ j => rw [hBs]; exact hlL j
      · intro x hx
        obtain ⟨n, hn⟩ := (mem_span_range_iff_exists_fun ℤ).1 (hπL x hx)
        have hy : x - ∑ j, n j • l j ∈ span ℤ (Set.range b') :=
          sub_mem hx (sum_mem fun j _ => smul_mem _ _ (hlL j))
        have hy0 : projAway v (x - ∑ j, n j • l j) = 0 := by
          simp only [map_sub, map_sum, map_zsmul, hπl, hn, sub_self]
        have hyv : x - ∑ j, n j • l j = (⟪v, x - ∑ j, n j • l j⟫_ℝ / ‖v‖ ^ 2) • v :=
          sub_eq_zero.1 (by rw [← projAway_apply]; exact hy0)
        obtain ⟨m, hm⟩ := hprim _ (hyv ▸ hy)
        have hx' : x = (m : ℝ) • B 0 + ∑ j, n j • B j.succ := by
          simp only [hBs]
          rw [hB0, ← hm, ← hyv, sub_add_cancel]
        rw [hx', Int.cast_smul_eq_zsmul]
        exact add_mem (smul_mem _ _ (subset_span ⟨0, rfl⟩))
          (sum_mem fun j _ => smul_mem _ _ (subset_span ⟨j.succ, rfl⟩))
    have hBli : LinearIndependent ℝ B := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hproj := congrArg (projAway v) hg
      rw [map_sum, Fin.sum_univ_succ, map_zero] at hproj
      simp only [map_smul, hB0, hBs, projAway_self hv0, hπl, smul_zero, zero_add] at hproj
      have hs := Fintype.linearIndependent_iff.1 hc'li _ hproj
      rw [Fin.sum_univ_succ] at hg
      simp only [hB0, hs, zero_smul, Finset.sum_const_zero, add_zero] at hg
      intro k
      cases k using Fin.cases with
      | zero => exact (smul_eq_zero.1 hg).resolve_right hv0
      | succ j => exact hs j
    have hgs0 : gramSchmidt ℝ B 0 = v := by rw [← hB0]; exact gramSchmidt_bot ℝ B
    have hgss : ∀ j, gramSchmidt ℝ B j.succ = gramSchmidt ℝ c' j := by
      intro j
      rw [gramSchmidt_succ_eq]
      congr 1
      funext k
      rw [hB0, hBs, ← projAway_apply, hπl]
    refine ⟨B, hBli, hspanB.trans hspan, fun i x hx hxS y hy => ?_⟩
    rw [hspanB] at hx
    cases i using Fin.cases with
    | zero =>
      have hS : B '' Set.Iio 0 = ∅ := by
        ext z
        simp only [Set.mem_image, Set.mem_Iio, Set.mem_empty_iff_false, iff_false]
        rintro ⟨k, hk, _⟩
        exact absurd hk (by simp)
      rw [hS, span_empty, mem_bot] at hxS hy
      rw [hgs0, hy, sub_zero]
      exact hvmin x hx hxS
    | succ j =>
      rw [hgss]
      have hvS : ℝ ∙ v ≤ span ℝ (B '' Set.Iio j.succ) :=
        (span_singleton_le_iff_mem _ _).2 (subset_span ⟨0, Fin.succ_pos j, hB0⟩)
      have hmapS : ∀ z ∈ span ℝ (B '' Set.Iio j.succ), projAway v z ∈ span ℝ (c' '' Set.Iio j) := by
        intro z hz
        have hz' := mem_map_of_mem (f := projAway v) hz
        rw [map_span] at hz'
        refine (span_le.2 ?_) hz'
        rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        cases k using Fin.cases with
        | zero => rw [hB0, projAway_self hv0]; exact zero_mem _
        | succ k => rw [hBs, hπl]; exact subset_span ⟨k, Fin.succ_lt_succ_iff.1 hk, rfl⟩
      have hpre : ∀ z, projAway v z ∈ span ℝ (c' '' Set.Iio j) → z ∈ span ℝ (B '' Set.Iio j.succ) := by
        intro z hz
        have hT : span ℝ (c' '' Set.Iio j) ≤ (span ℝ (B '' Set.Iio j.succ)).map (projAway v) := by
          rw [span_le]
          rintro _ ⟨k, hk, rfl⟩
          exact ⟨B k.succ, subset_span ⟨k.succ, Fin.succ_lt_succ_iff.2 hk, rfl⟩, by rw [hBs, hπl]⟩
        obtain ⟨s, hs, hsz⟩ := hT hz
        have hz' : z = s - (s - projAway v s) + (z - projAway v z) := by rw [hsz]; abel
        rw [hz']
        exact add_mem (sub_mem hs (hvS (sub_projAway_mem v s))) (hvS (sub_projAway_mem v z))
      calc ‖gramSchmidt ℝ c' j‖ ≤ ‖projAway v x - projAway v y‖ :=
            hc'kz j _ (hπL x hx) (fun h => hxS (hpre x h)) _ (hmapS y hy)
        _ = ‖projAway v (x - y)‖ := by rw [map_sub]
        _ ≤ ‖x - y‖ := norm_projAway_le hv0 _

end AbcNumberFields.DegreeFree
