module

public import AbcConjecture.Foundations.Tiling.RegisterChainFrames.Chain
public import AbcConjecture.Foundations.Tiling.RegisterChainFrames.Deterministic
public import AbcConjecture.Foundations.Tiling.LevelZeroRankParty

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace AbcFoundations.Tiling.RegisterFrames
variable {I : Finset Bit} {j : ℕ}

structure ChainRegisterProduct (c : VChain I) (j : ℕ) (n : Fin c.q → ℕ) where
  e : Words I j ≃ ∀ i, Fin (n i)
  log : ∀ i, Real.log (n i) = logLabelCount (c.Y i.castSucc) I j - logLabelCount (c.Y i.succ) I j
  lab : ∀ m ω ω', ω.lab (c.Y m) = ω'.lab (c.Y m) ↔ ∀ i : Fin c.q, m ≤ i.castSucc → e ω i = e ω' i

theorem tendsto_logLabelCount (I : Finset Bit) (Y : Var Bit) :
    Tendsto (fun j => logLabelCount Y I j / 2 ^ j) atTop (𝓝 (ent I Y)) := by
  obtain ⟨C, hC⟩ := logLabelCount_approx I
  have hlim : Tendsto (fun j : ℕ => C * ((j + 1) / 2 ^ j : ℝ)) atTop (𝓝 0) := by
    have h₁ := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two (α := ℝ))
    have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 (one_lt_two (α := ℝ))
    simpa [add_div] using (h₁.add h₀).const_mul C
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [eventually_ge_atTop #I] with j hj
  have hpos : (0 : ℝ) < 2 ^ j := by positivity
  rw [Real.dist_eq, ← mul_div_assoc, le_div_iff₀ hpos, ← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, sub_mul,
    div_mul_cancel₀ _ hpos.ne', mul_comm (ent I Y)]
  exact hC Y j hj

theorem exists_registers_eventually (c : VChain I) : ∃ n : ℕ → Fin c.q → ℕ, (∀ j, #I ≤ j → Nonempty (ChainRegisterProduct c j (n j))) ∧
    ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (c.e i)) := by
  have key : ∀ j, ∃ n : Fin c.q → ℕ, #I ≤ j → Nonempty (ChainRegisterProduct c j n) := fun j => by
    by_cases hj : #I ≤ j
    · obtain ⟨n, e, h₁, h₂⟩ := exists_frame hj c.Y c.mono.monotone c.bot.le c.top
      exact ⟨n, fun _ => ⟨⟨e, h₁, h₂⟩⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose n hn using key
  refine ⟨n, hn, fun i => ((tendsto_logLabelCount I _).sub (tendsto_logLabelCount I _)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop #I] with j hj
  obtain ⟨R⟩ := hn j hj
  rw [R.log, sub_div]

private theorem mem_hull_axis {S : Set E2} {a b w : ℝ} (h0 : 0 ∈ S) (hb : !₂[b * w, 0] ∈ S) (ha : 0 ≤ a)
    (hab : a ≤ b) : !₂[a * w, 0] ∈ convexHull ℝ S := by
  have h := (convex_convexHull ℝ S).smul_mem_of_zero_mem (subset_convexHull ℝ S h0) (subset_convexHull ℝ S hb)
    (t := a / b) ⟨div_nonneg ha (ha.trans hab), div_le_one_of_le₀ hab (ha.trans hab)⟩
  have hmul : a / b * b = a := by
    rcases eq_or_ne b 0 with rfl | hb
    · rw [mul_zero, le_antisymm hab ha]
    · exact div_mul_cancel₀ a hb
  convert h using 1
  ext i
  fin_cases i <;> simp [← mul_assoc, hmul]

private theorem axis_zero {a w : ℝ} (h : a = 0) : (!₂[a * w, 0] : E2) = 0 := by
  ext i
  fin_cases i <;> simp [h]

namespace ChainRegisterProduct
variable {c : VChain I} {n : Fin c.q → ℕ} (R : ChainRegisterProduct c j n) {x : LeveledPartitionParty Bit} {ξ : Fin c.q → ℝ}
include R

theorem logLabelCount_eq (m : Fin (c.q + 1)) :
    logLabelCount (c.Y m) I j = ∑ i : Fin c.q, if m ≤ i.castSucc then Real.log (n i) else 0 := by
  induction m using Fin.reverseInduction with
  | last =>
    rw [c.top, logLabelCount_top]
    exact (Finset.sum_eq_zero fun i _ => ite_eq_right (Fin.castSucc_lt_last i).not_ge).symm
  | cast k ih =>
    have split : ∀ i : Fin c.q, (if k.castSucc ≤ i.castSucc then Real.log (n i) else 0) =
        (if i = k then Real.log (n i) else 0) + if k.succ ≤ i.castSucc then Real.log (n i) else 0 := fun i => by
      simp only [Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> first | omega | simp
    rw [Finset.sum_congr rfl fun i _ => split i, Finset.sum_add_distrib, ← ih, Finset.sum_ite_eq' univ k,
      ite_eq_left (mem_univ k), R.log, sub_add_cancel]

theorem latWt_eq (h : c.Lev x ξ) : latWt x I j = wd j / 2 * ∑ i, ξ i * Real.log (n i) := by
  have key : ∀ t ∈ Set.Ioi (0 : ℝ), logLabelCount (x t) I j =
      ∑ i, (Set.Iic (ξ i)).indicator (fun _ => Real.log (n i)) t := fun t ht => by
    obtain ⟨m, hm, hi⟩ := h.eq t ht
    rw [hm, R.logLabelCount_eq]
    exact Finset.sum_congr rfl fun i _ => by simp only [hi, Set.indicator_apply, Set.mem_Iic]
  have hint : ∀ i, Integrable ((Set.Iic (ξ i)).indicator fun _ => Real.log (n i))
      (volume.restrict (Set.Ioi (0 : ℝ))) := fun i => by
    rw [integrable_indicator_iff measurableSet_Iic]
    refine integrableOn_const ?_
    rw [Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ioi]
    exact measure_Ioc_lt_top.ne
  rw [latWt, setIntegral_congr_fun measurableSet_Ioi key, integral_finsetSum _ fun i _ => hint i]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc_of_le (h.nonneg i), sub_zero, smul_eq_mul]

theorem frameEnd_comap_img_partyEnd (h : c.Lev x ξ) (hx : x.Plus) : ((registerEnd n j ξ).comap R.e).Img (partyEnd I j x) := by
  have hmem : ∀ i, ξ i ≠ 0 → ξ i ∈ breakPoints x := fun i hi =>
    h.mem_of_breaksIn (breaksIn_breakPoints hx) ((h.nonneg i).lt_of_ne' hi)
  refine ((det_frameEnd n j ξ).comap R.e).img (det_partyEndAtLevels I j x (breakPoints x)) ?_ (neg_le_neg (R.latWt_eq h).le) ?_
  · rintro (_ | i)
    · exact .inl rfl
    · by_cases hi : ξ i = 0
      · exact .inl (axis_zero hi)
      · exact .inr ⟨some ⟨ξ i, hmem i hi⟩, rfl⟩
  · rintro (_ | i) ω ω' hω
    · exact congrArg R.e (hω none rfl)
    · by_cases hi : ξ i = 0
      · exact congrArg (R.e · i) (hω none (axis_zero hi).symm)
      · obtain ⟨m, hm, hle⟩ := h.eq (ξ i) ((h.nonneg i).lt_of_ne' hi)
        have hlab : ω.lab (x (ξ i)) = ω'.lab (x (ξ i)) := hω (some ⟨ξ i, hmem i hi⟩) rfl
        rw [hm] at hlab
        exact (R.lab m ω ω').1 hlab i ((hle i).2 le_rfl)

theorem partyEnd_hullOf (h : c.Lev x ξ) : (partyEnd I j x).HullOf ((registerEnd n j ξ).comap R.e) := by
  classical
  have hbrk : ∀ t ∈ breakPoints x, 0 < t ∧ ∃ i, ξ i = t := fun t ht => by
    have := mem_filter.1 (breakPoints_subset h.breaksIn ht)
    exact ⟨this.2, by simpa using this.1⟩
  refine ⟨breakPoints x × Fin c.q, inferInstance, fun p => Option (Fin (n p.2)), inferInstance,
    fun p ω => some (R.e ω p.2), fun p => !₂[min (p.1 : ℝ) (ξ p.2) * wd j, 0], ?_, ?_⟩
  · refine (det_partyEndAtLevels I j x (breakPoints x)).img (((det_frameEnd n j ξ).comap R.e).tell _ _ _) ?_
      (neg_le_neg (R.latWt_eq h).ge) ?_
    · rintro (_ | t)
      · exact .inl rfl
      · obtain ⟨i, hi⟩ := (hbrk t t.2).2
        exact .inr ⟨.inl (some i), congrArg (fun s => (!₂[s * wd j, 0] : E2)) hi⟩
    · rintro (_ | t) ω ω' hω
      · exact R.e.injective (hω (.inl none) rfl)
      · obtain ⟨m, hm, hle⟩ := h.eq t (hbrk t t.2).1
        change ω.lab (x t) = ω'.lab (x t)
        rw [hm, R.lab]
        exact fun i hi => Option.some.inj (hω (.inr (t, i))
          (congrArg (fun s => (!₂[s * wd j, 0] : E2)) (min_eq_left ((hle i).1 hi))))
  · rintro ⟨t, i⟩
    refine ⟨{none, some i}, Option.rec (fun ω => some (ω i)) fun i' a => if e : i' = i then some (e ▸ a) else none,
      mem_hull_axis ⟨none, .inl rfl, rfl⟩ ⟨some i, .inr rfl, rfl⟩
        (le_min (hbrk t t.2).1.le (h.nonneg i)) (min_le_right _ _), fun ω z hz => ?_⟩
    rw [((det_frameEnd n j ξ).comap R.e).eq_of_ne_zero hz]
    rintro _ (rfl | rfl)
    · rfl
    · exact dite_eq_left rfl

theorem same (h : c.Lev x ξ) (hx : x.Plus) : Same (partyEnd I j x) ((registerEnd n j ξ).comap R.e) :=
  ⟨R.partyEnd_hullOf h, (R.frameEnd_comap_img_partyEnd h hx).hullOf⟩

end ChainRegisterProduct

section glue
variable {q q' : ℕ}

def glue {α : Type} (f : Fin q → α) (g : Fin q' → α) (i : Fin (q + q')) : α := Sum.elim f g (finSumFinEquiv.symm i)

theorem glue_apply {α : Type} (f : Fin q → α) (g : Fin q' → α) (p : Fin q ⊕ Fin q') :
    glue f g (finSumFinEquiv p) = Sum.elim f g p := by rw [glue, Equiv.symm_apply_apply]

theorem smul_glue (y : ℝ) (f : Fin q → ℝ) (g : Fin q' → ℝ) : y • glue f g = glue (y • f) (y • g) := by
  funext i
  obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> simp only [Pi.smul_apply, glue_apply] <;> rfl

theorem sum_glue (φ : Fin (q + q') → ℝ) :
    ∑ i, φ i = ∑ a, φ (finSumFinEquiv (.inl a)) + ∑ b, φ (finSumFinEquiv (.inr b)) := by
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]

variable (n : Fin q → ℕ) (n' : Fin q' → ℕ)

def glueEquiv : ((∀ i, Fin (n i)) × ∀ i, Fin (n' i)) ≃ ∀ i, Fin (glue n n' i) :=
  (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm.trans (Equiv.piCongrLeft' _ finSumFinEquiv)

theorem glueEquiv_eq_iff (ω ω' : (∀ i, Fin (n i)) × ∀ i, Fin (n' i)) (i : Fin (q + q')) :
    glueEquiv n n' ω i = glueEquiv n n' ω' i ↔
      Sum.elim (fun a => ω.1 a = ω'.1 a) (fun b => ω.2 b = ω'.2 b) (finSumFinEquiv.symm i) := by
  change (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω (finSumFinEquiv.symm i) =
    (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω' (finSumFinEquiv.symm i) ↔ _
  generalize finSumFinEquiv.symm i = p
  cases p <;> exact Iff.rfl

theorem frameEnd_mul_eqv_frameEnd_glue (j : ℕ) (ξ : Fin q → ℝ) (ξ' : Fin q' → ℝ) :
    ((registerEnd n j ξ).mul (registerEnd n' j ξ')).Eqv ((registerEnd (glue n n') j (glue ξ ξ')).comap (glueEquiv n n')) := by
  have h₁ := (det_frameEnd n j ξ).mul (det_frameEnd n' j ξ')
  have h₂ := (det_frameEnd (glue n n') j (glue ξ ξ')).comap (glueEquiv n n')
  have hw : ((registerEnd n j ξ).mul (registerEnd n' j ξ')).w0 = (registerEnd (glue n n') j (glue ξ ξ')).w0 := by
    simp only [End.mul, registerEnd, sum_glue (q := q) (q' := q'), glue_apply, Sum.elim_inl, Sum.elim_inr]
    ring
  have hd : ∀ p, ((registerEnd (glue n n') j (glue ξ ξ')).comap (glueEquiv n n')).d (some (finSumFinEquiv p)) =
      ((registerEnd n j ξ).mul (registerEnd n' j ξ')).d (p.map some some) := fun p => by
    change (!₂[glue ξ ξ' (finSumFinEquiv p) * wd j, 0] : E2) = _
    rw [glue_apply]
    cases p <;> rfl
  refine ⟨h₁.img h₂ ?_ hw.le ?_, h₂.img h₁ ?_ hw.ge ?_⟩
  · rintro ((_ | a) | (_ | b))
    exacts [.inl rfl, .inr ⟨_, hd (.inl a)⟩, .inl rfl, .inr ⟨_, hd (.inr b)⟩]
  · rintro ((_ | a) | (_ | b)) ω ω' hω
    · exact congrArg Prod.fst ((glueEquiv n n').injective (hω none rfl))
    · have := (glueEquiv_eq_iff n n' ω ω' _).1 (hω _ (hd (.inl a)))
      rwa [Equiv.symm_apply_apply] at this
    · exact congrArg Prod.snd ((glueEquiv n n').injective (hω none rfl))
    · have := (glueEquiv_eq_iff n n' ω ω' _).1 (hω _ (hd (.inr b)))
      rwa [Equiv.symm_apply_apply] at this
  · rintro (_ | i)
    · exact .inl rfl
    · obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective i
      exact .inr ⟨_, (hd p).symm⟩
  · rintro (_ | i) ω ω' hω
    · exact congrArg (glueEquiv n n') (Prod.ext (hω (.inl none) rfl) (hω (.inr none) rfl))
    · obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective i
      refine (glueEquiv_eq_iff n n' ω ω' _).2 ?_
      rw [Equiv.symm_apply_apply]
      have := hω _ (hd p).symm
      cases p <;> exact this

end glue

theorem ChainRegisterProduct.same_mul {I' : Finset Bit} {c : VChain I} {c' : VChain I'} {n : Fin c.q → ℕ} {n' : Fin c'.q → ℕ}
    (R : ChainRegisterProduct c j n) (R' : ChainRegisterProduct c' j n') {x x' : LeveledPartitionParty Bit} {ξ : Fin c.q → ℝ} {ξ' : Fin c'.q → ℝ}
    (h : c.Lev x ξ) (h' : c'.Lev x' ξ') (hx : x.Plus) (hx' : x'.Plus) :
    ∃ e, Same ((partyEnd I j x).mul (partyEnd I' j x')) e ∧
      Same e ((registerEnd (glue n n') j (glue ξ ξ')).comap ((R.e.prodCongr R'.e).trans (glueEquiv n n'))) :=
  ⟨_, (R.same h hx).mul (R'.same h' hx'), ((frameEnd_mul_eqv_frameEnd_glue n n' j ξ ξ').1.comap (R.e.prodCongr R'.e)).hullOf,
    ((frameEnd_mul_eqv_frameEnd_glue n n' j ξ ξ').2.comap (R.e.prodCongr R'.e)).hullOf⟩

end AbcFoundations.Tiling.RegisterFrames
