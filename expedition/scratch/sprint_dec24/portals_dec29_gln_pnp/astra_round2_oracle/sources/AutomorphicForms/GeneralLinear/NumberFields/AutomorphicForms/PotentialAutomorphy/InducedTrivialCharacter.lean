import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic
import AutomorphicForms.GeneralLinear.Assembly.Lifts.Descent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.Descent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top GeneralLinearForms.LanglandsGroupStatements.Pair

namespace Near

theorem cuspidal_one (k : Type) [Field k] [NumberField k] : IsUnimodularCuspidalOff ∅ (SatakeSystemBackground.one : Sys k) :=
  ⟨(allFieldsUnramifiedCharacterRules_holds k).one, fun v _ z hz => by rw [Multiset.mem_singleton.1 hz, norm_one]⟩

theorem tr_one (k : Type) [Field k] [NumberField k] : tr (SatakeSystemBackground.one : Sys k) = fun _ => 1 := funext fun v => by simp [tr, SatakeSystemBackground.one]

theorem tr_add (a b : Sys ℚ) (v : Pl ℚ) : tr (a + b) v = tr a v + tr b v := by simp [tr]

theorem localRoots_eq_of_cuspidal (A : LocalRootRules ℚ) {S} {u : Sys ℚ} (h : IsUnimodularCuspidalOff S u) {v} (hv : v ∉ S) : lr u v = u v := by
  obtain ⟨f, hf⟩ := h.1
  have s : ∀ x ∉ S, RealIsobaricSum.HasIsobaricSatakeParameters ⟨1, fun _ => f, 0⟩ x (u x) := fun x hx => ⟨fun _ => u x, fun _ => hf x hx, by simp⟩
  exact (A.sat _ u ⟨fun _ => rfl, (ev_notMem S).mono s⟩).2 v _ (s v hv)

theorem field (A : LocalRootRules ℚ) (K : Type) [Field K] [NumberField K] (I : InductionRestrictionRules K) : ∃ E : Sys ℚ, IsWeaklyAutomorphic E ∧ HasMeanInnerProduct (fun _ => 1) (tr E) 0 ∧
    (∀ᶠ v in cofinite, ‖tr E v‖ ≤ Module.finrank ℚ K + 1 ∧ ∀ γ, tr (IR K γ) v = tr γ v + tr E v * tr γ v) ∧
    ∀ S u, IsUnimodularCuspidalOff S u → ¬ HasMeanInnerProduct (tr u) (tr E) 0 → ∀ v ∉ S, Splits K v → ∀ z ∈ u v, z = 1 := by
  have M := auxiliary_assembly_step_holds ℚ
  have w1 := (cuspidal_one ℚ).wa
  have wg : IsWeaklyAutomorphic (IR K SatakeSystemBackground.one) := I.down _ (I.up _ w1)
  have bg := M.tm _ ((was ℚ).tm _ wg)
  have i1 : HasMeanInnerProduct (fun _ => 1) (tr (IR K SatakeSystemBackground.one)) 1 := by
    obtain ⟨n, hn⟩ := (waP ℚ _ _ wg w1).1
    have r1 : res K (SatakeSystemBackground.one : Sys ℚ) = SatakeSystemBackground.one := funext fun w => by simp [res, SatakeSystemBackground.one]
    have h := (indM K SatakeSystemBackground.one SatakeSystemBackground.one (cuspidal_one K).tm).1 n (by simpa [HasMeanInnerProduct, tr_one, IR, r1] using hn)
    rw [tr_one] at h hn
    simpa [tendsto_nhds_unique h (auxiliary_assembly_step_holds K).one] using symm M hn
  obtain ⟨E, wE, hE⟩ := mem ℚ ∅ _ _ (cuspidal_one ℚ) wg fun h => one_ne_zero (unique i1 (tr_one ℚ ▸ h))
  have tE : ∀ᶠ v in cofinite, tr E v = tr (IR K SatakeSystemBackground.one) v - 1 := hE.mono fun v hv => by
    rw [tr.eq_def (IR K _), hv, ← tr, tr_add, tr_one]
    ring
  refine ⟨E, wE, ?_, tE.mono fun v hv => ?_, fun S u hu h v hv sp z hz => ?_⟩
  · have := sub_r M (bd_const 1) bg (bd_const 1) i1 (tr_one ℚ ▸ ((was ℚ).cuspCondition₂ _ _ (cuspidal_one ℚ)).2)
    rw [sub_self] at this
    exact congr M (bd_const 1) (bd_sub bg (bd_const 1)) .rfl (tE.mono fun v hv => hv.symm) this
  · obtain ⟨m, hm, -, e⟩ := I.pow v 1
    have e : ∀ γ, tr (IR K γ) v = m * tr γ v := fun γ => by simpa [FunctorialLifts₂.ps, tr] using e γ
    rw [hv, e, tr_one, mul_one]
    refine ⟨(norm_sub_le _ _).trans ?_, fun γ => by rw [e]; ring⟩
    simpa using hm
  · obtain ⟨δ, wδ, hδ⟩ := mem ℚ S u E hu wE h
    have e := I.loc ∅ 1 (fun _ => SatakeSystemBackground.one) SatakeSystemBackground.one (fun _ => cuspidal_one ℚ) (by simp) v (by simp)
    rw [A.congr _ _ hE, A.add.2 _ _ w1 wE, A.congr _ _ hδ, A.add.2 _ _ hu.wa wδ, I.split v sp, Pi.add_apply, Pi.add_apply, localRoots_eq_of_cuspidal A hu hv] at e
    have : z ∈ Module.finrank ℚ K • (SatakeSystemBackground.one : Sys ℚ) v := e ▸ Multiset.mem_add.2 (.inr (Multiset.mem_add.2 (.inl hz)))
    exact Multiset.mem_singleton.1 (Multiset.mem_of_mem_nsmul this)

end Near

theorem s_near : St_near := by
  rintro A cone irs γ tm ⟨d, S₀, pot⟩
  have M := auxiliary_assembly_step_holds ℚ
  obtain ⟨e, -⟩ := rational_places_aux_one
  have inj : Function.Injective fun v : Pl ℚ => (e.symm v : ℕ) := Subtype.val_injective.comp e.symm.injective
  have ex : ∀ j : ℕ, ∃ E s : Sys ℚ, IsWeaklyAutomorphic E ∧ IsWeaklyAutomorphic s ∧ HasMeanInnerProduct (fun _ => 1) (tr E) 0 ∧ (∀ᶠ v in cofinite, ‖tr E v‖ ≤ d + 1 ∧ tr s v = tr γ v + tr E v * tr γ v) ∧
      ∀ S u, IsUnimodularCuspidalOff S u → ¬ HasMeanInnerProduct (tr u) (tr E) 0 → ∀ v ∉ S ∪ S₀, (e.symm v : ℕ) < j → ∀ z ∈ u v, z = 1 := fun j => by
    obtain ⟨K, _, _, hd, sp, wa⟩ := pot ((Finset.range j).preimage _ inj.injOn \ S₀) Finset.sdiff_disjoint
    obtain ⟨E, a, b, c, l⟩ := Near.field A K (irs K)
    refine ⟨E, IR K γ, a, (irs K).down _ wa, b, c.mono fun v hv => ⟨hv.1.trans (by simpa using hd), hv.2 γ⟩, fun S u hu h v hv hj => ?_⟩
    rw [Finset.mem_union, not_or] at hv
    exact l S u hu h v hv.1 (sp v (Finset.mem_sdiff.2 ⟨Finset.mem_preimage.2 (Finset.mem_range.2 hj), hv.2⟩))
  choose E s wE ws oE bE lE using ex
  have bj := fun j => M.tm _ ((was ℚ).tm _ (wE j))
  have fin : ∀ S u, IsUnimodularCuspidalOff S u → {j | ¬ HasMeanInnerProduct (tr u) (tr (E j)) 0}.Finite := fun S u hu => by
    by_cases h : ∀ v ∉ S ∪ S₀, ∀ z ∈ u v, z = 1
    · refine Set.finite_empty.subset fun j hj => hj ?_
      obtain ⟨n, hn⟩ := hu.tm
      have := smul_l M n (oE j)
      rw [mul_zero] at this
      refine congr M (bd_smul _ (bd_const 1)) (bj j) ((hn.and (ev_notMem (S ∪ S₀))).mono fun v hv => ?_) .rfl this
      simp [tr, Multiset.eq_replicate.2 ⟨hv.1.1, h v hv.2⟩]
    · push Not at h
      obtain ⟨v, hv, z, hz, ne⟩ := h
      exact (Set.finite_le_nat (e.symm v)).subset fun j hj => not_lt.1 fun lt => ne (lE j S u hu hj v hv lt z hz)
  have bγ := M.tm _ tm
  refine cone ℚ Unit Finset.univ (tr γ) (fun _ => tr γ) (fun _ j => tr (E j)) s bγ (fun _ _ => ⟨bγ, ⟨d + 1, fun j => (bE j).mono fun _ h => h.1⟩, fun i => ?_⟩)
    fun j => ⟨ws j, (bE j).mono fun v h => by simpa using h.2⟩
  obtain ⟨S, m, a, ha, e⟩ := (wE i).fam
  refine (Set.finite_iUnion fun t => fin S (a t) (ha t)).subset fun j hj => ?_
  by_contra h
  refine hj ?_
  have ba := fun t => M.tm _ (ha t).tm
  have := sum_l M Finset.univ (fun t => tr (a t)) (fun _ => 0) (bj j) fun t _ => ⟨ba t, by_contra fun h' => h (Set.mem_iUnion.2 ⟨t, h'⟩)⟩
  rw [Finset.sum_const_zero] at this
  refine congr M (bd_sum _ _ fun t _ => ba t) (bj j) ((ev_notMem S).mono fun v hv => ?_) .rfl this
  simp only [← match_tr_sum]
  rw [tr, tr, e v hv, Finset.sum_apply]

end GeneralLinearForms.Descent
