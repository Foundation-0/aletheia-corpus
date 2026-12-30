import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic
import AutomorphicForms.GeneralLinear.Assembly.Towers.InducedMeans
import AutomorphicForms.GeneralLinear.Assembly.Lifts.Descent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.Descent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top

namespace RootPowerSums
variable {K : Type} [Field K] [NumberField K]

theorem sum_ramificationIdx_mul_inertiaDeg₂ {v : Pl ℚ} {T : Finset (Pl K)} (hT : ∀ w, w ∈ T ↔ w.under (𝓞 ℚ) = v) :
    ∑ w ∈ T, w.asIdeal.ramificationIdx (𝓞 ℚ) * w.asIdeal.inertiaDeg (𝓞 ℚ) = Module.finrank ℚ K := by
  rw [IsFractionRing.finrank_eq (𝓞 ℚ) ℚ (𝓞 K) K, ← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 K)]
  refine Finset.sum_bij (fun w hw => ⟨w.asIdeal, w.isPrime, ⟨congrArg (fun z : Pl ℚ => z.asIdeal) ((hT w).1 hw).symm⟩⟩)
    (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => HeightOneSpectrum.ext (congrArg (fun z => z.1) h)) (fun P _ => ?_) fun _ _ => rfl
  have hb : P.1 ≠ ⊥ := fun h => by
    have := P.2.2.over
    rw [h] at this
    exact v.ne_bot (by rw [this]; exact Ideal.under_bot _ _)
  exact ⟨⟨P.1, P.2.1, hb⟩, (hT _).2 (HeightOneSpectrum.ext P.2.2.over.symm), rfl⟩

theorem ps_roots {f : ℕ} (hf : 0 < f) (j : ℕ) (z : ℂ) : FunctorialLifts₂.ps j (Polynomial.nthRoots f (z ^ f)) = (if f ∣ j then f else 0 : ℕ) * z ^ j := by
  rcases j.eq_zero_or_pos with rfl | hj
  · have : (Polynomial.nthRoots f (z ^ f)).card = f := by
      rw [Polynomial.nthRoots, IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_X_pow_sub_C]
    simp [FunctorialLifts₂.ps, this]
  · rw [FunctorialLifts₂.ps, eisenstein_sums_aux_two _ _ _ hf hj]
    split_ifs with h
    · rw [← pow_mul, Nat.mul_div_cancel' h]
    · simp

theorem ps_sum {ι : Type} (s : Finset ι) (j : ℕ) (a : ι → Multiset ℂ) : FunctorialLifts₂.ps j (∑ i ∈ s, a i) = ∑ i ∈ s, FunctorialLifts₂.ps j (a i) := by
  induction s using Finset.induction_on with
  | empty => simp [FunctorialLifts₂.ps]
  | insert i s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, ← ih]; simp [FunctorialLifts₂.ps]

theorem lr_sum (A : LocalRootRules K) {ι : Type} (s : Finset ι) (c : ι → Sys K) (h : ∀ i, IsWeaklyAutomorphic (c i)) : lr (∑ i ∈ s, c i) = ∑ i ∈ s, lr (c i) := by
  induction s using Finset.induction_on with
  | empty => simpa using A.add.1
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, A.add.2 _ _ (h i) (IsWeaklyAutomorphic.sum s c fun i _ => h i), ih]

end RootPowerSums

theorem inverseRootsImplication_holds : InverseRootsImplication := by
  intro slr slt ex K _ _
  have D := degs K
  have A := slr K (unr K)
  have ind := ((slt K).2 A).2 (slr ℚ (unr ℚ)) (ex K).1
  have up := fun (γ : Sys ℚ) (h : IsWeaklyAutomorphic γ) => isWeaklyAutomorphic_baseChange D (was K) (fl K) (wbc (ex K).2) h
  have nt := numberFieldPlaces_aux_holds ℚ K
  choose T _ hT using D.fib
  refine ⟨fun v j => ⟨∑ w ∈ T v, if w.asIdeal.inertiaDeg (𝓞 ℚ) ∣ j then w.asIdeal.inertiaDeg (𝓞 ℚ) else 0, ?_, ?_, fun γ => ?_⟩,
    fun v hv γ => ?_, up, fun α h => (ind α h).1, fun S r c γ hc e v hv => ?_⟩
  · rw [← RootPowerSums.sum_ramificationIdx_mul_inertiaDeg₂ (hT v)]
    refine Finset.sum_le_sum fun w _ => ?_
    have := w.isPrime
    split_ifs
    · exact Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos _ _)
    · exact Nat.zero_le _
  · rintro rfl
    obtain ⟨w, hw⟩ := nt.2.1 v
    exact Finset.sum_pos (fun u _ => by simpa using (nt.2.2 u).1) ⟨w, (hT v w).2 hw⟩
  · rw [IR, inductionToRat_eq_sum_nthRoots hT, RootPowerSums.ps_sum, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [res, (hT v w).1 hw, Multiset.bind_map, FunctorialLifts₂.ps_bind]
    simp only [RootPowerSums.ps_roots (nt.2.2 w).1]
    rw [Multiset.sum_map_mul_left, FunctorialLifts₂.ps]
  · rw [IR, inductionToRat_eq_sum_nthRoots hT, ← RootPowerSums.sum_ramificationIdx_mul_inertiaDeg₂ (hT v), Finset.sum_smul]
    refine Finset.sum_congr rfl fun w hw => ?_
    obtain ⟨a, b⟩ := hv w ((hT v w).1 hw)
    have : Polynomial.nthRoots 1 = fun z : ℂ => ({z} : Multiset ℂ) := funext fun z => by simp [Polynomial.nthRoots]
    simpa [res, a, b, (hT v w).1 hw, this] using Multiset.bind_singleton (s := γ v) id
  · have off := D.up _ (ev_notMem S)
    have rs : ∀ w : Pl K, w.under (𝓞 ℚ) ∉ S → res K γ w = (∑ i, res K (c i)) w := fun w hw => by
      simp only [Finset.sum_apply, res, e _ hw]
      exact map_sum (Multiset.mapAddMonoidHom _) _ _
    have wγ : IsWeaklyAutomorphic γ := (IsWeaklyAutomorphic.sum Finset.univ c fun i _ => (hc i).wa).congr ((ev_notMem S).mono fun u hu => by simp [e u hu])
    rw [IR, (ind _ (up γ wγ)).2, inductionToRat_eq_sum_nthRoots hT, inductionToRat_eq_sum_nthRoots hT]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hw : w.under (𝓞 ℚ) ∉ S := (hT v w).1 hw ▸ hv
    rw [A.congr _ _ (off.mono rs), RootPowerSums.lr_sum A _ _ fun i => up _ (hc i).wa, rs w hw, Finset.sum_apply, Finset.sum_apply]
    refine congrArg (Multiset.bind · _) (Finset.sum_congr rfl fun i _ => ?_)
    obtain ⟨f, hf⟩ := (hc i).1
    obtain ⟨Y, -, u, s, -⟩ := (ex K).2 f
    exact (A.sat Y (res K (c i)) ⟨u, off.mono fun x hx => s x _ (hf _ hx)⟩).2 w _ (s w _ (hf _ hw))

end GeneralLinearForms.Descent
