import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.LocalFactorComparison

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.Descent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.LanglandsGroupStatements.Pair GeneralLinearForms.Local GeneralLinearForms.Main.Top
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)

namespace Patch

theorem top {H : Type} [Group H] [TopologicalSpace H] (X : Slices H) (j : ℕ+) (r : C(H, ℂ)) (D : ℕ) (b : ∀ u, ‖r u‖ ≤ D)
    (e0 : X.E j 1 = 1) (e1 : X.E j r = D) (e2 : X.E j (star r) = D) : ∀ u ∈ X.T j, r u = D := fun u hu => by
  have n : ∀ u, 0 ≤ D - (r u).re := fun u => sub_nonneg.2 ((re_le_norm _).trans (b u))
  let ψ : C(H, ℂ) := ⟨fun u => (√(D - (r u).re) : ℝ), by fun_prop⟩
  have e : ψ * star ψ = (D : ℂ) • 1 - (2⁻¹ : ℂ) • (r + star r) := by
    ext x
    have : (ψ * star ψ) x = ((√(D - (r x).re) * √(D - (r x).re) : ℝ) : ℂ) := by simp [ψ]
    rw [this, Real.mul_self_sqrt (n x)]
    simp [re_eq_add_conj]
    ring
  have z : ((√(D - (r u).re) : ℝ) : ℂ) = 0 := X.faith j ψ (by rw [e]; simp only [map_add, map_sub, map_smul, e0, e1, e2, smul_eq_mul]; ring) u hu
  rw [ofReal_eq_zero, Real.sqrt_eq_zero (n u), sub_eq_zero] at z
  have s := pow_le_pow_left₀ (norm_nonneg _) (b u) 2
  rw [Complex.sq_norm, normSq_apply, ← z] at s
  refine Complex.ext (by simpa using z.symm) ?_
  simpa using (by nlinarith [mul_self_nonneg (r u).im] : (r u).im * (r u).im = 0)

theorem card {d : ℕ} (U : unitaryGroup (Fin d) ℂ) : U.val.charpoly.roots.card = d := by
  rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem trace_le {d : ℕ} (U : unitaryGroup (Fin d) ℂ) : ‖U.val.trace‖ ≤ d := by
  simpa only [trace_eq_sum_roots_charpoly, card] using norm_sum_le_card_of_norm_eq_one₂ _ (s_uni d U)

theorem ps_one (j : ℕ) (v : Pl ℚ) : ps j (SatakeSystemBackground.one v) = 1 := by simp [FunctorialLifts₂.ps, SatakeSystemBackground.one]

theorem ps_smul (j n : ℕ) (a : Multiset ℂ) : ps j (n • a) = n * ps j a := by simp [FunctorialLifts₂.ps, Multiset.map_nsmul, Multiset.sum_nsmul]

theorem close {K : Type} [Field K] [NumberField K] (I : InductionRestrictionRules K) {γ c : Sys ℚ} (bγ : Bd (tr γ)) (bc : Bd (tr c)) (h : Close (tr γ) (tr c)) :
    Close (tr (IR K γ)) (tr (IR K c)) := by
  have M := auxiliary_assembly_step_holds ℚ
  have b := bd_sub bγ bc
  refine M.zero _ fun ε hε => ⟨_, _, bd_smul ((Module.finrank ℚ K : ℂ) ^ 2) (bounded_mul_conj b b), .of_forall fun v => ?_, M.mul _ _ _ h, by simpa using hε.le⟩
  obtain ⟨m, hm, -, e⟩ := I.pow v 1
  have e0 : ∀ δ, tr (IR K δ) v = m * tr δ v := fun δ => by simpa [FunctorialLifts₂.ps, tr] using e δ
  have e1 : (tr (IR K γ) - tr (IR K c)) v = m * (tr γ - tr c) v := by simp only [Pi.sub_apply, e0, mul_sub]
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, RCLike.norm_conj, e1, mul_conj', norm_mul, Complex.norm_natCast, ← mul_pow, ← sq]
  norm_cast
  gcongr

end Patch
open Patch

theorem s_patch : St_patch := by
  intro st cmp api ir near R P γ hγ pot
  obtain ⟨Λ, X, hX⟩ := P.slices
  have T := st ℚ _ Λ
  have M := auxiliary_assembly_step_holds ℚ
  obtain ⟨e, he⟩ := Cmp.rat_places
  have sm' : ∀ δ p j, sm δ p j = ps j (δ (e.symm p)) := fun δ p j => by rw [← (he _).2, e.apply_symm_apply]
  have key : ∀ ψ δ s, Tr Λ ψ δ → IsWeaklyAutomorphic s → (∀ u j, ps j (δ u) = ps j (s u)) → ∀ v (j : ℕ+), (X (e v)).E j ψ = ps j (lr s v) := fun ψ δ s t w h v j => by
    rw [cmp s _ w (hX ψ δ t).1 ((hX ψ δ t).2.mono fun p hp j => by rw [hp j, sm', sm', h]) (e v) j, (he v).2]
  have tm := (spl ℚ _ Λ γ hγ).1
  obtain ⟨c, wc, cl⟩ := near γ tm pot
  obtain ⟨S, n, a, ha, ea⟩ := wc.fam
  obtain ⟨d, S₀, pot⟩ := pot
  obtain ⟨φ, tφ, -⟩ := (Λ.absolute γ hγ).elim fun d h => h.elim fun ρ h => (T.par d ρ γ h).imp fun _ h => And.intro h.1 trivial
  have c1 : IsUnimodularCuspidalOff ∅ (SatakeSystemBackground.one : Sys ℚ) := ⟨(allFieldsUnramifiedCharacterRules_holds ℚ).one, by simp [SatakeSystemBackground.one]⟩
  have l1 : ∀ v, lr (SatakeSystemBackground.one : Sys ℚ) v = {1} := fun v => by
    obtain ⟨o, ho⟩ := (allFieldsUnramifiedCharacterRules_holds ℚ).one
    have y : ∀ w, (⟨1, fun _ => o, 0⟩ : RealIsobaricSum ℚ).HasIsobaricSatakeParameters w {1} := fun w => ⟨fun _ => {1}, fun _ => ho w (by simp), by simp⟩
    exact (api.sat _ _ ⟨fun _ => rfl, .of_forall y⟩).2 v _ (y v)
  obtain ⟨_, tγ⟩ := id tm
  obtain ⟨_, tc⟩ := (was ℚ).tm c wc
  refine wc.congr ?_
  filter_upwards [ev_notMem S, ev_notMem S₀, tγ, tc, e.injective.tendsto_cofinite.eventually (hX φ γ tφ).2] with v vS vS₀ mγ mc eφ
  obtain ⟨K, _, _, -, sp, wK⟩ := pot {v} (by simpa using vS₀)
  have I := ir K
  have sp := I.split v (sp v (by simp))
  have wγ : IsWeaklyAutomorphic (IR K γ) := I.down _ wK
  have ae := (waP ℚ _ _ wγ (I.down _ (I.up c wc))).2.1 (close I (M.tm _ tm) (M.tm _ ((was ℚ).tm c wc)) cl)
  have wg : IsWeaklyAutomorphic (IR K SatakeSystemBackground.one) := I.down _ (I.up _ c1.wa)
  have lg := I.loc ∅ 1 (fun _ => SatakeSystemBackground.one) SatakeSystemBackground.one (fun _ => c1) (by simp) v (by simp)
  obtain ⟨D, ρ, hρ⟩ := Λ.absolute (IR K SatakeSystemBackground.one) (P.induce K _ (P.restrict K _ P.one))
  obtain ⟨r, tr', hr⟩ := T.par D ρ _ hρ
  have hD : D ≤ Module.finrank ℚ K := by
    obtain ⟨w, -, ⟨u, hu⟩, h⟩ := ((degs ℚ).inf.and_eventually (Λ.ex.and hρ)).exists
    obtain ⟨m, hm, -, x⟩ := I.pow w 0
    have y := x SatakeSystemBackground.one
    rw [← h u hu, ps_one] at y
    have : D = m := by simpa [FunctorialLifts₂.ps, card] using y
    omega
  refine vandermonde_moment_uniqueness.2 _ _ (fun h => ?_) fun j hj => ?_
  · simpa using (Multiset.mem_add.1 h).elim (mc.2 0) (mγ.2 0)
  lift j to ℕ+ using hj
  have g : ps j (lr (IR K SatakeSystemBackground.one) v) = Module.finrank ℚ K := by rw [lg, sp, ps_smul, ps_one, mul_one]
  have top := top (X (e v)) j r (Module.finrank ℚ K) (fun u => by rw [hr]; exact (trace_le _).trans (by exact_mod_cast hD))
    (by rw [key _ _ _ T.one c1.wa (fun _ _ => rfl), l1]; exact ps_one j v) (by rw [key _ _ _ tr' wg (fun _ _ => rfl), g])
    (by
      rw [key _ _ _ (T.star _ _ tr') wg fun u i => ?_, g]
      obtain ⟨m, -, -, x⟩ := I.pow u i
      rw [cj, FunctorialLifts₂.ps_conj, x, ps_one, mul_one, map_natCast])
  have z := (X (e v)).zero j (φ * r - (Module.finrank ℚ K : ℂ) • φ) fun u hu => by simp [top u hu, mul_comm]
  rw [map_sub, map_smul, key _ _ _ (T.mul _ _ _ _ tφ tr') wγ fun u i => ?_, eφ, (he v).2, api.congr _ _ ae, sub_eq_zero] at z
  · rw [show lr (inductionToRat (res K c)) v = _ from I.loc S n a c ha ea v vS, sp, ps_smul] at z
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 Module.finrank_pos.ne') z
  obtain ⟨m, -, -, x⟩ := I.pow u i
  rw [ten, FunctorialLifts₂.powerSum_tensor₅, x, x, ps_one, mul_one, mul_comm]

end GeneralLinearForms.Descent
