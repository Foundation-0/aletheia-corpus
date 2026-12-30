import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic

open NumberField Filter Topology Complex RamanujanSelberg Automorphic Automorphic.Primes FormsAsCovers.Close
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Descent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link
namespace Geo
variable {k : Type} [Field k] [NumberField k]

theorem ev_deg {P : Pl k → Prop} (h : ∀ᶠ v in cofinite, P v) : ∀ᶠ v : GaussianFoundations.Ideles.DegOne k in cofinite, P v.1 :=
  Subtype.val_injective.tendsto_cofinite.eventually h

theorem win {φ ψ : Pl k → ℂ} {r : ℂ} (hφ : Bd φ) (hψ : Bd ψ) (h : Mean (fun v => φ v * conj (ψ v)) r) :
    Windows (fun v : GaussianFoundations.Ideles.DegOne k => φ v.1 * conj (ψ v.1)) r ∧ Windows (fun v : GaussianFoundations.Ideles.DegOne k => conj (φ v.1) * ψ v.1) (conj r) := by
  obtain ⟨C, hC⟩ := hφ
  obtain ⟨D, hD⟩ := hψ
  have b (v) : ‖φ v * conj (ψ v)‖ ≤ C * D := by
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (hC v) (hD v) (norm_nonneg _) ((norm_nonneg _).trans (hC v))
  have w := windows_of_mean h.star (C := C * D) fun v => by rw [RCLike.norm_conj]; exact b v
  simp only [map_mul, conj_conj] at w
  have w' := windows_of_mean h b
  exact ⟨w', w⟩

theorem sq_re (z : ℂ) : ((z.re ^ 2 : ℝ) : ℂ) = 1 / 2 * (z * conj z) + (1 / 4 * (z * z) + 1 / 4 * (conj z * conj z)) := by
  rw [ofReal_pow, re_eq_add_conj]; ring

theorem persists_of {b : Pl k → ℝ} {r : ℝ} (h : Windows (fun v : GaussianFoundations.Ideles.DegOne k => (b v.1 : ℂ)) r) (hr : 1 ≤ r + r) : Persists b :=
  ⟨0, r + r, hr, fun u cu su => by
    simpa only [add_zero, ofReal_add, add_mul] using (h cu su).add (h cu su)⟩

theorem persists {A : Pl k → ℂ} (bA : Bd A) (h1 : Mean (fun v => A v * conj (A v)) 1)
    (h2 : Mean (fun v => A v * conj (conj (A v))) 0 ∨ ∃ t, ∀ᶠ v in cofinite, A v = conj (A v) * osc t v) : Persists fun v => (A v).re ^ 2 := by
  have W := (win bA bA h1).1
  rcases h2 with h2 | ⟨t, e⟩
  · obtain ⟨W1, W2⟩ := win (ψ := fun v => conj (A v)) bA (bA.imp fun C h v => (RCLike.norm_conj _).trans_le (h v)) h2
    refine persists_of (r := 1 / 2) (((W.mul (1 / 2)).add ((W1.mul (1 / 4)).add (W2.mul (1 / 4)))).congr (.of_forall fun v => ?_) (by simp)) (by norm_num)
    rw [sq_re, conj_conj]
  have e' : ∀ᶠ v : GaussianFoundations.Ideles.DegOne k in cofinite, 1 / 2 * (A v.1 * conj (A v.1)) + (1 / 4 * (osc t v.1 * (A v.1 * conj (A v.1))) +
      1 / 4 * (osc (-t) v.1 * (A v.1 * conj (A v.1)))) = (((A v.1).re ^ 2 : ℝ) : ℂ) := (ev_deg e).mono fun v h => by
    have h' := congrArg conj h
    rw [map_mul, conj_conj, ← oscillation_neg₂] at h'
    rw [sq_re]
    linear_combination (-1 / 4 * A v.1) * h + (-1 / 4 * conj (A v.1)) * h'
  by_cases t0 : t = 0
  · subst t0
    refine persists_of (r := 1) (W.congr (e'.mono fun v h => ?_) (by simp)) (by norm_num)
    rw [← h, neg_zero, oscillation_zero]; ring
  refine ⟨Real.pi / t, 1, le_rfl, fun u cu su => ?_⟩
  have c1 := W.cancel (τ := t) (y := Real.pi / t) (by rw [mul_div_cancel₀ _ t0, exp_pi_mul_I]) cu su
  have c2 := W.cancel (τ := -t) (y := Real.pi / t) (by rw [neg_mul, mul_div_cancel₀ _ t0, ofReal_neg, neg_mul, exp_neg_pi_mul_I]) cu su
  have sh : Tendsto (· + Real.pi / t) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have c0 := (W cu su).add ((W cu su).comp sh)
  have w := window_congr su e'
  refine Tendsto.congr' ?_ ((((c0.const_mul (1 / 2)).add ((c1.const_mul (1 / 4)).add (c2.const_mul (1 / 4))))).trans (le_of_eq (congrArg 𝓝 (by push_cast; ring))))
  filter_upwards [w, sh.eventually w] with x h h'
  rw [← h, ← h']
  simp only [window_add su, window_mul, Function.comp]
  ring

variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L}

theorem uncorrelated {A : Pl k → ℂ} (bA : Bd A) (h : ∀ α : Sys k, LanglandsGroupTheory.Represents Θ α → Mean (fun v => A v * conj (tr α v)) 0) (z : ℂ) :
    Uncorrelated Θ fun v => (z * A v).re := by
  intro Z Fr B
  obtain ⟨C, hC⟩ := id bA
  refine spreads_of_windows B.pos (B := ‖z‖ * C) (fun v => (abs_re_le_norm _).trans ?_) ?_
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC v) (norm_nonneg _)
  rintro _ ⟨σ, -, rfl⟩
  have c : ∃ d, IsChar d σ.char := by
    let _ := σ.fintype
    let _ := σ.dec
    exact ⟨_, isChar_trace σ.hom σ.continuous fun g => σ.mem_unitary g⟩
  obtain ⟨d, c⟩ := c
  obtain ⟨α, ha, ea⟩ := B.char c
  obtain ⟨β, hb, eb⟩ := B.char c.star
  have W1 := (win bA (tempered_of_represents ha).2 (h α ha)).2
  have W2 := (win bA (tempered_of_represents hb).2 (h β hb)).1
  refine ((W1.mul (conj z / 2)).add (W2.mul (z / 2))).congr ?_ (by simp)
  filter_upwards [ea, eb] with v h1 h2
  rw [← h1, ← h2, re_eq_add_conj]
  simp only [Pi.star_apply, RCLike.star_def, conj_conj, map_mul]
  ring

omit [GaussianFoundations.Integers.Large L] in
theorem orth (R : St_rankin) {S T : Finset (Pl k)} {a α : Sys k} (ha : IsUnimodularCuspidalOff S a) (na : ¬ LanglandsGroupTheory.Represents Θ a) {r : ℕ} {c : Fin r → Sys k}
    (hc : ∀ i, IsUnimodularCuspidalOff T (c i) ∧ LanglandsGroupTheory.Represents Θ (c i)) (e : ∀ v ∉ T, α v = ∑ i, c i v) : Mean (fun v => tr a v * conj (tr α v)) 0 := by
  have m (i) : Mean (fun v => tr a v * conj (tr (c i) v)) 0 :=
    (R k (S ∪ T) a (c i) (ha.mono Finset.subset_union_left) ((hc i).1.mono Finset.subset_union_right)).2.resolve_right fun ⟨t, h⟩ =>
      na ((represents_map_mul_osc (hc i).2 t).congr ((ev_notMem _).mono fun v hv => (h v hv).symm))
  intro t
  refine residue_congr (residue_sum Finset.univ fun i => m i t) (((ev_notMem T).mono fun v hv => ?_).filter_mono inf_le_left) (by simp)
  simp only [tr, e v hv, Multiset.sum_sum, map_sum, Finset.mul_sum]

end Geo

theorem s_geo : St_geo := by
  intro R L _ _ Θ hE k _ _ H n f G
  rcases le_or_gt n 2 with hn | hn
  · exact represents_low hE Θ hn f
  by_contra na
  obtain ⟨g, hg⟩ := (s_eig k).2 n (by omega) (ofReleaseK f)
  have ha : IsUnimodularCuspidalOff f.S (FormsAsCovers.Statement.params f) := ⟨⟨g, hg⟩, fun v hv => unr k g v _ (hg v hv)⟩
  have hb : IsUnimodularCuspidalOff f.S (cj (FormsAsCovers.Statement.params f)) := ⟨(Main.Top.s_RankinSelbergIntegrals_satakeTheoryBasicProperties k).cj _ _ ha.1, fun v hv z hz => by
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    exact (RCLike.norm_conj _).trans (ha.2 v hv w hw)⟩
  have bA := (auxiliary_assembly_step_holds k).tm _ ha.tm
  have e (v) : tr (cj (FormsAsCovers.Statement.params f)) v = conj (tr (FormsAsCovers.Statement.params f) v) := (map_multiset_sum conj _).symm
  obtain ⟨r1, r2⟩ := R k _ _ _ ha hb
  refine G hn L Θ hE (fun L' _ _ Θ' s => ?_) (Geo.persists (A := tr (FormsAsCovers.Statement.params f)) bA r1 (r2.imp (fun h => by simpa only [e] using h) fun ⟨t, h⟩ =>
    ⟨t, (ev_notMem f.S).mono fun v hv => ?_⟩))
  · have u := Geo.uncorrelated (Θ := Θ') bA fun α h => let ⟨_, _, _, hc, e⟩ := H α (h.transfer s); Geo.orth R ha na hc e
    have u1 := u 1
    have u2 := u (-I)
    simp only [one_mul, neg_mul, neg_re, I_mul_re, neg_neg] at u1 u2
    exact ⟨u1, u2⟩
  · rw [← e]
    refine (congrArg Multiset.sum (h v hv)).trans ?_
    rw [Multiset.sum_map_mul_right, Multiset.map_id']; rfl

end GeneralLinearForms.Descent
