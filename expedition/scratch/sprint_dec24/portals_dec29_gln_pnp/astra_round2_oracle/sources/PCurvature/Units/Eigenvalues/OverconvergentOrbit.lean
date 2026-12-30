import PCurvature.TraceFormula.Nuclear.Formal

noncomputable section
namespace PCurvatureTheory.Diag.Eigen
open Trace PowerSeries Finset Filter Topology
open scoped Polynomial
variable {K κ : Type*} [NormedField K] [Fintype κ] {q : K[X]} {Q : ℕ} {α β : K} {f : K⟦X⟧} {ε b : ℝ}

def psi (Q : ℕ) (α : K) : Module.End K K⟦X⟧ := ∑ a ∈ range Q, α ^ a • cartier Q a

theorem psi_apply : psi Q α f = ∑ a ∈ range Q, α ^ a • cartier Q a f := by simp [psi]

theorem coeff_psi_pow (hα : α ^ Q = α) (m N : ℕ) (f : K⟦X⟧) :
    coeff N ((psi Q α ^ m) f) = ∑ a ∈ range (Q ^ m), α ^ a * coeff (Q ^ m * N + a) f := by
  have split (F : ℕ → K) (M) : ∑ c ∈ range (Q * M), F c = ∑ a ∈ range M, ∑ b ∈ range Q, F (Q * a + b) := by
    induction M with
    | zero => simp
    | succ M ih => rw [mul_add_one, sum_range_add, ih, sum_range_succ]
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ', split]
    simp [psi_apply, mul_sum, pow_add, pow_mul, hα, mul_add, mul_assoc, add_assoc]

theorem psi_mul_stretch (f g : K⟦X⟧) : psi Q α (f * stretch Q g) = psi Q α f * g := by
  simp only [psi_apply, sum_mul, smul_mul_assoc]
  exact sum_congr rfl fun a ha => by rw [cartier_mul_stretch (mem_range.1 ha)]

theorem sum_cartier (hQ : 0 < Q) (f : K⟦X⟧) : ∑ a ∈ range Q, X ^ a * stretch Q (cartier Q a f) = f := by
  ext k
  simp only [map_sum, coeff_X_pow_mul', coeff_stretch, coeff_cartier]
  rw [sum_eq_single_of_mem (k % Q) (mem_range.2 (k.mod_lt hQ))]
  · simp [k.mod_le Q, Nat.dvd_sub_mod, Nat.mul_div_cancel']
  · intro a ha ne
    simp only [ite_eq_right_iff]
    exact fun le d => (ne ((Nat.mod_eq_of_lt (mem_range.1 ha)).symm.trans ((Nat.modEq_iff_dvd' le).2 d))).elim

theorem eventually_within (h : Over q f) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ b in atTop, Within q ε b f := by
  obtain ⟨δ, hδ, a, h⟩ := h
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  exact (eventually_ge_atTop a).mono fun b => h.mono hε.2.le

variable [IsUltrametricDist K]

theorem interpolate (h : Stable q Q) (hε : 0 ≤ ε) (hb : 0 ≤ b) (h1 : Bd 1 f) (h2 : Within q (Q * ε) (b * b) f) : Within q ε b f := by
  intro n k hk
  have le := h2.mono (δ := ε + ε) (by nlinarith [show (2 : ℝ) ≤ Q from mod_cast h.one_lt]) le_rfl n k hk
  rw [neg_add, add_mul, Real.exp_add] at le
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [(h.bd_pow_mul n).2 h1 k, norm_nonneg (coeff k ((q : K⟦X⟧) ^ n * f))]

variable [CompleteSpace K] (h : Stable q Q) (h1 : ‖α‖ ≤ 1) (hu : ‖q.eval α‖ = 1)
include h h1 hu

theorem value_sum {J : Type*} {s : Finset J} {f : J → K⟦X⟧} (hf : ∀ i ∈ s, Over q (f i)) :
    Trace.value q α (∑ i ∈ s, f i) = ∑ i ∈ s, Trace.value q α (f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using value_coe h.1 h1 hu 0
  | cons a s ha ih =>
    rw [forall_mem_cons] at hf
    rw [sum_cons, sum_cons, value_add h.1 h1 hu hf.1 (h.dagger.sum_mem hf.2), ih hf.2]

theorem value_psi (hα : α ^ Q = α) (hf : Over q f) : Trace.value q α (psi Q α f) = Trace.value q α f := by
  have hc (a) (ha : a ∈ range Q) : Over q (cartier Q a f) := by
    obtain ⟨ε, ⟨c, hc⟩, hb, hε⟩ := (h.within_cartier.and ((eventually_within hf).and self_mem_nhdsWithin)).exists
    obtain ⟨b, hb⟩ := hb.exists
    exact ⟨_, mul_pos (mod_cast h.one_lt.le) hε, _, hc a (mem_range.1 ha) b f hb⟩
  have key (P : ℕ → K[X]) (g : ℕ → K⟦X⟧) (hg : ∀ a ∈ range Q, Over q (g a)) :
      Trace.value q α (∑ a ∈ range Q, (P a : K⟦X⟧) * g a) = ∑ a ∈ range Q, (P a).eval α * Trace.value q α (g a) := by
    rw [value_sum h h1 hu fun a ha => (over_coe h.1 _).mul h.1 (hg a ha)]
    exact sum_congr rfl fun a ha => by rw [value_mul h.1 h1 hu (over_coe h.1 _) (hg a ha), value_coe h.1 h1 hu]
  have e1 := key (fun a => .C (α ^ a)) _ hc
  have e2 := key (.X ^ ·) _ fun a ha => (hc a ha).stretch h
  simp only [Polynomial.coe_C, ← smul_eq_C_mul, ← psi_apply] at e1
  simp only [Polynomial.coe_pow, Polynomial.coe_X, sum_cartier h.one_lt.le] at e2
  rw [e1, e2]
  exact sum_congr rfl fun a ha => by simp [value_stretch h h1 hu (hc a ha), hα]

theorem exists_orbit (hα : α ^ Q = α) {e : κ → K⟦X⟧} {G : κ → κ → K⟦X⟧} (hG : ∀ i j, Over q (G i j)) (bG : ∀ i j, Bd 1 (G i j))
    (he : ∀ i, e i = ∑ j, G i j * stretch Q (e j)) {v : κ → K} (hv : ∀ i, ‖v i‖ ≤ 1)
    (eig : ∀ j, ∑ i, v i * Trace.value q α (G i j) = β * v j) :
    ∃ ε > 0, ∃ b, ∀ m, ∃ u : κ → K⟦X⟧, (∀ i, Bd 1 (u i)) ∧ (∀ i, Within q ε b (u i)) ∧ (∀ i, Trace.value q α (u i) = β ^ m * v i) ∧
      (psi Q α ^ m) (∑ i, C (v i) * e i) = ∑ i, u i * e i := by
  have wG := eventually_all.2 fun x : κ × κ => eventually_within (hG x.1 x.2)
  have wv := eventually_all.2 fun i => eventually_within (over_coe h.1 (.C (v i)))
  obtain ⟨ε, ⟨c, hc⟩, wG, wv, hε : 0 < ε⟩ := (h.within_cartier.and (wG.and (wv.and self_mem_nhdsWithin))).exists
  obtain ⟨a, wG⟩ := (eventually_all.2 wG).exists
  obtain ⟨b, wv, b0, hb⟩ := ((eventually_all.2 wv).and ((eventually_ge_atTop 0).and (eventually_ge_atTop (c * Real.exp ε * a)))).exists
  refine ⟨ε, hε, b, fun m => ?_⟩
  induction m with
  | zero =>
    exact ⟨fun i => C (v i), fun i => (bd_C _).mono (hv i), by simpa using wv, fun i => by simpa using value_coe h.1 h1 hu (.C (v i)), rfl⟩
  | succ m ih =>
    obtain ⟨u, bu, wu, vu, eu⟩ := ih
    have ou (i) : Over q (u i) := ⟨ε, hε, b, wu i⟩
    have bd (j) : Bd 1 (psi Q α (∑ i, u i * G i j)) := by
      rw [psi_apply]
      exact .sum zero_le_one fun a _ => (((Bd.sum zero_le_one fun i _ => (bu i).unit_mul (bG i j)).cartier Q a).smul _).mono
        (by simpa using pow_le_one₀ (norm_nonneg _) h1)
    refine ⟨_, bd, fun j => interpolate h hε.le b0 (bd j) ?_, fun j => ?_, ?_⟩
    · have w (i) := (wG (i, j)).mul h.1 hε.le (wu i)
      simp only [psi_apply, mul_comm (u _)]
      refine .sum (by positivity) fun k hk => ?_
      have w' := hc k (mem_range.1 hk) _ _ (Within.sum (s := univ) (w j).nonneg fun i _ => w i)
      exact (w'.smul _).mono le_rfl ((mul_le_of_le_one_left w'.nonneg (by simpa using pow_le_one₀ (norm_nonneg _) h1)).trans (by nlinarith))
    · have o (i) (_ : i ∈ univ) := (ou i).mul h.1 (hG i j)
      rw [value_psi h h1 hu hα (h.dagger.sum_mem o), value_sum h h1 hu o]
      simp only [value_mul h.1 h1 hu (ou _) (hG _ _), vu, mul_assoc, ← mul_sum, eig, pow_succ]
    · simp only [pow_succ', Module.End.mul_apply, eu, ← psi_mul_stretch, ← map_sum, sum_mul]
      rw [sum_comm]
      simp only [mul_assoc, ← mul_sum, ← he]

end PCurvatureTheory.Diag.Eigen
