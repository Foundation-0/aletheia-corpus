import PCurvature.TraceFormula.PadicCrystal

noncomputable section
namespace PCurvatureTheory.Diag.Eigen
open Trace Trace.Padic PowerSeries Finset Filter Topology
open scoped Polynomial
variable {p : ℕ} [Fact p.Prime] {κ : Type} [Fintype κ] {L L' : ℂ_[p]⟦X⟧ →ₗ[ℂ_[p]] ℂ_[p]}

theorem bd_map (f : ℤ_[p]⟦X⟧) : Bd 1 (f.map incl) := fun k => by
  rw [coeff_map, norm_incl]; exact PadicInt.norm_le_one _

structure Short (L : ℂ_[p]⟦X⟧ →ₗ[ℂ_[p]] ℂ_[p]) : Prop where
  finite : ∀ᶠ W in atTop, ∀ f, X ^ W ∣ f → L f = 0
  le (b f) : Bd b f → ‖L f‖ ≤ b

theorem Short.zero : Short (p := p) 0 := ⟨by simp, fun b f h => by simpa using h.nonneg⟩

theorem Short.add (h : Short L) (h' : Short L') : Short (L + L') :=
  ⟨(h.1.and h'.1).mono fun W e f d => by simp [e.1 f d, e.2 f d],
    fun b f l => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h.2 b f l) (h'.2 b f l))⟩

theorem Short.smul (h : Short L) {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) : Short (c • L) :=
  ⟨h.1.mono fun W e f d => by simp [e f d], fun b f l => by simpa using (mul_le_of_le_one_left (norm_nonneg _) hc).trans (h.2 b f l)⟩

theorem span_eq_top {R J : Type} [CommRing R] [IsLocalRing R] {u : J → κ → R}
    (h : ∀ c : κ → R, (∀ N, ∑ j, u N j * c j ∈ IsLocalRing.maximalIdeal R) → ∀ j, c j ∈ IsLocalRing.maximalIdeal R) :
    Submodule.span R (Set.range u) = ⊤ := by
  classical
  refine (eq_top_or_exists_le_coatom _).resolve_right fun ⟨M, hM, le⟩ => hM.1 (eq_top_iff.2 fun x _ => ?_)
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 (isSimpleModule_iff_isCoatom.2 hM)
  obtain rfl := IsLocalRing.eq_maximalIdeal hI
  choose c hc using fun j => Ideal.Quotient.mk_surjective ((e.1 ∘ₗ M.mkQ) fun i => if j = i then 1 else 0)
  have key (x) : x ∈ M ↔ ∑ j, x j * c j ∈ IsLocalRing.maximalIdeal R := by
    have := (e.1 ∘ₗ M.mkQ).pi_apply_eq_sum_univ x
    simp only [← hc, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, ← map_sum] at this
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← this]
    simp
  exact (key x).2 (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (h c (fun N => (key _).1 (le (Submodule.subset_span ⟨N, rfl⟩))) j))

theorem dvd_iff {f : ℤ_[p]⟦X⟧} : (p : ℤ_[p]⟦X⟧) ∣ f ↔ ∀ N, coeff N f ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
  simp only [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, ← map_natCast (C (R := ℤ_[p]))]
  refine ⟨fun ⟨g, e⟩ N => ⟨coeff N g, by rw [e, coeff_C_mul]⟩, fun h => ?_⟩
  choose g hg using h
  exact ⟨.mk g, by ext N; rw [coeff_C_mul, coeff_mk, hg]⟩

def Free (e : κ → ℤ_[p]⟦X⟧) : Prop :=
  ∀ h : κ → ℤ_[p][X], (p : ℤ_[p]⟦X⟧) ∣ ∑ i, (h i : ℤ_[p]⟦X⟧) * e i → ∀ i, (p : ℤ_[p]⟦X⟧) ∣ h i

variable {e : κ → ℤ_[p]⟦X⟧}

theorem Free.exists_short (h : Free e) (D : ℕ) (t : κ × Fin D → ℂ_[p]) (ht : ∀ j, ‖t j‖ ≤ 1) :
    ∃ L, Short L ∧ ∀ j : κ × Fin D, L (X ^ (j.2 : ℕ) * (e j.1).map incl) = t j := by
  classical
  have top := span_eq_top (u := fun N (j : κ × Fin D) => coeff N (X ^ (j.2 : ℕ) * e j.1)) fun c hc j => by
    have coe (i) : ((∑ k : Fin D, .monomial k (c (i, k)) : ℤ_[p][X]) : ℤ_[p]⟦X⟧) = ∑ k : Fin D, C (c (i, k)) * X ^ (k : ℕ) := by
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
      simp
    have := dvd_iff.1 (h (fun i => ∑ k : Fin D, .monomial k (c (i, k))) (dvd_iff.2 fun N => by
      simpa only [coe, Fintype.sum_prod_type, sum_mul, map_sum, mul_assoc, coeff_C_mul, mul_comm (c _)] using hc N) j.1) j.2
    simpa only [coe, map_sum, coeff_C_mul_X_pow, Fin.val_inj, Fintype.sum_ite_eq] using this
  have all (x : κ × Fin D → ℤ_[p]) : ∃ L, Short L ∧ ∀ j : κ × Fin D, L (X ^ (j.2 : ℕ) * (e j.1).map incl) = incl (x j) := by
    induction (top.ge trivial : x ∈ _) using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨N, rfl⟩ := hx
      exact ⟨coeff N, ⟨(eventually_gt_atTop N).mono fun W l f d => X_pow_dvd_iff.1 d N l, fun b f h => h N⟩, fun j => by
        simp only [← coeff_map, map_mul, map_pow, map_X]⟩
    | zero => exact ⟨0, .zero, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨L, hL, e⟩ := hx
      obtain ⟨L', hL', e'⟩ := hy
      exact ⟨_, hL.add hL', fun j => by simp [e j, e' j]⟩
    | smul c x _ hx =>
      obtain ⟨L, hL, e⟩ := hx
      exact ⟨_, hL.smul ((norm_incl c).trans_le c.norm_le_one), fun j => by rw [LinearMap.smul_apply, e j]; exact (map_mul _ _ _).symm⟩
  choose L hL eL using fun j => all (Pi.single j 1)
  exact ⟨∑ j, t j • L j, sum_induction _ Short (fun _ _ => .add) .zero fun j _ => (hL j).smul (ht j), fun j => by simp [eL _ j, Pi.single_apply]⟩

theorem Free.exists_sum (h : Free e) {q : ℂ_[p][X]} (hq : Unital q) {α : ℂ_[p]} (h1 : ‖α‖ ≤ 1) (hu : ‖q.eval α‖ = 1) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (b : ℝ) (i₀ : κ) : ∃ (W : ℕ) (c : ℕ → ℂ_[p]), ∀ u : κ → ℂ_[p]⟦X⟧, (∀ i, Within q ε b (u i)) →
      ‖∑ N ∈ range W, c N * coeff N (∑ i, u i * (e i).map incl) - Trace.value q α (u i₀)‖ ≤ δ := by
  classical
  obtain ⟨n, hn⟩ := ((Series.tendsto_decay hε b).eventually (ge_mem_nhds hδ)).exists
  obtain ⟨L, hL, eL⟩ := h.exists_short ((q.natDegree + 1) * n) (fun j => if j.1 = i₀ then α ^ (j.2 : ℕ) / (q ^ n).eval α else 0) fun j => by
    split_ifs <;> simp [hu, pow_le_one₀, h1]
  obtain ⟨W, hW⟩ := hL.finite.exists
  have coe (W) (f : ℂ_[p]⟦X⟧) : (trunc W f : ℂ_[p]⟦X⟧) = ∑ N ∈ range W, coeff N f • (X : ℂ_[p]⟦X⟧) ^ N := by
    ext k; simp [coeff_trunc, coeff_X_pow]
  have sum (f : ℂ_[p]⟦X⟧) : ∑ N ∈ range W, L ((q : ℂ_[p]⟦X⟧) ^ n * X ^ N) * coeff N f = L (q ^ n * f) := by
    have := hW (q ^ n * (f - trunc W f)) (.mul_left (X_pow_dvd_iff.2 fun k hk => by simp [coeff_trunc, hk]) _)
    rw [mul_sub, map_sub, sub_eq_zero, coe] at this
    simp only [this, mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul, mul_comm (coeff _ f)]
  have num (f : ℂ_[p]⟦X⟧) (i) : L (numer q n f * (e i).map incl) = if i = i₀ then (numer q n f).eval α / (q ^ n).eval α else 0 := by
    rw [numer, coe, Polynomial.eval, eval₂_trunc_eq_sum_range]
    simp only [sum_range, sum_mul, smul_mul_assoc, map_sum, map_smul, fun k => eL (i, k)]
    split_ifs <;> simp [sum_div, mul_div_assoc]
  refine ⟨W, fun N => L ((q : ℂ_[p]⟦X⟧) ^ n * X ^ N), fun u wu => ?_⟩
  have bd (i) := (within_iff_numer.1 (wu i) n).mono hn
  have l1 := hL.le _ _ (Bd.sum (s := univ) hδ.le fun i _ => (bd i).mul_unit (bd_map (e i)))
  have l2 := Series.norm_value_sub_le hq h1 hu ⟨ε, hε, b, wu i₀⟩ (s := q ^ n) (P := numer q n (u i₀)) (b := δ) (by simpa using hq.bd_pow n)
    (by simp [hu]) (by simpa using bd i₀)
  rw [sum, ← dist_eq_norm]
  refine (dist_triangle_max _ ((numer q n (u i₀)).eval α / (q ^ n).eval α) _).trans (max_le ?_ (by rwa [dist_comm, dist_eq_norm]))
  simpa only [sub_mul, map_sum, map_sub, num, sum_sub_distrib, Fintype.sum_ite_eq', dist_eq_norm, mul_sum, mul_assoc] using l1

end PCurvatureTheory.Diag.Eigen
