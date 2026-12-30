import GaussianModel.Arakelov.Places.Orbits
import PCurvature.Hull.Conjugation.Gamma

namespace PCurvatureTheory.Hull
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Filter GaussianVarieties Setting Ground Arakelov.Places
open GaussianFoundations.Motives (GalQ)
open GaussianVarieties.Pascal (numberFields theta_le field_le galOf galOf_flow act_eq tendsto_gal continuous_galOf)

variable [Ground] {v : L.Place}

namespace Conjugation

theorem exists_lift {u} (h : u ∈ tower.act.periods v) : ∃ z, Fixes z v ∧ galOf z = (Flow.snd GalQ u)⁻¹ := by
  let q : G →* GalQ := galOf.comp (.inr _ G)
  have c : Continuous q := continuous_galOf.comp (.prodMk_right _)
  have time (t g) : galOf (t, g⁻¹) = (q g)⁻¹ := Eq.trans (b := galOf (1, g⁻¹)) (by simpa [galOf_flow] using map_mul galOf (t, 1) (1, g⁻¹)) (map_inv q g)
  have key (g) {ι : Type} [Finite ι] {X : L.Sub ι} (x : Pascal.field matrices X) : galExt g X = numberFields (q g) X := by
    have := act_eq (1, g⁻¹) x
    rw [time, act_apply, inv_inv] at this
    exact (flow_spec (galExt.mem _ (field_le x))).1.symm.trans this
  obtain ⟨g, e⟩ : Flow.snd GalQ u ∈ q.range := (facts numberFields Θ.constants_le).subgroup (isCompact_range c).isClosed fun _ _ X x k =>
    (numberFields.fixed_iff.1 (galExt.fixed_iff.2 ⟨field_le x, fun g => (key g x).trans (k _ ⟨g, rfl⟩)⟩)).2 _
  have : CompactSpace q.ker := isCompact_iff_compactSpace.1 (isClosed_singleton.preimage c).isCompact
  obtain ⟨a, f⟩ := (subExt galExt q.ker).conjugate_point (act (.ofAdd (Flow.pos _ u), g⁻¹)) ((SitedFieldEmbedding.id L).toPartialFieldEmb _) (point v) (point v) fun ι _ X m => by
    replace m := (fixedBy_apply ..).1 m
    have x : Pascal.field matrices X := (facts galExt Θ.constants_le).intermediate theta_le field_le m.1 fun g k =>
      m.2 g (numberFields.faithful (q g) fun _ _ Y y => (key g y).symm.trans (k _ Y y))
    exact (h ι X x).symm.trans (congrArg (val v ·) (by rw [act_eq _ x, time, e]; rfl))
  exact ⟨(.ofAdd (Flow.pos _ u), (a.1 * g)⁻¹), fun ι _ X m => .trans (congrArg (val v ·) (by simp [act, galExt.mul_apply _ _ m])) (f m).symm,
    by rw [time, map_mul, q.mem_ker.1 a.2, one_mul, e]⟩

theorem isNumbers {K : Type} [QuaternionForms.CField K] {α : QuaternionForms.Translations K Flow.line} {X : α.Extension (.prod GalQ)} {ψ : QuaternionForms.OpsIn X.L L}
    (k : ψ.PresentsCover tower X.β) : X.IsNumbers := fun U _ o => by
  have large := likely_over (ae_periods.mono fun _ h (p : Nat.Primes) => h.1 p)
  obtain ⟨B, m, -, inj⟩ := tower.exists_primitive
  obtain ⟨θ, selects⟩ := matrices.splitting.exists_selects
  have small := tower.asymptotic m inj le_rfl (θ := 1) (by simp [tower.act.one_apply m, tendsto_const_nhds]) ((o.preimage (Flow.snd GalQ).2).mem_nhds U.one_mem)
  simp only [Pi.one_apply, Flow.pos_one, inv_one, one_mul] at small
  have near := eventually_comap.1 (eventually_inf_principal.1 ((tendsto_gal selects).eventually (o.mem_nhds U.one_mem)))
  refine (Nat.cofinite_eq_atTop ▸ (Set.Finite.image Subtype.val (exists_of_likely (large.and (small.and (near.and exists_frobenius))))).eventually_cofinite_notMem).mono
    fun p n prime => ?_
  obtain ⟨v, e, small, near, z, mod, fix⟩ := by_contra fun k => n ⟨⟨p, prime⟩, k, rfl⟩
  obtain ⟨o, -, D, spots⟩ := exists_below k (e.trans_ne (periods_ne _))
  exact ⟨o, (spots (some ⟨p, prime⟩)).2 e, fun σ m z => (QuotientGroup.eq_one_iff _).2 (small σ (D.le m) z), _, D.ge fix.tower,
    (Real.log_exp _).symm.trans (congrArg Real.log mod), _, selects.isFrobenius (⟨p, prime⟩, v),
    (QuotientGroup.eq.2 (show (galOf z)⁻¹⁻¹ * _ ∈ U by rw [inv_inv]; exact near (_, z) rfl ⟨mod, fix⟩)).symm⟩

end Conjugation

open Conjugation in
theorem exists_fixes_conj (e : periods v = ⊤) {i : Qbar} (sq : i ^ 2 = -1) : ∃ z, Fixes z v ∧ gal z i = -i := by
  obtain ⟨K, _, α, φ, h⟩ := QuaternionForms.exists_presentsCover Θ.cover
  obtain ⟨X, ψ, k⟩ := h.exists_extension tower
  obtain ⟨_, _, _, κ, A, -⟩ := k.arithmetic
  obtain ⟨o, -, stab, spots⟩ := exists_below k (e.trans_ne top_ne_bot)
  obtain ⟨D, μ, splits, eq, -⟩ := A.exists_splits ((spots none).2 e) (A.nonempty_completion o).some
  have := h.integral
  obtain ⟨u, m, neg⟩ := exists_conj ((isNumbers k).isTower A splits) sq
  obtain ⟨z, fix, inv⟩ := exists_lift (stab.le (eq.le m))
  exact ⟨z, fix, by rw [gal_eq, inv]; exact (Flow.snd GalQ u).symm_apply_eq.2 (by rw [map_neg, neg, neg_neg])⟩

end PCurvatureTheory.Hull
