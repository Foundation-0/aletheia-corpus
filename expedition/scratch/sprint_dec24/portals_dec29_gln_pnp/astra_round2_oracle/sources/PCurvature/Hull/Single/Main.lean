import PCurvature.Hull.Single.Places
import PCurvature.Hull.Single.Scale
import PCurvature.Hull.Complex.Main
import PCurvature.Hull.Conjugation.Main
import PCurvature.Hull.Descent.Defs

noncomputable section

namespace PCurvatureTheory.Hull

open GaussianFoundations GaussianFoundations.Places Lin.Sub Filter Topology MeasureTheory GaussianVarieties Setting Ground RankTwoForms.Planes NumberField
open Arakelov.Places (Over powers numbers periods exists_fixes Agree constants_le_numberField)
open GaussianVarieties.Pascal (galOf act_eq field_le)
open Maass.Reduction.ValuationRanks.Valuations (pol HasValue exists_value)

variable [Ground] {F ι κ : Type} [Field F] [NumberField F] [Finite ι] [Finite κ] {v : L.Place}

namespace Single

theorem sees {e : F →+* Qbar} {w} (h : Above e w v) : Sees h.1 e w := fun x l => by
  have := h.num (x := (x ^ τ.N ·)) (s := 11)
  simp only [_root_.map_pow] at this
  refine this (.pow _ (Width.Linear.short (Q := .N τ))) fun c k => .of_forall fun i => ?_
  rw [mul_comm, Real.exp_nat_mul]; exact pow_le_pow_left₀ (apply_nonneg w x) (l.trans (Real.exp_le_exp.2 (by linarith))) _

theorem exists_moves (top : periods v = ⊤) : ∃ c, modulus c = 1 ∧ Fixes c v ∧ gal c ≠ 1 := by
  obtain ⟨i, sq⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qbar) two_pos
  obtain ⟨z, fix, e⟩ := exists_fixes_conj top sq
  obtain ⟨c, mod, fix'⟩ := exists_fixes (t := -z.1.toAdd / 2) (top.ge trivial)
  refine ⟨z * (c * c), by simp only [_root_.map_mul, mod]; simp [modulus_apply, ← Real.exp_add], fix.mul (fix'.mul fix'), fun h => ?_⟩
  have k : gal z (gal c (gal c i)) = i := by simpa using DFunLike.congr_fun h i
  have : -i = i := by obtain a | a := sq_eq_sq_iff_eq_or_eq_neg.1 (show gal c i ^ 2 = i ^ 2 by rw [← _root_.map_pow, sq]; simp) <;> simpa [a, e] using k
  simp [CharZero.neg_eq_self_iff.1 this] at sq

theorem exists_constant {a : L.Map ι κ} {C} (n : Neutral C) (e : val v a.graph = val v C) (h : pol (val v) a ≤ 0) : ∃ c, Neutral.HasMap c ∧ HasValue (val v) (a - c) 0 := by
  obtain ⟨b, k⟩ := exists_value h
  obtain ⟨c, rfl⟩ : ∃ c : L.Map ι κ, c.graph = C := by
    have p : C.comap .inr = ⊥ := rk_eq_zero.1 (by rw [← (val v).rk_eq, val_comap v _ n, ← e]; exact k.pol_eq)
    have q : rk C = Nat.card ι := by rw [← (val v).rk_eq, ← e, Spec.rk_eq, a.rk_graph]
    exact ⟨.ofGraph _ (rk_eq_card.1 (by simpa [p, rk_bot, q] using rk_map_fst_add C)) p, by simp⟩
  exact ⟨c, n, sub_self b ▸ k.sub (e.symm.trans k)⟩

end Single

open Single

variable [Algebra F Qbar] (w : InfinitePlace F)

theorem exists_single : ∃ S ∈ ae (placesOver (algebraMap F Qbar) w), ∀ v ∈ S, ∀ v' ∈ S,
    (∀ {ι : Type} [Finite ι] {X : L.Sub ι}, KF F X → ∃ C, Neutral C ∧ val v X = val v C ∧ val v' X = val v' C) ∧
    ∀ {ι κ : Type} [Finite ι] [Finite κ] {a : L.Map ι κ}, (KF F).HasMap a → ∀ {s t}, s < t → rkBelow v s a ≤ rkBelow v' t a := by
  obtain ⟨S, m, agree⟩ := exists_agreement (algebraMap F Qbar) w (.of_forall fun v o => exists_embedding o fun T => by
    have : NumberField (IntermediateField.adjoin ℚ (T : Set Qbar)) :=
      { to_finiteDimensional := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x }
    exact (existsUnique_above _ o).exists.imp fun _ h => sees h) fun _ => exists_moves
  obtain ⟨S', m', mul⟩ := exists_isometric none
  refine ⟨{v | Above (algebraMap F Qbar) w v ∧ v ∈ S ∩ S'}, ae_placesOver.2 (mem_of_superset (inter_mem m m') fun _ h a => ⟨a, h⟩), fun v ⟨o, a, b⟩ v' ⟨o', a', b'⟩ => ?_⟩
  obtain ⟨z, mod, h, fix⟩ := agree v a v' a' _ _ (sees o) (sees o') 0
  have e {ι : Type} [Finite ι] {X : L.Sub ι} (x : KF F X) : act z X = X := by
    rw [act_eq z x.1, show z.1.toAdd = 0 from Real.exp_injective mod]; exact x.2 _ fun y => by simpa [gal_eq] using fix y
  refine ⟨fun x => by simpa only [e x] using h (field_le x.1), fun {_ _ _ _ f} x _ _ l => ?_⟩
  have k : Kbar.HasMap f := field_le x.1
  have := (mul v b v' b' o.1 o'.1 z (by simpa using mod) h.same k l).1
  rwa [show (act z).onMap f = f from Lin.Map.graph_injective ((PHom.graph_onMap _ k).trans (e x)), one_mul] at this

theorem ae_single : ∀ᵐ v ∂placesOver (algebraMap F Qbar) w, ∀ {ι κ : Type} [Finite ι] [Finite κ] (a : L.Map ι κ), (KF F).HasMap a →
    (∀ s t, s < t → meanRk (algebraMap F Qbar) w s a ≤ rkBelow v t a) ∧
    (rkBelow v 0 a ≤ 0 → ∀ ε > 0, ∃ C, Neutral.HasMap C ∧ ∃ s > 0, meanRk (algebraMap F Qbar) w s (a - C) ≤ ε) := by
  obtain ⟨S, m, h⟩ := exists_single w
  have mean {v} (p : v ∈ S) {ι κ : Type} [Finite ι] [Finite κ] {a : L.Map ι κ} (k : (KF F).HasMap a) (s t) (l : s < t) : meanRk (algebraMap F Qbar) w s a ≤ rkBelow v t a :=
    (integral_mono_ae (integrable_rkBelow ..) (integrable_const (rkBelow v t a)) (mem_of_superset m fun v' q => (h v' q v p).2 k l)).trans_eq (by simp)
  filter_upwards [m, ae_above _ w] with v p o ι κ _ _ a k
  refine ⟨mean p k, fun whole ε pos => ?_⟩
  obtain ⟨C, n, e, -⟩ := (h v p v p).1 k
  obtain ⟨c, n, zero⟩ := exists_constant n e (((powers o.1).r_at_zero a).ge.trans whole)
  replace k : (KF F).HasMap (a - c) := k.sub (constants_le_numberField _ n)
  refine ⟨c, n, ?_⟩
  generalize a - c = b at k zero
  obtain ⟨v', q, o', general⟩ := (Eventually.and m ((ae_above _ w).and (ae_placesOver.2 (((numbers none).ae_general .snd b.graph).mono fun _ h _ => h)))).exists
  obtain ⟨D, n, e, e'⟩ := (h v p v' q).1 k
  have lim := (general o'.1).small
  rw [e', ← val_map v' _ n, Spec.rk_eq, ← (val v).rk_eq (D.map _), val_map v _ n, ← e, show val v b.graph = _ from zero, ← relImage_top, ← Lin.Map.image, Lin.Map.image_zero, rk_bot] at lim
  obtain ⟨t, (t0 : 0 < t), l⟩ := (eventually_mem_nhdsWithin.and (lim.eventually_le_const pos)).exists
  exact ⟨_, half_pos t0, (mean q k _ _ (half_lt_self t0)).trans (((powers o'.1).rOn_graph _ t0).ge.trans l)⟩

end PCurvatureTheory.Hull
