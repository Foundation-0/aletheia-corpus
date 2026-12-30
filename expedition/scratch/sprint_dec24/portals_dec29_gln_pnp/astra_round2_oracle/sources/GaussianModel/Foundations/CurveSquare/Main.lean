import GaussianModel.Foundations.CurveSquare.Curve.Factor
import GaussianModel.Foundations.CurveSquare.Regular
import GaussianModel.Foundations.CurveSquare.Energy
import GaussianModel.Foundations.CurveSquare.Convexity.Main
import GaussianModel.Foundations.CurveSquare.WidthIndependence.Main
import GaussianModel.Foundations.CurveSquare.Cancellation.Main
import GaussianModel.Foundations.CurveSquare.Composition.Main

namespace GaussianFoundations
open Lin.Sub Rules
variable {L : Lin} [World L] {ι : Type} [Finite ι] {X : L.Sub ι}

theorem IsPacking.bundle_of_bundle_pack {Φ : L.Sub (ι ⊕ Unit)} (p : IsPacking Φ) (n : Neutral Φ) (i : Indep X Φ) (b : Bdl (pack Φ X)) : Bdl X := by
  rw [← p.pack_left i, ← (p.along ι).pack_inf_base]
  refine Bdl.pack (Bdl.packAlong n.1) ?_
  convert Bdl.left (κ := ι) (Bdl.unpack n.1 b)
  ext; simp [p.packs.unpack_pack, forall_and]; exact fun _ => forall_comm

namespace Curve
variable [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} (c : Curve L Z) [MovingDivisors c] [PurePlaces c] [Graphs c] [GraphHeights c]
  [GraphBoxes c] {A : L.Sub Unit} {ψ : Z → ℝ} {k : ℕ} {w : ℝ}

theorem reg_le_alg : c.Reg ≤ c.Alg := c.square.reg_alg
theorem alg_smoothing (a : c.Alg A) (b w : ℝ) : c.Alg (smoothing b A w) := c.square.alg_smoothing a b w

theorem tr_smoothing (a : c.Alg A) (u : Z) (b w : ℝ) : c.tr u (smoothing b A w) = smoothing (Z.exp u * b) (c.tr u A) (Z.exp u * w) :=
  c.square.tr_smoothing a u b w

theorem bundle_translate_and_height (a : c.Alg X) (b : Bdl X) (u : Z) : Bdl (c.tr u X) ∧ ht (c.tr u X) = Z.exp u * ht X := by
  obtain _ | _ := isEmpty_or_nonempty ι
  · obtain rfl : X = ⊥ := by ext x; simp [Subsingleton.elim x 0]
    simp
  obtain ⟨S, cS, o⟩ := exists_on X
  obtain ⟨Φ, p, const, oΦ⟩ := c.C.ample.exists_packing ι cS
  have n := c.C.neutral const; have aΦ := c.alg_of_const const; have i := On.indep_compl (c.on_tr u o) oΦ
  have h : Bdl (c.tr u _) ∧ ht (c.tr u _) = _ := c.square.ht_tr (c.Alg.pack aΦ a) (Bdl.pack n.1 b) u
  rw [show c.tr u (pack Φ X) = pack Φ (c.tr u X) by
    simp (disch := in_class) only [pack, PHom.map_map, PHom.map_inf, PHom.map_comap, c.tr_const const]] at h
  have b' := p.bundle_of_bundle_pack n i h.1
  rw [p.ht_pack n b, p.ht_pack n b' i, ← mul_div_assoc, div_left_inj' (Nat.cast_ne_zero.2 Nat.card_pos.ne')] at h
  exact ⟨b', h.2⟩

theorem square_fin_iff_subbundle (o : IsOpenProfile ψ) (m : mass ψ < w) (l : w ≤ k) : c.square.Fin ψ ↔ Bdl (c.K k ψ ⊓ c.σ.T k w) := by
  obtain ⟨f, rfl, -⟩ := exists_frame c (k := k) (Nat.cast_pos.1 ((mass_nonneg o.profile).trans_lt (m.trans_le l))) Set.countable_empty
  have n := c.C.neutral f.const
  have e : f.factor.K ψ ⊓ f.factor.T w = _ := (f.packing.packs.pack_inf ..).symm
  exact ⟨fun h => f.packing.bundle_of_bundle_pack n (f.indep (f.off (Class.inf _ (c.on_K ..) (c.σ.on_T ..)))) (e ▸ (f.factor.bundle_kernel_inf_truncation h l).1),
    fun b => f.factor.finite_of_bundle₂ o m l (e ▸ Bdl.pack n.1 b)⟩

theorem ht_K_eq_energy (h : c.square.Fin ψ) (m : mass ψ < w) (l : w ≤ k) : ht (c.K k ψ ⊓ c.σ.T k w) = (w - mass ψ) * comass ψ + c.square.E ψ := by
  obtain ⟨f, rfl, -⟩ := exists_frame c (k := k) (Nat.cast_pos.1 ((mass_nonneg h.profile).trans_lt (m.trans_le l))) Set.countable_empty
  have e : f.factor.K ψ ⊓ f.factor.T w = _ := (f.packing.packs.pack_inf ..).symm
  rw [← f.factor.ht_K_T h m l, e, f.packing.ht_pack (c.C.neutral f.const) ((c.square_fin_iff_subbundle h.1 m l).1 h)
    (f.indep (f.off (Class.inf _ (c.on_K ..) (c.σ.on_T ..)))), Nat.card_fin]
  exact (mul_div_cancel₀ _ f.pos.ne').symm

end Curve
end GaussianFoundations
