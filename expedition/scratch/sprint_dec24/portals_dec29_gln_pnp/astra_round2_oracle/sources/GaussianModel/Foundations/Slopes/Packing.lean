import GaussianModel.Foundations.Slopes.TensorSlopes02
import GaussianModel.Foundations.Slopes.MorphismSlopes
import GaussianModel.Foundations.Sites.Packing

noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {X X' : L.Sub ι} {Y Y' : L.Sub κ} {Ψ : L.Sub (ι ⊕ κ)} {Φ : L.Sub (ι ⊕ Unit)}
  {Q : L.Sub Unit}

namespace Packs
variable (p : Packs Ψ Q) (n : Neutral Ψ)
include p n

theorem neutral_base [Nonempty ι] : Neutral Q := by
  convert Neutral.comap (f := .pull fun _ => ()) (Neutral.map (f := .fst) n)
  rw [p.map_fst]; ext; simp

theorem scales (h : IsSubbundlePair X' X) (l : X ≤ Q.pow ι) : HarderNarasimhanLattice.Scales (hn 0) (hn 0) X' X (pack Ψ) 1 := by
  rw [show pack Ψ = Ψ.relImage from funext fun X => by rw [pack, inf_comm, relImage]]
  exact scales_relImage n h (fun x hx => (p.zero_iff (y := 0) (x := x) (by simpa using hx)).2 rfl ▸ zero_mem X') (p.map_fst ▸ l)

theorem ht_pack_of_le (h : Bdl X) (l : X ≤ Q.pow ι) : ht (pack Ψ X) = ht X := by simpa [p.pack_bot] using (p.scales n (isSubbundlePair_bot h) l).degree_eq

theorem ht_unpack (h : Bdl Y) : ht (unpack Ψ Y) = ht Y := by rw [← p.ht_pack_of_le n (Bdl.unpack n.1 h) (p.unpack_le Y), p.pack_unpack]

theorem alike_unpack (h : IsSubbundlePair Y' Y) : Alike Y' Y (unpack Ψ Y') (unpack Ψ Y) 1 := by
  simpa [p.pack_unpack] using (p.scales n ⟨Bdl.unpack n.1 h.1, Bdl.unpack n.1 h.2, unpack_mono h.3⟩ (p.unpack_le Y)).symm one_ne_zero

variable [Nonempty ι]

theorem ht_pack (h : Bdl X) (i : Indep X Q) : ht (pack Ψ X) = rk Q * ht X := by
  have q := p.neutral_base n
  rw [← p.pack_inf_base, p.ht_pack_of_le n (Bdl.inf h (Bdl.pow q.1)) inf_le_right, ht_inf_pow h q.1, q.2, mul_zero, add_zero]

theorem alike (h : IsSubbundlePair X' X) (i' : Indep X' Q) (i : Indep X Q) : Alike X' X (pack Ψ X') (pack Ψ X) (rk Q) := by
  have k := alike_inf_pow h (p.neutral_base n)
  simpa only [p.pack_inf_base, one_mul] using k.trans (p.scales n k.target inf_le_right).toAlike

theorem step_pack (h : IsSubbundlePair X' X) (i' : Indep X' Q) (i : Indep X Q) (a : ℝ) : step (pack Ψ X') (pack Ψ X) a = pack Ψ (step X' X a) := by
  have q := p.neutral_base n
  simpa only [hn_zero_step_eq_step, step_inf_pow h q a, p.pack_inf_base] using (p.scales n (alike_inf_pow h q).target inf_le_right).step_eq a

end Packs

namespace IsPacking
variable (p : IsPacking Φ) (n : Neutral Φ)
include p n

theorem ht_pack (h : Bdl X) (i : Indep X Φ := by indep) : ht (pack Φ X) = ht X / Nat.card ι := by
  have := p.nonempty
  rw [p.packs.ht_pack n h i.base, p.rk_base, inv_mul_eq_div]

theorem alike (h : IsSubbundlePair X' X) (i' : Indep X' Φ := by indep) (i : Indep X Φ := by indep) : Alike X' X (pack Φ X') (pack Φ X) (Nat.card ι)⁻¹ :=
  have := p.nonempty; p.rk_base ▸ p.packs.alike n h i'.base i.base

theorem h0_pack (h : IsSubbundlePair X' X) (w : ℝ) (i' : Indep X' Φ := by indep) (i : Indep X Φ := by indep) :
    h0 (pack Φ X') (pack Φ X) w = h0 X' X w / Nat.card ι := by rw [(p.alike n h).h0_eq, inv_mul_eq_div]

theorem step_pack (h : IsSubbundlePair X' X) (a : ℝ) (i' : Indep X' Φ := by indep) (i : Indep X Φ := by indep) :
    step (pack Φ X') (pack Φ X) a = pack Φ (step X' X a) := have := p.nonempty; p.packs.step_pack n h i'.base i.base a

variable [Nonempty κ] {X X' : L.Sub (κ × ι)}

theorem ht_packAlong (h : Bdl X) (i : Indep X Φ := by indep) : ht (pack (packAlong κ Φ) X) = ht X / Nat.card ι := by
  have := p.nonempty
  rw [(p.along κ).ht_pack (Neutral.packAlong n) h i.base, p.rk_base, inv_mul_eq_div]

theorem alike_along (h : IsSubbundlePair X' X) (i' : Indep X' Φ := by indep) (i : Indep X Φ := by indep) :
    Alike X' X (pack (packAlong κ Φ) X') (pack (packAlong κ Φ) X) (Nat.card ι)⁻¹ :=
  have := p.nonempty; p.rk_base ▸ (p.along κ).alike (Neutral.packAlong n) h i'.base i.base

end IsPacking
end GaussianFoundations
