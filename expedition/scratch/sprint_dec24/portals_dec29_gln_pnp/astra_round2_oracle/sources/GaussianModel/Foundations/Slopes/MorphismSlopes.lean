import GaussianModel.Foundations.Slopes.SubquotientSlopes
import GaussianModel.Foundations.Slopes.Morphism

noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L : Lin} [Ranked L] [Degrees L] {ι κ : Type} [Finite ι] [Finite κ] {X X' : L.Sub ι} {Z Z' : L.Sub κ} {D : ι → L.Div} {E : κ → L.Div}
  {f : L.Map ι κ} {R : L.Sub (ι ⊕ κ)}

protected theorem Lin.Map.Mor.hn (m : f.Mor D E) : HarderNarasimhanLattice.Mor (hn D) (hn E) f.image f.preimage := by
  refine ⟨f.gc, m.bundle_image, fun h h' => Bdl.inf h (m.bundle_preimage₂ h'), fun {X Z} _ _ => ?_, m.fibre⟩
  have := f.rk_exact (X ⊓ f.preimage Z)
  rw [show f.image (X ⊓ f.preimage Z) = f.image X ⊓ Z by ext; aesop, inf_assoc, inf_eq_right.2 (f.preimage_mono bot_le)] at this
  linarith [f.rk_exact X, rk_sup_add_inf (f.image X) Z]

theorem image_step_le [Complete L] (n : Neutral f.graph) (h : IsSubbundlePair X' X) (h' : IsSubbundlePair Z' Z) (l' : f.image X' ≤ Z') (l : f.image X ≤ Z) (a : ℝ) :
    f.image (step X' X a) ≤ step Z' Z a := (Lin.Map.mor_zero_iff.2 n).hn.step h h' l' l a

omit [Ranked L] [Degrees L] in
theorem Lin.Sub.relPreimage_relImage_eq (l : R.comap .inl ≤ X) (l' : X ≤ R.map .fst) : R.relPreimage (R.relImage X) = X := by
  ext x; simp only [mem_relPreimage, mem_relImage]
  refine ⟨fun ⟨y, ⟨z, h, r⟩, r'⟩ => ?_, fun h => (mem_map_fst.1 (l' h)).imp fun y r => ⟨⟨x, h, r⟩, r⟩⟩
  simpa using add_mem (@l (x - z) (by rw [← relPreimage_bot]; simpa using r'.sub r)) h

theorem ht_relImage_eq (n : Neutral R) (h : Bdl X) (l : R.comap .inl ≤ X) (l' : X ≤ R.map .fst) : ht (R.relImage X) = ht X := by
  have := ht_relPreimage_le n.1 (Bdl.relImage n.1 h)
  rw [relPreimage_relImage_eq l l'] at this; linarith [ht_relImage_le n.1 h, n.2]

theorem scales_relImage (n : Neutral R) (h : IsSubbundlePair X' X) (l : R.comap .inl ≤ X') (l' : X ≤ R.map .fst) :
    HarderNarasimhanLattice.Scales (hn 0) (hn 0) X' X R.relImage 1 := by
  refine .of_surjective h zero_le_one (fun Y hY k k' => ⟨Bdl.relImage n.1 hY, by gcongr, by gcongr, ?_⟩) fun Z hZ k k' =>
    ⟨R.relPreimage Z, Bdl.relPreimage n.1 hZ, ?_, ?_, ?_⟩
  · simp [rk_relImage, ht_relImage_eq n, hY, h.1, l, l.trans k, k'.trans l', h.3.trans l']
  · rw [← relPreimage_relImage_eq l (h.3.trans l')]; gcongr
  · rw [← relPreimage_relImage_eq (l.trans h.3) l']; gcongr
  · simpa using relPreimage_relImage_eq (R := R.relSymm) (X := Z)
      (by rw [← relPreimage_bot, relPreimage_relSymm]; exact (relImage_mono le_rfl bot_le).trans k)
      (by rw [← relPreimage_top, relPreimage_relSymm]; exact k'.trans (relImage_mono le_rfl le_top))

theorem alike_relImage (n : Neutral R) (h : IsSubbundlePair X' X) (l : R.comap .inl ≤ X') (l' : X ≤ R.map .fst) :
    Alike X' X (R.relImage X') (R.relImage X) 1 := (scales_relImage n h l l').toAlike

end GaussianFoundations
