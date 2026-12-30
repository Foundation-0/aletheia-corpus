module

public import AbcConjecture.Foundations.Tiling.LevelZeroRankParty
public import AbcConjecture.Foundations.Tiling.OneSidedTile
import AbcConjecture.Foundations.Preliminaries.Ends.Flip
import AbcConjecture.Foundations.Tiling.TileCover.BreakPoints
import AbcConjecture.Foundations.Tiling.TilePencil.IndicatorSums

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.TilePencil

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : Sys Bit ρ κ) (I : Finset Bit) (E : Finset ℝ) (j : ℕ) (L : ℝ)

def tileWeightedTensor : WeightedPlacedTensor where
  V := TileParty E
  X _ := TLetter ρ κ I j
  T := tile s I E j
  y := tilePlace E j L
  wt := tileWt s I E j
  w0 := -(L * Lam I j)

def sysPencil (E : κ → Finset ℝ) : WeightedPlacedTensor :=
  pencil L (fun _ : ρ => End.plain (Words I j)) (fun i => (partyEndAtLevels I j (s.x i) (E i)).up (s.β i)) (s.v.map (↑))

private theorem basis_tile : Basis (tileWeightedTensor s I E j L) (fun p : ρ × κ × Words I j =>
    tileLetters s I E j p.1 p.2.1 p.2.2) fun p => (s.v p.1 p.2.1 : ℚ) := fun z => by
  simp only [tileWeightedTensor, tile, Fintype.sum_prod_type, ite_eq_chi_mul]

private theorem tot_tile (r i ω) :
    (tileWeightedTensor s I E j L).tot (tileLetters s I E j r i ω) = s.β i - latWt (s.x i) I j - L * Lam I j := by
  refine congrArg (· + -(L * Lam I j)) (Fintype.sum_eq_single (α := TileParty E) (.inl false) ?_)
  rintro ((_ | _) | e) h
  exacts [absurd rfl h, rfl, rfl]

private def pencilTermLetters (p : ρ × κ × Words I j) : ∀ v, (sysPencil s I j L fun _ => E).X v :=
  Sum.rec (End.emb (fun _ : ρ => End.plain (Words I j)) p.1 fun _ => p.2.2)
    (End.emb (fun i => (partyEndAtLevels I j (s.x i) E).up (s.β i)) p.2.1 (Option.rec p.2.2 fun e => p.2.2.lab (s.x p.2.1 e)))

variable {s I E j L} in
private theorem pencilTermLetters_row (r i ω) : pencilTermLetters s I E j L (r, i, ω) (.inl (some ⟨r, ()⟩)) = some ω :=
  End.emb_self (a := fun _ : ρ => End.plain (Words I j)) (fun _ => ω) ()

variable {s I E j L} in
private theorem pencilTermLetters_word (r i ω) : pencilTermLetters s I E j L (r, i, ω) (.inr (some ⟨i, none⟩)) = some ω :=
  End.emb_self (a := fun i => (partyEndAtLevels I j (s.x i) E).up (s.β i)) _ none

variable {s I E j L} in
private theorem pencilTermLetters_label (r i ω) (e : E) :
    pencilTermLetters s I E j L (r, i, ω) (.inr (some ⟨i, some e⟩)) = some (ω.lab (s.x i e)) :=
  End.emb_self (a := fun i => (partyEndAtLevels I j (s.x i) E).up (s.β i)) _ (some e)

variable {s I E j L} in
private theorem pencilTermLetters_blank (r ω) {i c} (h : c ≠ i) (l) :
    pencilTermLetters s I E j L (r, i, ω) (.inr (some ⟨c, l⟩)) = none :=
  End.emb_ne (a := fun i => (partyEndAtLevels I j (s.x i) E).up (s.β i)) _ h l

private theorem T_eq_chi {A : Type} {e : End A} {ψ} (h : TileCover.Det e ψ) (ω x) : e.T ω x = chi (x = ψ ω) := by
  by_cases hx : x = ψ ω
  · rw [chi_pos hx, hx, h.one]
  · rw [chi_neg hx, h.zero ω x hx]

private theorem basis_sysPencil :
    Basis (sysPencil s I j L fun _ => E) (pencilTermLetters s I E j L) fun p => (s.v p.1 p.2.1 : ℚ) :=
  basis_pencil L (fun _ => T_eq_chi (TileCover.Det.plain _))
    (fun i => T_eq_chi ((TileCover.det_partyEndAtLevels I j (s.x i) E).up (s.β i))) _

private theorem tot_sysPencil (p) : (sysPencil s I j L fun _ => E).tot (pencilTermLetters s I E j L p) =
    s.β p.2.1 - latWt (s.x p.2.1) I j - L * Lam I j := by
  refine (tot_pencil ..).trans (congrArg (· - L * Lam I j) ?_)
  refine (congrArg₂ (· + ·) (End.tot_emb _) (End.tot_emb _)).trans ?_
  simp [End.tot, End.plain, End.up, partyEndAtLevels, sub_eq_neg_add]

private theorem sysPencil_img : (sysPencil s I j L fun _ => E).Img (tileWeightedTensor s I E j L) := by
  refine (basis_sysPencil s I E j L).img (basis_tile s I E j L) ?_ fun p =>
    ((tot_sysPencil ..).trans (tot_tile ..).symm).le
  rintro v ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  rcases v with l | l
  · have ht := Prod.mk.inj (h (.inl true) (by rcases l with _ | l <;> exact (zero_add _).symm))
    obtain rfl := Sum.inr.inj ht.1
    obtain rfl := Words.label_bot_injective ht.2
    rfl
  have source (hl : (sysPencil s I j L fun _ => E).y (.inr l) = 0) :
      pencilTermLetters s I E j L (r, i, ω) (.inr l) = pencilTermLetters s I E j L (r', i', ω') (.inr l) := by
    have ho := Prod.mk.inj (h (.inl false) hl.symm)
    obtain rfl := Sum.inl.inj ho.1
    obtain rfl := Words.label_bot_injective ho.2
    rfl
  rcases l with _ | ⟨c, _ | e⟩
  · exact source rfl
  · exact source rfl
  · have he := Prod.mk.inj (h (.inr e) rfl)
    obtain rfl : i = i' := Sum.inl.inj he.1
    by_cases hc : c = i
    · subst hc
      exact (pencilTermLetters_label ..).trans ((congrArg some he.2).trans (pencilTermLetters_label ..).symm)
    · exact (pencilTermLetters_blank _ _ hc _).trans (pencilTermLetters_blank _ _ hc _).symm

private theorem tile_img : (tileWeightedTensor s I E j L).Img ((sysPencil s I j L fun _ => E).addLabelLegs (M := κ) (.inr none) id
    fun e : E => !₂[e * wd j, 0]) := by
  refine (basis_tile s I E j L).img ((basis_sysPencil s I E j L).basis_addLabelLegs _ _ _) ?_ fun p =>
    ((tot_tile ..).trans ((WeightedPlacedTensor.tot_addLabelLegs ..).trans (tot_sysPencil ..)).symm).le
  rintro ((_ | _) | e) ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  · obtain rfl : i = i' := h (.inl (.inr none)) rfl
    obtain rfl : ω = ω' := Option.some.inj
      ((pencilTermLetters_word ..).symm.trans ((h (.inl (.inr (some ⟨i, none⟩))) rfl).trans (pencilTermLetters_word ..)))
    rfl
  · obtain rfl : r = r' := h (.inl (.inl none)) (zero_add _)
    obtain rfl : ω = ω' := Option.some.inj
      ((pencilTermLetters_row ..).symm.trans ((h (.inl (.inl (some ⟨r, ()⟩))) (zero_add _)).trans (pencilTermLetters_row ..)))
    rfl
  · obtain rfl : i = i' := h (.inr e) rfl
    exact congrArg (Prod.mk (Sum.inl i)) (Option.some.inj
      ((pencilTermLetters_label ..).symm.trans ((h (.inl (.inr (some ⟨i, some e⟩))) rfl).trans (pencilTermLetters_label ..))))

variable {s E L} (F : Flat) (hL : 0 < L)
include hL

theorem ex_sysPencil_le (hE : ∀ i, BreaksIn (s.x i) E) :
    (sysPencil s I j L fun i => breakPoints (s.x i)).ex F L ≤ (tileWeightedTensor s I E j L).ex F L :=
  ((pencil_img (fun _ => End.Img.refl _) (fun i => (partyEndAtLevels_img (breakPoints_subset (hE i))).up le_rfl) _).trans
    (sysPencil_img s I E j L)).ex_le F hL

theorem ex_tile_le (hx : ∀ i, (s.x i).Plus) (hE : ∀ e ∈ E, 0 < e) {R : ℝ} (h0 : 0 ≤ R) (hR : ∀ e ∈ E, e * wd j ≤ R) :
    (tileWeightedTensor s I E j L).ex F L ≤ (sysPencil s I j L fun i => breakPoints (s.x i)).ex F L *
      Real.exp (R * (7 * (Real.log (Fintype.card κ) + Real.log (Fintype.card ρ)) +
        Real.pi * Real.log (Fintype.card κ)) / L) := by
  choose e hinactive hhull using fun i => partyEndAtLevels_le (I := I) (hx i) (breaksIn_breakPoints (hx i)) hE hR
  have h₁ := WeightedPlacedTensor.ex_labelTransfer_le_mul_exp_radius F (M := κ) (sysPencil s I j L fun _ => E) (.inr none) id (fun e : E => !₂[e * wd j, 0])
    h0 (fun e => (dist_zero_right _).trans_le ((TileCover.norm_level _).trans_le
      ((abs_of_pos (mul_pos (hE e e.2) (TileCover.wd_pos j))).trans_le (hR e e.2)))) hL
  have h₂ := expValue_pencil_le_of_idle F (s := L) hL h0 (fun _ : ρ => (End.Img.refl (End.plain (Words I j))).idleOf_of_img R)
    (fun i => (hinactive i).up (s.β i)) (s.v.map (↑))
  have h₃ := ex_pencil_hull F (s := L) hL (fun _ : ρ => (End.Img.refl (End.plain (Words I j))).hullOf)
    (fun i => (hhull i).up (s.β i)) (s.v.map (↑))
  refine ((tile_img s I E j L).ex_le F hL).trans (h₁.trans ((mul_le_mul_of_nonneg_right
    (h₂.trans (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le)) (Real.exp_pos _).le).trans_eq ?_))
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem ex_sysPencil_eq (hF : F.Homog) (hx : ∀ i, (s.x i).Plus) :
    (sysPencil s I j L fun i => breakPoints (s.x i)).ex F L =
      (pencil 1 (fun _ : ρ => (partyEnd I j LeveledPartitionParty.zero).up (-0))
        (fun i => (partyEnd I j (partitionRay (s.x i) (1 / L))).up (1 / L * s.β i)) (s.v.map (↑))).ex F 1 := by
  have ht : 0 < 1 / L := one_div_pos.2 hL
  rw [sysPencil, ← ex_pencil_scale F hF ht, one_div_mul_cancel hL.ne']
  simp only [EndAlg.scale_up]
  have up0 (e : End (Words I j)) : e.up (-0) = e := by simp [End.up]
  rw [up0]
  exact WeightedPlacedTensor.ex_eq_of_img F 1
    (pencil_img (fun _ => (End.plain_scale _).1.trans partyEnd_zero.2) (fun i => (partyEnd_pray (hx i) ht.le).2.up le_rfl) _)
    (pencil_img (fun _ => partyEnd_zero.1.trans (End.plain_scale _).2) (fun i => (partyEnd_pray (hx i) ht.le).1.up le_rfl) _)

end AbcFoundations.Tiling.TilePencil
