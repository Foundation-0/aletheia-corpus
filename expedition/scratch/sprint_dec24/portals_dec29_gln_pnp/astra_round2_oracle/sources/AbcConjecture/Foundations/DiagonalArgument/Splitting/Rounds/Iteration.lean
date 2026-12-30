module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.Rounds.SideConditions

@[expose] public section

namespace AbcFoundations.Diagonal.Splitting
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D : Type} [Fintype D] {hyp : FilteredAlphabet → UseSizes → ℕ → Prop}

structure RoundConst (c q C : ℕ) : Prop where
  reset : 2 * c + 412 ≤ q
  eq : C = 2 * 2 ^ q + c * (c + 8)

namespace RoundConst
variable {c q C : ℕ} (h : RoundConst c q C)
include h

lemma pow_le : 2 * 2 ^ q ≤ C := h.eq ▸ Nat.le_add_right _ _
lemma mul_add_eight_le_for_budget : c * (c + 8) ≤ C := h.eq ▸ Nat.le_add_left _ _
lemma reset_le : q ≤ C := by
  have := Nat.lt_two_pow_self (n := q)
  have := h.pow_le
  omega
lemma add_le : c + 8 ≤ C := by
  have := h.reset
  have := h.reset_le
  omega
lemma pow_pos (I : ℕ) : 0 < C ^ I := Nat.pow_pos (lt_of_lt_of_le (by omega) h.add_le)

lemma load_le (K : ℕ) : c * (K + 1) + 2 ≤ C * (K + 2) := by nlinarith [h.add_le]

lemma count_le (B : ℕ) : c * ((c + 8) * B) ≤ C * B := by
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ h.mul_add_eight_le_for_budget

lemma up_le {z : ℕ} [Fact (2 ≤ z)] (Γ : Ctx (Fin z) z) : (Γ.up q).S + z ^ C ≤ C * (Γ.S + z ^ C) := by
  have hz : z ^ q ≤ z ^ C := base_pow_le_pow_of_le h.reset_le
  have hq : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  calc (Γ.up q).S + z ^ C = 2 ^ q * (Γ.S + z ^ q) + 1 * (0 + z ^ C) := by simp [Ctx.up, Ctx.sz]
    _ ≤ 2 ^ q * (Γ.S + z ^ C) + 2 ^ q * (Γ.S + z ^ C) := by gcongr; exact Nat.zero_le _
    _ = 2 * 2 ^ q * (Γ.S + z ^ C) := by ring
    _ ≤ C * (Γ.S + z ^ C) := Nat.mul_le_mul_right _ h.pow_le

lemma sz_le {z : ℕ} [Fact (2 ≤ z)] (Γ : Ctx (Fin z) z) : Γ.sz c ≤ C * (Γ.S + z ^ C) := by
  have hq : c ≤ q := by have := h.reset; omega
  exact (szl hq).trans ((Nat.le_add_right _ _).trans (h.up_le Γ))

end RoundConst

structure RoundSide (𝒜 : SplittingSetting) (C e I nR K nY s B : ℕ) (x : ℝ) : Prop where
  epochs_le : 𝒜.k + e * I ≤ 𝒜.km
  load : C ^ I * (K + 2) ≤ 𝒜.z
  orbits : C ^ I * nY < 2 ^ s
  nodes : x ≤ B
  index : nR + C * I * B * 𝒜.z ≤ 𝒜.nb
  size : C ^ (I + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) ≤ 𝒜.nb
  heavy : (C * 2 ^ I * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ x

namespace RoundSide
variable {𝒜 : SplittingSetting} {c q C e I nR K nY s B : ℕ} {x : ℝ} (hc : RoundConst c q C)
  (sd : RoundSide 𝒜 C e (I + 1) nR K nY s B x)
include hc sd

omit sd in
lemma index_step (z : ℕ) : nR + c * ((c + 8) * B) * z + C * I * B * z ≤ nR + C * (I + 1) * B * z :=
  calc nR + c * ((c + 8) * B) * z + C * I * B * z ≤ nR + C * B * z + C * I * B * z := by
        have := hc.count_le B
        gcongr nR + ?_ * z + _
    _ = nR + C * (I + 1) * B * z := by ring

omit sd in
lemma orbits_step : C ^ I * (c * nY) ≤ C ^ (I + 1) * nY := by
  rw [pow_succ, mul_assoc]
  gcongr
  exact (Nat.le_add_right _ _).trans hc.add_le

lemma load_step : C ^ I * (c * (K + 1) + 2) ≤ 𝒜.z := by
  refine le_trans ?_ sd.load
  rw [pow_succ, mul_assoc]
  exact Nat.mul_le_mul_left _ (hc.load_le K)

lemma move (s' : ℕ) : MvSide 𝒜 c nR K nY (s + s') ((c + 8) * B) x where
  load := by
    have := Nat.le_mul_of_pos_left (c * (K + 1) + 2) (hc.pow_pos I)
    have := sd.load_step hc
    omega
  orbits := ((Nat.le_mul_of_pos_left _ (hc.pow_pos I)).trans (orbits_step hc)).trans_lt
    (sd.orbits.trans_le (p2 (Nat.le_add_right _ _)))
  nodes := sd.nodes.trans (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ (by omega)))
  index := (Nat.le_add_right _ _).trans ((index_step hc _).trans sd.index)
  size :=
    calc c * ((c + 8) * B) * 𝒜.Γ.sz c ≤ C * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
          Nat.mul_le_mul (hc.count_le B) (hc.sz_le _)
      _ = C ^ 2 * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by
          gcongr
          exacts [le_trans (by omega) hc.add_le, by omega]
      _ ≤ 𝒜.nb := sd.size
  heavy := by
    refine le_trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ ?_)) sd.heavy
    exact ((Nat.le_add_right _ _).trans hc.add_le).trans (Nat.le_mul_of_pos_right _ (by positivity))

lemma step : RoundSide ((𝒜.next e).up q) C e I (nR + c * ((c + 8) * B) * 𝒜.z) (c * (K + 1)) (c * nY) s B (x / 2) where
  epochs_le := by simpa only [mul_add_one, add_assoc, add_comm e] using sd.epochs_le
  load := load_step (𝒜 := 𝒜) hc sd
  orbits := (orbits_step hc).trans_lt sd.orbits
  nodes := by
    have hx : 0 ≤ x := (Nat.cast_nonneg _).trans sd.heavy
    linarith [sd.nodes]
  index := (index_step hc _).trans sd.index
  size :=
    calc C ^ (I + 1) * B * ((𝒜.Γ.up q).S + 𝒜.z ^ C) ≤ C ^ (I + 1) * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
          Nat.mul_le_mul_left _ (hc.up_le _)
      _ = C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ 𝒜.nb := sd.size
  heavy := by
    have heavy := sd.heavy
    push_cast at heavy ⊢
    rw [pow_succ] at heavy
    linarith

end RoundSide

private lemma potential_halving_le {c : ℕ} {l x : ℝ} (hl : l ≤ 1 / 8) :
    l * ((c + 8) * x) ^ 2 + c * x ^ 2 ≤ ((c + 8) * (x / 2)) ^ 2 := by
  have hc : (0 : ℝ) ≤ c := c.cast_nonneg
  calc l * ((c + 8) * x) ^ 2 + c * x ^ 2 ≤ 1 / 8 * ((c + 8) * x) ^ 2 + 1 / 8 * (c + 8) ^ 2 * x ^ 2 := by
        gcongr
        nlinarith [sq_nonneg (c : ℝ)]
    _ = ((c + 8) * (x / 2)) ^ 2 := by ring

lemma MvStep.round {c q C e f I : ℕ} {l w : ℝ} (h : MvStep hyp D D e l w 0 c f) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2)
    (hc : RoundConst c q C) {𝒜 : SplittingSetting} {nR N K nY s s' B : ℕ} {x : ℝ} (ok : 𝒜.IsAdmissibleSplittingSetting) (hy : 𝒜.Hyp hyp)
    (sd : RoundSide 𝒜 C e (I + 1) nR K nY s B x) (H : PS 𝒜 0 D nR N K nY (s + s' + f) x (((c + 8) * x) ^ 2)) :
    PS ((𝒜.next e).up q) 0 D (nR + c * ((c + 8) * B) * 𝒜.z) (N + c * ((c + 8) * B)) (c * (K + 1)) (c * nY) (s + s')
      (x / 2) (((c + 8) * (x / 2)) ^ 2) := by
  have hx := H.nodes_nonneg
  have epochs_le : 𝒜.k + e ≤ 𝒜.km := le_trans (by rw [mul_add_one]; omega) sd.epochs_le
  have budget : ((c + 8) * x) ^ 2 ≤ ((c + 8) * B : ℕ) ^ 2 := by
    push_cast
    gcongr
    exact sd.nodes
  have moved := h 𝒜 nR N K nY (s + s') ((c + 8) * B) x _ ok hy epochs_le (sd.move hc s') budget H
  exact (moved.up (sd.move hc s').load hc.reset).mono le_rfl le_rfl le_rfl le_rfl le_rfl (by nlinarith) (potential_halving_le hl)

lemma MvStep.rounds {c q C e f : ℕ} {l w : ℝ} (h : MvStep hyp D D e l w 0 c f) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2)
    (hc : RoundConst c q C) (I : ℕ) : ∀ (𝒜 : SplittingSetting) (nR N K nY s B k' : ℕ) (x : ℝ), 𝒜.IsAdmissibleSplittingSetting → 𝒜.Hyp hyp →
    k' = 𝒜.k + e * I → RoundSide 𝒜 C e I nR K nY s B x → PS 𝒜 0 D nR N K nY (s + f * I) x (((c + 8) * x) ^ 2) →
    ∃ Γ : Ctx (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C ^ I * (𝒜.Γ.S + 𝒜.z ^ C) ∧
      PS { 𝒜 with k := k', Γ := Γ } 0 D (nR + C * I * B * 𝒜.z) (N + C * I * B) (𝒜.z - 1) (C ^ I * nY) s
        (x / 2 ^ I) (((c + 8) * x / 2 ^ I) ^ 2) := by
  induction I with
  | zero =>
    rintro 𝒜 nR N K nY s B _ x _ _ rfl sd H
    have load := sd.load
    rw [pow_zero, one_mul] at load
    exact ⟨𝒜.Γ, by simp, H.mono le_rfl (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by omega) (by simp) (by simp)
      (by simp)⟩
  | succ I ih =>
    intro 𝒜 nR N K nY s B k' x ok hy hk sd H
    obtain ⟨Γ, hΓ, H'⟩ := ih ((𝒜.next e).up q) _ _ _ _ s B k' (x / 2) ok hy
      (by simp only [hk, mul_add_one, add_assoc, add_comm e]) (sd.step hc)
      (h.round hl hw hc ok hy sd (by rwa [add_assoc]))
    refine ⟨Γ, hΓ.trans ?_, H'.mono le_rfl (RoundSide.index_step hc _) ?_ le_rfl (RoundSide.orbits_step hc)
      (le_of_eq (by ring)) (le_of_eq (by ring))⟩
    · rw [pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ (hc.up_le _)
    · simpa only [mul_one] using RoundSide.index_step (nR := N) (I := I) (B := B) hc 1

lemma MvStep.spl {c e f : ℕ} {l w : ℝ} (h : MvStep hyp D D e l w 0 c f) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2) :
    ∃ C, Spl hyp D C f e := by
  obtain ⟨C, hc⟩ : ∃ C, RoundConst c (2 * c + 412) C := ⟨_, le_rfl, rfl⟩
  refine ⟨C, fun I 𝒜 nR N K nY s B ok hy epochs_le load orbits index size heavy H => ?_⟩
  have start : (B : ℝ) ^ 2 ≤ ((c + 8) * B) ^ 2 := by
    gcongr
    exact le_mul_of_one_le_left B.cast_nonneg (by linarith [c.cast_nonneg (α := ℝ)])
  obtain ⟨Γ, hΓ, H'⟩ := h.rounds hl hw hc I 𝒜 nR N K nY s B _ B ok hy rfl
    ⟨epochs_le, load, orbits, le_rfl, index, size, Nat.cast_le.2 heavy⟩
    (H.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl start)
  refine ⟨Γ, hΓ, H'.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl ?_⟩
  gcongr
  exact_mod_cast hc.add_le

end
end AbcFoundations.Diagonal.Splitting
