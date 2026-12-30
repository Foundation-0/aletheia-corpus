module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.Normalization

@[expose] public section

namespace AbcFoundations.Diagonal.Splitting
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D D' D'' : Type} [Fintype D] [Fintype D'] [Fintype D''] {hyp : FilteredAlphabet → UseSizes → ℕ → Prop}

lemma PS.mono {𝒜 c nR N K nY s nX Φ c' nR' N' K' nY' nX' Φ'} (h : PS 𝒜 c D nR N K nY s nX Φ) (hc : c ≤ c')
    (hR : nR ≤ nR') (hN : N ≤ N') (hK : K ≤ K') (hY : nY ≤ nY') (hX : nX ≤ nX') (hΦ : Φ ≤ Φ') :
    PS 𝒜 c' D nR' N' K' nY' s nX' Φ' := by
  obtain ⟨X, _, _, π, Ψ, cardX, ⟨Y, _, e, cardY, comm⟩, state, pot⟩ := h
  exact ⟨X, _, ‹_›, π, Ψ, cardX.trans hX, ⟨Y, _, e, cardY.trans hY, comm⟩, state.mono hc hR hN hK le_rfl,
    pot.trans hΦ⟩

lemma PS.nodes_nonneg {𝒜 c nR N K nY s nX Φ} (h : PS 𝒜 c D nR N K nY s nX Φ) : 0 ≤ nX := by
  obtain ⟨X, _, _, _, _, cardX, _⟩ := h
  exact le_trans (Nat.cast_nonneg _) cardX

lemma PS.up {𝒜 c q nR N K nY s nX Φ} (h : PS 𝒜 c D nR N K nY s nX Φ) (hK : K < 𝒜.z) (hq : 2 * c + 412 ≤ q) :
    PS (𝒜.up q) 0 D nR N K nY s nX Φ := by
  obtain ⟨X, _, _, π, Ψ, cardX, sym, state, pot⟩ := h
  exact ⟨X, _, ‹_›, π, Ψ, cardX, sym, state.up hK hq, pot⟩

lemma SplittingSetting.next_next (𝒜 : SplittingSetting) (e e' : ℕ) : (𝒜.next e).next e' = 𝒜.next (e + e') := by
  simp only [SplittingSetting.next, Nat.add_assoc]

structure MvSide (𝒜 : SplittingSetting) (c nR K nY s B : ℕ) (nX : ℝ) : Prop where
  load : c * (K + 1) < 𝒜.z
  orbits : c * nY < 2 ^ s
  nodes : nX ≤ B
  index : nR + c * B * 𝒜.z ≤ 𝒜.nb
  size : c * B * 𝒜.Γ.sz c ≤ 𝒜.nb
  heavy : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ nX

def MvStep (hyp : FilteredAlphabet → UseSizes → ℕ → Prop) (D D' : Type) [Fintype D] [Fintype D'] (e : ℕ) (l w : ℝ)
    (c c' f : ℕ) : Prop :=
  ∀ (𝒜 : SplittingSetting) nR N K nY s (B : ℕ) (nX Φ : ℝ), 𝒜.IsAdmissibleSplittingSetting → 𝒜.Hyp hyp → 𝒜.k + e ≤ 𝒜.km →
    MvSide 𝒜 c' nR K nY s B nX → Φ ≤ B ^ 2 → PS 𝒜 c D nR N K nY (s + f) nX Φ →
    PS (𝒜.next e) c' D' (nR + c' * B * 𝒜.z) (N + c' * B) (c' * (K + 1)) (c' * nY) s (w * nX) (l * Φ + c' * nX ^ 2)

lemma mv_iff {e l w} : IsSplittingMove hyp D D' e l w ↔ ∀ c, ∃ c' f, MvStep hyp D D' e l w c c' f := by
  refine forall_congr' fun c => exists_congr fun c' => exists_congr fun f => ⟨fun h => ?_, fun h => ?_⟩
  · intro 𝒜 nR N K nY s B nX Φ ok hy hk sd hΦ
    exact h 𝒜 nR N K nY s B nX Φ ok hy hk sd.load sd.orbits sd.nodes hΦ sd.index sd.size sd.heavy
  · intro 𝒜 nR N K nY s B nX Φ ok hy hk h1 h2 h3 hΦ h4 h5 h6
    exact h 𝒜 nR N K nY s B nX Φ ok hy hk ⟨h1, h2, h3, h4, h5, h6⟩ hΦ

namespace MvSide
variable {𝒜 : SplittingSetting} {t c nR K nY s s' B : ℕ} {nX : ℝ}

lemma load_of_le (h : MvSide 𝒜 t nR K nY s B nX) (hc : c ≤ t) : c * (K + 1) < 𝒜.z :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.load

lemma orbits_of_le (h : MvSide 𝒜 t nR K nY s B nX) (hc : c ≤ t) : c * nY < 2 ^ s :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.orbits

lemma index_le (h : MvSide 𝒜 t nR K nY s B nX) : nR ≤ 𝒜.nb := (Nat.le_add_right _ _).trans h.index

lemma size_of_le (h : MvSide 𝒜 t nR K nY s B nX) {n : ℕ} (hn : n ≤ t * B) (hc : c ≤ t) :
    n * 𝒜.Γ.sz c ≤ 𝒜.nb := (Nat.mul_le_mul hn (szl hc)).trans h.size

lemma mul_le_of_mvSide (h : MvSide 𝒜 t nR K nY s B nX) (hc : c ≤ t) : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ nX :=
  (Nat.cast_le.2 (Nat.mul_le_mul_right _ hc)).trans h.heavy

lemma heavy_bound_le_card_nodes (h : MvSide 𝒜 t nR K nY s B nX) (ht : 1 ≤ t) : (𝒜.z * 𝒜.σ₁ : ℝ) ≤ nX := by
  simpa using h.mul_le_of_mvSide ht

lemma mono (h : MvSide 𝒜 t nR K nY s B nX) (hc : c ≤ t) (hs : s ≤ s') : MvSide 𝒜 c nR K nY s' B nX where
  load := h.load_of_le hc
  orbits := (h.orbits_of_le hc).trans_le (p2 hs)
  nodes := h.nodes
  index := le_trans (by gcongr) h.index
  size := h.size_of_le (by gcongr) hc
  heavy := h.mul_le_of_mvSide hc

end MvSide

structure CompConst (l l' w : ℝ) (a b m t : ℕ) : Prop where
  one_le : 1 ≤ m
  addLeBoundBudget : l + a ≤ m
  gain : l' ≤ m
  load : a * b + b ≤ t
  count : a + b * m ≤ t
  pot : a * m + b ≤ t
  heavy : b ≤ w * t

lemma exists_compConst {l l' w : ℝ} (hl : 0 ≤ l) (hl' : 0 ≤ l') (hw : 0 < w) (a b : ℕ) :
    ∃ m t, CompConst l l' w a b m t := by
  obtain ⟨m, hm⟩ := exists_nat_ge (l' + l + a + 1)
  obtain ⟨u, hu⟩ := exists_nat_ge (b / w)
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  refine ⟨m, (a * b + b) + (a + b * m) + (a * m + b) + u, ?_, by linarith, by linarith, by omega, by omega,
    by omega, ?_⟩
  · exact_mod_cast (by linarith : (1 : ℝ) ≤ m)
  · rw [div_le_iff₀' hw] at hu
    refine hu.trans (mul_le_mul_of_nonneg_left ?_ hw.le)
    exact_mod_cast Nat.le_add_left _ _

namespace CompConst
variable {l l' w : ℝ} {a b m t : ℕ} (h : CompConst l l' w a b m t)
include h

lemma load_le (K : ℕ) : b * (a * (K + 1) + 1) ≤ t * (K + 1) :=
  le_trans (by nlinarith) (Nat.mul_le_mul_right _ h.load)

lemma orbits_le (nY : ℕ) : b * (a * nY) ≤ t * nY := by
  rw [← mul_assoc, mul_comm b]
  exact Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans h.load)

lemma count_le (B : ℕ) : a * B + b * (m * B) ≤ t * B := by
  rw [← mul_assoc, ← add_mul]
  exact Nat.mul_le_mul_right _ h.count

lemma index_le (nR B z : ℕ) : nR + a * B * z + b * (m * B) * z ≤ nR + t * B * z := by
  rw [add_assoc, ← add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (h.count_le B)) _

lemma side {𝒜 : SplittingSetting} {nR K nY s B : ℕ} {nX : ℝ} (sd : MvSide 𝒜 t nR K nY s B nX) (e : ℕ) (hw0 : 0 ≤ w)
    (hw : w ≤ 1) (hX : 0 ≤ nX) :
    MvSide (𝒜.next e) b (nR + a * B * 𝒜.z) (a * (K + 1)) (a * nY) s (m * B) (w * nX) where
  load := (h.load_le K).trans_lt sd.load
  orbits := (h.orbits_le nY).trans_lt sd.orbits
  nodes := ((mul_le_of_le_one_left hX hw).trans sd.nodes).trans
    (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ h.one_le))
  index := (h.index_le nR B 𝒜.z).trans sd.index
  size := sd.size_of_le ((Nat.le_add_left _ _).trans (h.count_le B)) ((Nat.le_add_left _ _).trans h.load)
  heavy := by
    have heavy := sd.heavy
    push_cast at heavy ⊢
    calc (b : ℝ) * (𝒜.z * 𝒜.σ₁) ≤ w * t * (𝒜.z * 𝒜.σ₁) := mul_le_mul_of_nonneg_right h.heavy (by positivity)
      _ = w * (t * (𝒜.z * 𝒜.σ₁)) := mul_assoc ..
      _ ≤ w * nX := mul_le_mul_of_nonneg_left heavy hw0

lemma budget_potential_le_sq {B : ℕ} {nX Φ : ℝ} (hl : 0 ≤ l) (hX0 : 0 ≤ nX) (hX : nX ≤ B) (hΦ : Φ ≤ B ^ 2) :
    l * Φ + a * nX ^ 2 ≤ (m * B : ℕ) ^ 2 := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h.one_le
  calc l * Φ + a * nX ^ 2 ≤ l * B ^ 2 + a * B ^ 2 := by gcongr
    _ = (l + a) * B ^ 2 := by ring
    _ ≤ m ^ 2 * B ^ 2 := by gcongr; exact h.addLeBoundBudget.trans (le_self_pow₀ hm two_ne_zero)
    _ = (m * B : ℕ) ^ 2 := by push_cast; ring

lemma potential_comp_le {nX Φ : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1) (hX : 0 ≤ nX) :
    l' * (l * Φ + a * nX ^ 2) + b * (w * nX) ^ 2 ≤ l' * l * Φ + t * nX ^ 2 := by
  have hwX : w * nX ≤ nX := mul_le_of_le_one_left hX hw
  have ht : (a * m + b : ℝ) ≤ t := by exact_mod_cast h.pot
  calc l' * (l * Φ + a * nX ^ 2) + b * (w * nX) ^ 2 = l' * l * Φ + (a * l' * nX ^ 2 + b * (w * nX) ^ 2) := by ring
    _ ≤ l' * l * Φ + (a * m * nX ^ 2 + b * nX ^ 2) := by gcongr; exact h.gain
    _ = l' * l * Φ + (a * m + b) * nX ^ 2 := by ring
    _ ≤ l' * l * Φ + t * nX ^ 2 := by gcongr

end CompConst

lemma MvStep.refl (c : ℕ) : MvStep hyp D D 0 1 1 c (c + 1) 0 := by
  intro 𝒜 nR N K nY s B nX Φ _ _ _ _ _ h
  refine h.mono (Nat.le_succ c) (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by nlinarith) (by nlinarith)
    (one_mul _).ge ?_
  rw [one_mul]
  exact le_add_of_nonneg_right (by positivity)

lemma MvStep.trans {e e' c a b m t f g : ℕ} {l l' w w' : ℝ} (h : MvStep hyp D D' e l w c a f)
    (h' : MvStep hyp D' D'' e' l' w' a b g) (hc : CompConst l l' w a b m t) (hl : 0 ≤ l) (hw0 : 0 ≤ w)
    (hw : w ≤ 1) : MvStep hyp D D'' (e + e') (l' * l) (w' * w) c t (g + f) := by
  intro 𝒜 nR N K nY s B nX Φ ok hy hk sd hΦ H
  have hX := H.nodes_nonneg
  have hat : a ≤ t := (Nat.le_add_right _ _).trans hc.count
  have first := h 𝒜 nR N K nY (s + g) B nX Φ ok hy (by omega) (sd.mono hat (Nat.le_add_right _ _)) hΦ
    (add_assoc s g f ▸ H)
  have second := h' (𝒜.next e) _ _ _ _ s (m * B) _ _ ok hy (by simpa only [add_assoc] using hk)
    (hc.side sd e hw0 hw hX) (hc.budget_potential_le_sq hl hX sd.nodes hΦ) first
  rw [SplittingSetting.next_next] at second
  exact second.mono ((Nat.le_add_left _ _).trans hc.load) (hc.index_le ..)
    ((add_assoc ..).trans_le (Nat.add_le_add_left (hc.count_le B) _)) (hc.load_le K) (hc.orbits_le nY)
    (mul_assoc ..).ge (hc.potential_comp_le hw0 hw hX)

end
end AbcFoundations.Diagonal.Splitting
