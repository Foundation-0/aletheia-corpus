module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.Rounds.SideConditions
public import AbcConjecture.Foundations.DiagonalArgument.Splitting.StarMove

@[expose] public section

namespace AbcFoundations.Diagonal.Splitting
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : FilteredAlphabet → UseSizes → ℕ → Prop} {D Sy X : Type} [Fintype D] [Fintype Sy] [Fintype X]

lemma card_Lb : card (StarLabel D Sy) = 2 * (card D * card D) + card Sy := by simp

lemma card_starKinds : card (StarMoveEdgeKind₂ D Sy) + card (Gd D Sy) = 640 * card (D × StarLabel D Sy × StarLabel D Sy) ∧
    card (Gd D Sy) ≤ card (StarMoveEdgeKind₂ D Sy) := by
  have kinds : card (StarMoveIndex D Sy) + (card (Gd D Sy) + card (Gd D Sy)) = card (D × StarLabel D Sy × StarLabel D Sy) := by
    rw [← Fintype.card_of_bijective (kinds_bij (D := D) (Sy := Sy)), Fintype.card_sum, Fintype.card_sum]
  have sum : card (StarMoveEdgeKind₂ D Sy) = card (StarMoveIndex D Sy) * 640 + card (Gd D Sy) * 1279 := by
    simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      sum_const, card_univ, smul_eq_mul]
  omega

private lemma exists_labels {d : ℕ} (hd : 0 < d) :
    ∃ a σ, 2 ^ a = 2 * (d * d) + σ ∧ 2 ^ a ≤ 8 * (d * d) ∧ 2 ^ a ≤ 2 * σ := by
  have low := Nat.lt_pow_succ_log_self one_lt_two (4 * (d * d))
  have high := Nat.pow_log_le_self 2 (x := 4 * (d * d)) (by positivity)
  refine ⟨Nat.log 2 (4 * (d * d)) + 1, 2 ^ (Nat.log 2 (4 * (d * d)) + 1) - 2 * (d * d), ?_, ?_, ?_⟩ <;> omega

section Count
variable (h8 : card (StarLabel D Sy) ≤ 8 * (card D * card D)) (h2 : card (StarLabel D Sy) ≤ 2 * card Sy)

include h8 in
lemma card_starKinds_le : 40960 * card (StarMoveEdgeKind₂ D Sy) ≤ (40960 * card D) ^ 5 := by
  have h := (Nat.le_add_right _ _).trans_eq (card_starKinds (D := D) (Sy := Sy)).1
  rw [Fintype.card_prod, Fintype.card_prod] at h
  calc 40960 * card (StarMoveEdgeKind₂ D Sy)
      ≤ 40960 * (640 * (card D * (8 * (card D * card D) * (8 * (card D * card D))))) := by
        refine Nat.mul_le_mul_left _ (h.trans ?_)
        gcongr
    _ = 40960 ^ 2 * card D ^ 5 := by ring
    _ ≤ 40960 ^ 5 * card D ^ 5 := by gcongr; norm_num
    _ = (40960 * card D) ^ 5 := (mul_pow ..).symm

include h8 h2 in
lemma starKinds_contraction : (card (StarMoveEdgeKind₂ D Sy) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × StarLabel D Sy × StarLabel D Sy) := by
  have part : card (D × StarLabel D Sy × StarLabel D Sy) ≤ 16 * card (Gd D Sy) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    calc card D * (card (StarLabel D Sy) * card (StarLabel D Sy)) ≤ card D * (8 * (card D * card D) * (2 * card Sy)) := by gcongr
      _ = 16 * card (Gd D Sy) := by simp only [Fintype.card_prod]; ring
  have part' := (Nat.cast_le (α := ℝ)).2 part
  have sum := congrArg (Nat.cast (R := ℝ)) (card_starKinds (D := D) (Sy := Sy)).1
  push_cast at part' sum
  linarith

end Count

private lemma sym_star {nY s : ℕ} {π : D → Equiv.Perm X} (h : Sym nY s π) :
    Sym nY s fun k : StarMoveEdgeKind₂ D Sy => vs π k.1 true * (vs π k.1 false)⁻¹ := by
  obtain ⟨Y, _, e, cardY, comm⟩ := h
  have tg_mem : ∀ l : StarLabel D Sy, tg π l ∈ ProductSplittingSubgroup e := by
    rintro (l | l)
    exacts [comm _, one_mem _]
  have vs_mem : ∀ (q : StarMoveIndex D Sy ⊕ Gd D Sy) b, vs π q b ∈ ProductSplittingSubgroup e := by
    rintro (k | g) (_ | _)
    exacts [tg_mem _, mul_mem (tg_mem _) (comm _), comm _, comm _]
  exact ⟨Y, _, e, cardY, fun k => mul_mem (vs_mem _ _) (inv_mem (vs_mem _ _))⟩

private lemma merging_potential_le {x x' d L c : ℕ} {δ Ψ Ψ' Φ nX : ℝ} (hδ : 0 ≤ δ) (hx : x' ≤ nX) (hΦ : x * d * Ψ ≤ Φ)
    (h : x' * L ^ 2 * Ψ' ≤ (1 + δ) * x * Ψ + c * x' ^ 2) :
    x' * (d * (L * L) : ℕ) * Ψ' ≤ (1 + δ) * Φ + (d * c : ℕ) * nX ^ 2 :=
  calc x' * (d * (L * L) : ℕ) * Ψ' = d * (x' * L ^ 2 * Ψ') := by push_cast; ring
    _ ≤ d * ((1 + δ) * x * Ψ + c * x' ^ 2) := by gcongr
    _ = (1 + δ) * (x * d * Ψ) + (d * c : ℕ) * x' ^ 2 := by push_cast; ring
    _ ≤ (1 + δ) * Φ + (d * c : ℕ) * nX ^ 2 := by gcongr

private lemma budget_merging_potential_le_sq {u B : ℕ} {δ Φ nX : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) (hX0 : 0 ≤ nX) (hX : nX ≤ B)
    (hΦ : Φ ≤ B ^ 2) : (1 + δ) * Φ + u * nX ^ 2 ≤ ((u + 2) * B : ℕ) ^ 2 :=
  calc (1 + δ) * Φ + u * nX ^ 2 ≤ (1 + δ) * B ^ 2 + u * B ^ 2 := by gcongr
    _ ≤ (1 + 1 : ℝ) * B ^ 2 + u * B ^ 2 := by gcongr
    _ = (u + 2 : ℝ) * B ^ 2 := by ring
    _ ≤ (u + 2 : ℝ) ^ 2 * B ^ 2 := by
        gcongr
        exact le_self_pow₀ (by linarith [u.cast_nonneg (α := ℝ)]) two_ne_zero
    _ = ((u + 2) * B : ℕ) ^ 2 := by push_cast; ring

private lemma star_potential_le {x A m u c t : ℕ} {δ y Ψ Φ nX : ℝ} (hδ0 : 0 ≤ δ) (hδ : 4 * δ ≤ 1) (hΨ : 0 ≤ Ψ) (hΦ : 0 ≤ Φ)
    (hx : x ≤ nX) (hy0 : 0 ≤ y) (hy : y ≤ nX) (hm : m ≤ (1 - 4 * δ) * 640 * A) (ht : u + 2 * (m * c) ≤ t)
    (h : x * A * Ψ ≤ (1 + δ) * Φ + u * nX ^ 2) :
    x * m * ((1 + δ) * (Ψ / 640) + c * x + c * y) ≤ (1 - δ) * Φ + t * nX ^ 2 := by
  have hX : 0 ≤ nX := hy0.trans hy
  have ht' : (u + 2 * (m * c) : ℝ) ≤ t := by exact_mod_cast ht
  have pos : 0 ≤ 1 - 4 * δ := by linarith
  have once : (1 - 4 * δ) * (1 + δ) ≤ 1 := by nlinarith
  have twice : (1 - 4 * δ) * (1 + δ) * (1 + δ) ≤ 1 - δ := by nlinarith [mul_nonneg hδ0 (mul_nonneg hδ0 hδ0)]
  have main : x * m * ((1 + δ) * (Ψ / 640)) ≤ (1 - δ) * Φ + u * nX ^ 2 :=
    calc x * m * ((1 + δ) * (Ψ / 640)) ≤ x * ((1 - 4 * δ) * 640 * A) * ((1 + δ) * (Ψ / 640)) := by gcongr
      _ = (1 - 4 * δ) * (1 + δ) * (x * A * Ψ) := by ring
      _ ≤ (1 - 4 * δ) * (1 + δ) * ((1 + δ) * Φ + u * nX ^ 2) := by gcongr
      _ = (1 - 4 * δ) * (1 + δ) * (1 + δ) * Φ + (1 - 4 * δ) * (1 + δ) * (u * nX ^ 2) := by ring
      _ ≤ (1 - δ) * Φ + 1 * (u * nX ^ 2) := by gcongr
      _ = (1 - δ) * Φ + u * nX ^ 2 := by ring
  calc x * m * ((1 + δ) * (Ψ / 640) + c * x + c * y)
      = x * m * ((1 + δ) * (Ψ / 640)) + m * c * (x * x + x * y) := by ring
    _ ≤ (1 - δ) * Φ + u * nX ^ 2 + m * c * (nX * nX + nX * nX) := by gcongr
    _ = (1 - δ) * Φ + (u + 2 * (m * c)) * nX ^ 2 := by ring
    _ ≤ (1 - δ) * Φ + t * nX ^ 2 := by gcongr

private lemma card_unfold {X' C L : Type} [Fintype X'] [Fintype C] [Nonempty C] [Fintype L]
    (hL : 2 ≤ card L) (ε : X' × (C → L) ≃ X) : card X' * 2 ≤ card X := by
  rw [← Fintype.card_congr ε, Fintype.card_prod, Fintype.card_fun]
  exact Nat.mul_le_mul_left _ (hL.trans (Nat.le_self_pow Fintype.card_ne_zero _))

lemma mvStep_star (hh : ∀ 𝓕 p j, hyp 𝓕 p j → HasCrossing 𝓕 p j) {a : ℕ} (hL : card (StarLabel D Sy) = 2 ^ a)
    (hL2 : 2 ≤ card (StarLabel D Sy))
    (gain : (card (StarMoveEdgeKind₂ D Sy) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × StarLabel D Sy × StarLabel D Sy)) (c : ℕ) :
    ∃ t f, MvStep hyp D (StarMoveEdgeKind₂ D Sy) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  have hδ : (0 : ℝ) < 40960⁻¹ := by norm_num
  have cardBits : card (Bits a) = 2 ^ a := by simp
  obtain ⟨c₁, merge⟩ := tensor D (Bits a) (StarLabel D Sy) (Fin (2 * card D + 1)) (by simp)
    (Fintype.equivOfCardEq (cardBits.trans hL.symm)) c hδ
  obtain ⟨c₂, cross⟩ := star D Sy c₁ hδ
  obtain ⟨t, h₁, hload, hd, hpot, hcount⟩ : ∃ t, c₁ ≤ t ∧ c₁ * c₂ + c₂ ≤ t ∧ card D + 1 ≤ t ∧
      card D * c₁ + 2 * (card (StarMoveEdgeKind₂ D Sy) * c₂) ≤ t ∧ 6 + c₂ * (card D * c₁ + 3) ≤ t :=
    ⟨c₁ + (c₁ * c₂ + c₂) + (card D + 1) + (card D * c₁ + 2 * (card (StarMoveEdgeKind₂ D Sy) * c₂)) + (6 + c₂ * (card D * c₁ + 3)),
      by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨t, Module.finrank (ZMod 2) (Fin (2 * card D + 1) → Bits a),
    fun 𝒜 nR N K nY s B nX Φ ok hy hkm sd hΦ H => ?_⟩
  have hX := H.nodes_nonneg
  obtain ⟨X, _, _, π, Ψ, cardX, sym, state, pot⟩ := H
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ := unfold sym (sd.orbits_of_le (by omega))
  obtain ⟨Ψ', state₁, pot₁⟩ := merge 𝒜 X X' π π' ε v nR N K B Ψ lift state (sd.load_of_le h₁) (pot.trans hΦ)
  have half : (card X' : ℝ) * 2 ≤ nX :=
    le_trans (by exact_mod_cast card_unfold (hL2.trans_eq (hL.trans cardBits.symm)) ε) cardX
  have cardX' : (card X' : ℝ) ≤ nX := by linarith
  have hXB : card X' ≤ B := by exact_mod_cast cardX'.trans sd.nodes
  have pot₂ := merging_potential_le hδ.le cardX' pot pot₁
  rw [← Fintype.card_prod, ← Fintype.card_prod] at pot₂
  have load : c₂ * (c₁ * (K + 1) + 1) ≤ t * (K + 1) := le_trans (by nlinarith) (Nat.mul_le_mul_right _ hload)
  have state₂ := cross 𝒜 X' π' nR _ _ ((card D * c₁ + 2) * B) Ψ' ok (by omega)
    (hh _ _ _ (hy _ (Nat.le_add_right _ _) (by omega))) state₁ (load.trans_lt sd.load)
    (pot₂.trans (budget_merging_potential_le_sq hδ.le (by norm_num) hX sd.nodes hΦ)) sd.index_le
    (sd.size_of_le (Nat.mul_le_mul (by omega) hXB) (by omega))
  have count : N + 6 * B + c₂ * ((card D * c₁ + 2) * B + card X') ≤ N + t * B :=
    calc N + 6 * B + c₂ * ((card D * c₁ + 2) * B + card X') ≤ N + 6 * B + c₂ * ((card D * c₁ + 2) * B + B) := by gcongr
      _ = N + (6 + c₂ * (card D * c₁ + 3)) * B := by ring
      _ ≤ N + t * B := by gcongr
  obtain ⟨Y, _, e, cardY, comm⟩ := sym_star (Sy := Sy) sym'
  refine ⟨X', _, ‹_›, _, _, by linarith, ⟨Y, _, e, cardY.trans (Nat.le_mul_of_pos_left _ (by omega)), comm⟩,
    (state₂.pe (.refl _)).mono (by omega) (by gcongr; omega) count load le_rfl, ?_⟩
  have hΦ0 : 0 ≤ Φ := le_trans (mul_nonneg (by positivity) state.nonneg) pot
  exact star_potential_le hδ.le (by norm_num) state₁.nonneg hΦ0 cardX' (by positivity) (sd.heavy_bound_le_card_nodes (by omega)) gain hpot pot₂

lemma exists_mvStep_star (hh : ∀ 𝓕 p j, hyp 𝓕 p j → HasCrossing 𝓕 p j) (D : Type) [Fintype D] (hD : 0 < card D) :
    ∃ σ, 0 < card (StarMoveEdgeKind₂ D (Fin σ)) ∧ 40960 * card (StarMoveEdgeKind₂ D (Fin σ)) ≤ (40960 * card D) ^ 5 ∧
      ∀ c, ∃ t f, MvStep hyp D (StarMoveEdgeKind₂ D (Fin σ)) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  obtain ⟨a, σ, ha, h8, h2⟩ := exists_labels hD
  have hL : card (StarLabel D (Fin σ)) = 2 ^ a := by rw [card_Lb, Fintype.card_fin, ha]
  have hdd := Nat.mul_pos hD hD
  have hσ : 0 < σ := by omega
  refine ⟨σ, lt_of_lt_of_le ?_ card_starKinds.2, card_starKinds_le (hL ▸ h8), mvStep_star hh hL (by omega)
    (starKinds_contraction (hL ▸ h8) (by rwa [hL, Fintype.card_fin]))⟩
  simp only [Fintype.card_prod, Fintype.card_fin]
  positivity

end
end AbcFoundations.Diagonal.Splitting
