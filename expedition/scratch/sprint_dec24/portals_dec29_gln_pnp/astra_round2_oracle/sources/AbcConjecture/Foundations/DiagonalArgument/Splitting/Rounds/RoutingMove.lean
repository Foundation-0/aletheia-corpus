module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.Rounds.SideConditions
public import AbcConjecture.Foundations.DiagonalArgument.Splitting.RoutingMove

@[expose] public section

namespace AbcFoundations.Diagonal.Splitting
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : FilteredAlphabet → UseSizes → ℕ → Prop}

lemma card_routingKinds (G₁ G : Type) [Fintype G₁] [Fintype G] : card (RoutingMoveEdgeKind G₁ G) = 3 * (card G₁ * card G) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simp [rR]
  ring

private lemma sym_skew {D Q X X' H : Type} [Fintype X] [Fintype X'] [Fintype H] {nY s : ℕ}
    {π' : D → Equiv.Perm X'} (h : Sym nY s π') (ε : X' × H ≃ X) {pm : Q → H → Equiv.Perm X'} (fl : Q → Equiv.Perm H)
    (hpm : ∀ q u, pm q u = 1 ∨ ∃ i, pm q u = π' i) : Sym (card H * nY) s fun q => skew ε (pm q) (fl q) := by
  obtain ⟨Y, _, e, cardY, comm⟩ := h
  refine ⟨H × Y, inferInstance, ((Equiv.prodAssoc ..).trans
    ((Equiv.prodComm ..).trans (e.prodCongr (.refl _)))).trans ε, ?_, fun q => ?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul_left _ cardY
  · have mem : ∀ u, pm q u ∈ ProductSplittingSubgroup e := fun u => by
      rcases hpm q u with h | ⟨i, h⟩ <;> rw [h]
      exacts [one_mem _, comm i]
    choose σ v hv using fun u => mem_Cm.1 (mem u)
    exact mem_Cm.2 ⟨fun y => (fl q y.1, σ y.1 y.2), fun y => v y.1 y.2, fun y w => by simp [hv]⟩

private lemma routing_potential_le {x d h c t lam : ℕ} {g y Ψ Ψ' Φ nX : ℝ} (hΨ : 0 ≤ Ψ) (hh : h ≤ 4 * d) (hx : x ≤ nX)
    (hy0 : 0 ≤ y) (hy : y ≤ nX) (hΦ : x * d * Ψ ≤ Φ) (ht : 6 * c ≤ t)
    (hΨ' : g * Ψ' ≤ (16 * lam + 2) * h * Ψ + c * x + c * y) :
    x * (3 * g) * Ψ' ≤ (192 * lam + 24) * Φ + t * nX ^ 2 := by
  have hh' : (h : ℝ) ≤ 4 * d := by exact_mod_cast hh
  have ht' : (6 * c : ℝ) ≤ t := by exact_mod_cast ht
  have hX : 0 ≤ nX := hy0.trans hy
  calc x * (3 * g) * Ψ' = 3 * x * (g * Ψ') := by ring
    _ ≤ 3 * x * ((16 * lam + 2) * h * Ψ + c * x + c * y) := by gcongr
    _ ≤ 3 * x * ((16 * lam + 2) * (4 * d) * Ψ + c * nX + c * nX) := by gcongr
    _ = (192 * lam + 24) * (x * d * Ψ) + 6 * c * (x * nX) := by ring
    _ ≤ (192 * lam + 24) * Φ + t * (nX * nX) := by gcongr
    _ = (192 * lam + 24) * Φ + t * nX ^ 2 := by ring

lemma exists_mvStep_routing (D : Type) {G₁ G : Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁] [Nonempty G]
    {k lam β ld : ℕ} (hk : 2 ^ k ≤ 4 * card D) (port : D × Bool ↪ Bits k) {f₁ : G₁ → Equiv.Perm (Bits k)}
    {fl : G → Equiv.Perm (Bits k)} (hh : ∀ 𝓕 p j, hyp 𝓕 p j → HasRouterGadget 𝓕 p j fl β ld)
    (hR : VertexBlockWireRouting f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ t f, MvStep hyp D (RoutingMoveEdgeKind G₁ G) 1 (192 * lam + 24) 1 c t f := by
  obtain ⟨c', h⟩ := normalizedState_routingMove D fl port hR c
  obtain ⟨t, hc, hd, h1⟩ : ∃ t, 6 * c' ≤ t ∧ 4 * card D ≤ t ∧ 1 ≤ t :=
    ⟨6 * c' + 4 * card D + 1, by omega, by omega, by omega⟩
  refine ⟨t, Module.finrank (ZMod 2) (Bits k), fun 𝒜 nR N K nY s B nX Φ ok hy hkm sd hΦ H => ?_⟩
  obtain ⟨X, _, _, π, Ψ, cardX, sym, state, pot⟩ := H
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ := unfold sym (sd.orbits_of_le (by omega))
  have hXB : card X ≤ B := by exact_mod_cast cardX.trans sd.nodes
  have heavy := sd.heavy_bound_le_card_nodes h1
  have hσ : 𝒜.σ₁ ≤ B := by
    have hz : 0 < 𝒜.z := lt_of_lt_of_le two_pos 𝒜.hz.out
    exact (Nat.le_mul_of_pos_left _ hz).trans (by exact_mod_cast heavy.trans sd.nodes)
  have count : c' * (B + card X + 𝒜.σ₁) ≤ t * B :=
    calc c' * (B + card X + 𝒜.σ₁) ≤ c' * (6 * B) := Nat.mul_le_mul_left _ (by omega)
      _ = 6 * c' * B := by ring
      _ ≤ t * B := Nat.mul_le_mul_right _ hc
  obtain ⟨pm, fl', Ψ', hpm, state', pot'⟩ := h 𝒜 X X' π π' ε v nR N K B Ψ lift ok (by omega)
    (hh _ _ _ (hy _ (Nat.le_add_right _ _) (by omega))) state (sd.load_of_le (by omega)) (pot.trans hΦ)
    sd.index_le (sd.size_of_le (le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) count) (by omega))
  have cardH : card (Bits k) = 2 ^ k := by simp
  obtain ⟨Y, _, e, cardY, comm⟩ := sym_skew sym' ε fl' hpm
  refine ⟨X, _, ‹_›, _, Ψ', by rwa [one_mul], ⟨Y, _, e, cardY.trans (Nat.mul_le_mul_right _ (by omega)), comm⟩,
    state'.mono (by omega) (by gcongr; omega) (Nat.add_le_add_left count _) (Nat.mul_le_mul_right _ (by omega))
      le_rfl, ?_⟩
  rw [card_routingKinds]
  push_cast
  exact routing_potential_le state.nonneg (cardH ▸ hk) cardX (by positivity) heavy pot hc pot'

end
end AbcFoundations.Diagonal.Splitting
