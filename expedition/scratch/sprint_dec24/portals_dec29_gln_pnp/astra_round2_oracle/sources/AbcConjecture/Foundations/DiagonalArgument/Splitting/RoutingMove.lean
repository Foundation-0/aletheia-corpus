module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.RoutingMove.EdgeNormalization
import AbcConjecture.Foundations.DiagonalArgument.Splitting.RoutingMove.CloudWires
import AbcConjecture.Foundations.DiagonalArgument.Splitting.RoutingMove.EdgeConcentration

@[expose] public section

namespace AbcFoundations.Diagonal.Splitting
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace RoutingMove
variable {H D : Type} [Fintype H] [Fintype D]

lemma card_routingEndpoint_fiber_le (port : D × Bool ↪ H) (b : Bool) (u : H) : #{p | routingEndpoint port p b = u} ≤ card H := by
  cases b
  · exact card_le_card_of_injOn (t := univ) (fun p => port p.1) (by simp) fun p hp q hq h =>
      Prod.ext (port.injective h) (by simp [routingEndpoint] at hp hq; grind)
  · exact card_le_card_of_injOn (t := univ) (fun p => p.2) (by simp) fun p hp q hq h =>
      Prod.ext (port.injective (by simp [routingEndpoint] at hp hq; grind)) h

lemma cost_sum_sq_new_links_le {X' : Type} [Fintype X'] {d h lam C S T : ℕ} {w a M s : X' → ℕ}
    (h1 : ∀ o, w o + d * (h * (d * a o ^ 2)) ≤ 2 * lam * h * s o + C) (h2 : ∑ o, s o = 2 * S)
    (h3 : ∑ o, M o ^ 2 ≤ 2 * ∑ o, a o ^ 2 + T) :
    ∑ o, (w o + d * (h * (d * M o ^ 2))) ≤ 8 * lam * h * S + 2 * C * card X' + d * h * d * T := by
  have k := sum_le_sum fun o (_ : o ∈ univ) => h1 o
  simp only [sum_add_distrib, ← mul_sum, h2, sum_const, card_univ, smul_eq_mul] at k ⊢
  nlinarith [Nat.mul_le_mul_left (d * h * d) h3, Nat.zero_le (∑ o, w o)]

lemma load_bound (cF cE m K : ℕ) : cF * ((cE + 11) * (m * (K + 1)) + 1) + (cE * (m * (K + 1)) + 11 * (m * (K + 1))) ≤
    (cF + 1) * ((cE + 11) * m + 1) * (K + 1) := by nlinarith [Nat.zero_le (cF * K)]

lemma size_bound (a b c e f g B Y : ℕ) : a * (11 * B) + (b * (c * (B + Y)) + (e * (f * (B + Y)) + 6 * (g * (B + Y)))) ≤
    (a * 11 + b * c + e * f + 6 * g) * (B + Y) := by nlinarith [Nat.zero_le (a * Y)]

end RoutingMove
open RoutingMove

theorem normalizedState_routingMove {H G₁ G : Type} [Fintype H] [Fintype G₁] [Fintype G] (D : Type) [Fintype D] [AddCommGroup H]
    [Nonempty G₁] [Nonempty G] {f₁ : G₁ → Equiv.Perm H} (fl : G → Equiv.Perm H) {β ld lam : ℕ} (port : D × Bool ↪ H)
    (hR : VertexBlockWireRouting f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ c', ∀ (𝒜 : SplittingSetting) (X X' : Type) [Fintype X] [Fintype X']
    (π : D → Equiv.Perm X) (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) v nR N K (B : ℕ) (Ψ : ℝ), Lift π π' ε v →
    𝒜.IsAdmissibleSplittingSetting → 𝒜.k < 𝒜.km → HasRouterGadget 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld → NormalizedState 𝒜 c nR N (pe π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb → c' * (B + card X) * 𝒜.Γ.sz c' ≤ 𝒜.nb →
    ∃ (pm : RoutingMoveEdgeKind G₁ G → H → Equiv.Perm X') (fl' : RoutingMoveEdgeKind G₁ G → Equiv.Perm H) (Ψ' : ℝ),
      (∀ k u, pm k u = 1 ∨ ∃ i, pm k u = π' i) ∧
      NormalizedState (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X + 𝒜.σ₁))
        (pe fun k => skew ε (pm k) (fl' k)) (c' * (K + 1)) Ψ' ∧
      card G₁ * card G * Ψ' ≤ (16 * lam + 2) * card H * Ψ + c' * card X + c' * (𝒜.z * 𝒜.σ₁) := by
  obtain ⟨C, hp⟩ := plan hR (card_routingEndpoint_fiber_le port)
  choose rf be hr hb hE hP using hp
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = card H * (c + 2) + c := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = card ((D × Bool) × H) * (c + 2) + c := ⟨_, rfl⟩
  obtain ⟨cE, hcE, hep⟩ := epoch fl β ld (c + c₁ + (card D * (2 * card H + 2) + 2 * card H + 6) + c₂ +
    (2 * card H + 2 * β + card (H × G₁) + 9))
  obtain ⟨cF, hfin⟩ := finish port (Sum.elim f₁ fl) cE
  obtain ⟨m, hm⟩ : ∃ m, m = C * (card ((D × Bool) × H) + 1) + card H := ⟨_, rfl⟩
  obtain ⟨nT, hnT⟩ : ∃ nT, nT = (2 * card H + 2) * 11 + card H * (2 * β * card H + 1) * (2 * C) + cE * (2 * C + 1) +
    6 * (1 + card (H × (G₁ ⊕ G)) * cE * (2 * C)) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (cF + 1) * ((cE + 11) * m + 1) + nT + cE + cF + 3 + (4 * C + card G₁ * card G * cF) +
    2 * (card G * card H * card G * cE) := ⟨_, rfl⟩
  refine ⟨t, fun 𝒜 X X' _ _ π π' ε v nR N K B Ψ hL ok hk hH ⟨R, Λ, _, _, cl, n, lab, V, h1, hV, h2, h3, h4, h5⟩
    hz hB hnR hnb => ?_⟩
  have ht1 : 0 < t := by omega
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = m * (K + 1) := ⟨_, rfl⟩
  have hK : cF * ((cE + 11) * K₁ + 1) + (cE * K₁ + 11 * K₁) ≤ t * (K + 1) :=
    le_trans (hK₁ ▸ load_bound ..) (Nat.mul_le_mul_right _ (by omega : (cF + 1) * ((cE + 11) * m + 1) ≤ t))
  have hX : card X' ≤ card X := by
    rw [← Fintype.card_congr ε, Fintype.card_prod]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hW : ∀ ω, Good 𝒜.σ₁ lab ω → ∑ k, ∑ x, n k x ω ≤ B := fun ω hω => l1 (h5 ω hω) hB
  have b1 : ∀ k o ω, ∑ f, n k (ε (o, f)) ω ≤ K₁ := fun k o ω =>
    (sum_le_card_nsmul _ _ K fun _ _ => h4 ..).trans (hK₁ ▸ Nat.mul_le_mul (by simp; omega) (by omega))
  let al : X' → (R → F) → (D × Bool) × H → ℕ := fun o ω p => n p.1.1 (owner π' ε v o p) ω
  have b2 : ∀ o ω, C * (∑ p, al o ω p + 1) ≤ K₁ := fun o ω => by
    have := Nat.succ_le_succ (sum_le_card_nsmul univ (al o ω) K fun p _ => h4 ..)
    refine (Nat.mul_le_mul_left _ (this.trans (kle (Nat.lt_add_one _)))).trans ?_
    rw [← mul_assoc, hK₁]
    exact Nat.mul_le_mul_right _ (by rw [card_univ]; omega)
  have b3 : ∀ ω, Good 𝒜.σ₁ lab ω → ∑ o, C * (∑ p, al o ω p + 1) ≤ 2 * C * (B + card X) := fun ω hω => by
    have := hW ω hω
    rw [← mul_sum, sum_add_distrib, mul_comm 2, mul_assoc, sum_edge_ends_eq_two_mul π' ε v fun k x => n k x ω]
    exact Nat.mul_le_mul_left _ (by simp; omega)
  have o1 : ∀ k o, IsShortObservable 𝒜.Γ c₁ fun ω f => n k (ε (o, f)) ω := fun k o => hc₁ ▸ IsShortObservable.pi fun f => h3 k _
  have o2 : ∀ o, IsShortObservable 𝒜.Γ c₂ (al o) := fun o => hc₂ ▸ IsShortObservable.pi fun p : (D × Bool) × H => h3 p.1.1 _
  obtain ⟨Λ₁, _, ce, ci, s1⟩ := ports port hL o1 (fun k o ω => by have := b1 k o ω; omega) hW h2
  obtain ⟨Λ₂, _, μ₂, cw, cu, s2⟩ := exists_rewriting_all_clouds hP ε o2 (cl := ci)
    (fun o ω p => (h4 ..).trans ((K.le_succ.trans (Nat.le_mul_of_pos_left _ ht1)).trans hz.le))
    (fun o ω => by have := b2 o ω; omega) b3 s1
  obtain ⟨R', Λ₃, _, _, lab', V', ι, μ₃, M, cm, hR', hV', hG, oM, hM, hM2, s3⟩ :=
    hep 𝒜 X X' R Λ₂ ε lab V _ (fun o ω => rf (al o ω)) cu _ ((2 * C + 1) * (B + card X)) ok hk hH hV
      (fun o => ((o2 o).map rf).mono (by omega))
      (fun o ω => (Nat.mul_le_mul_left _ ((hr _).trans (b2 o ω))).trans (by omega)) (h1.trans hnR)
      ((Nat.mul_le_mul ((Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ ht1)) (szl (by omega))).trans hnb)
      (fun ω hω => by
        have := (sum_le_sum fun o _ => hr (al o ω)).trans (b3 ω hω)
        rw [sum_add_distrib, add_mul]
        simp; omega) s2
  obtain ⟨be', hbe⟩ : ∃ be' : X' → (R' → F) → H × (G₁ ⊕ G) → ℕ,
    be' = fun o ω p => p.2.elim (fun i => be (al o fun j => ω (ι j)) (p.1, i)) fun _ => M o ω := ⟨_, rfl⟩
  have b4 : ∀ o ω p, be' o ω p ≤ cE * (C * (∑ p, al o (fun j => ω (ι j)) p + 1)) := by
    rintro o ω ⟨u, i | i⟩
    · exact hbe ▸ (hb ..).trans (Nat.le_mul_of_pos_left _ (by omega))
    · exact hbe ▸ (hM ..).trans (Nat.mul_le_mul_left _ (hr _))
  have key := hfin (𝒜.next 1) X X' R' Λ₃ π' ε lab' V'
    (fun k o ω => ∑ f, n k (ε (o, f)) fun j => ω (ι j)) (fun k b j => μ₃ (μ₂ (ce k b j))) be'
    (fun u s => s.1.2.elim (fun i => μ₃ (cw u ((s.1.1, i), s.2))) fun i => cm u ((s.1.1, i), s.2))
    ((cE + 11) * K₁) _ ((1 + card (H × (G₁ ⊕ G)) * cE * (2 * C)) * (B + card X))
    ((8 * lam + 1) * card H * Ψ + (2 * C * card X + card G * card H * card G * (cE * (𝒜.z * 𝒜.σ₁)) : ℕ)) hV'
    (fun k o => (((o1 k o).comp ι).map fun s => ∑ f, s f).mono (by omega)) ?_ (s3.congr fun ω a => ?_)
    (fun k o ω => (b1 ..).trans (Nat.le_mul_of_pos_left _ (by omega)))
    (fun o ω p => (b4 ..).trans (Nat.mul_le_mul (by omega) (b2 ..))) (by dsimp only; omega)
    (fun ω hω => ?_) fun ω hω => ?_
  · obtain ⟨pm, fl', hpm, key⟩ := key
    refine ⟨pm, fl', _, hpm, key.mono (by omega) (hR'.trans (add_le_add h1 ?_)) ?_ (by omega) le_rfl, ?_⟩
    · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    · rw [add_assoc, add_assoc, add_assoc]
      refine Nat.add_le_add_left (le_trans ?_ (Nat.mul_le_mul (by omega : nT ≤ t) (Nat.le_add_right ..))) _
      exact hnT ▸ size_bound ..
    · have hG : (0 : ℝ) < card G₁ * card G := by exact_mod_cast Nat.mul_pos Fintype.card_pos Fintype.card_pos
      have k1 := (Nat.cast_le (α := ℝ)).2
        (Nat.mul_le_mul_right (card X) (by omega : 4 * C + card G₁ * card G * cF ≤ t))
      have k2 := (Nat.cast_le (α := ℝ)).2
        (Nat.mul_le_mul_right (𝒜.z * 𝒜.σ₁) (by omega : 2 * (card G * card H * card G * cE) ≤ t))
      rw [mul_add, mul_left_comm, mul_div_cancel₀ _ hG.ne']
      push_cast at k1 k2 ⊢
      linarith
  · rintro o ⟨u, i | i⟩
    · exact hbe ▸ (((o2 o).comp ι).map (be · (u, i))).mono (by omega)
    · exact hbe ▸ oM o
  · simp only [hbe, SortingNetworks.NetworkCondition, Prod.forall, Sum.forall, forall_and, and_assoc, Sum.elim_inl, Sum.elim_inr, edgeEndpoint]
  · have k1 := hW _ (hG ω hω)
    simp only [← ε.sum_comp, Fintype.sum_prod_type] at k1
    have k2 := Nat.mul_le_mul_left (card (H × (G₁ ⊕ G)) * cE) (b3 _ (hG ω hω))
    rw [add_mul, one_mul, mul_assoc _ (2 * C)]
    refine add_le_add (k1.trans (Nat.le_add_right ..)) (le_trans ?_ k2)
    rw [mul_sum]
    exact sum_le_sum fun o _ => (sum_le_card_nsmul _ _ _ fun p _ => b4 o ω p).trans_eq (mul_assoc ..).symm
  · obtain ⟨S, hS⟩ : ∃ S, S = ∑ k, ∑ x, n k x (fun j => ω (ι j)) ^ 2 := ⟨_, rfl⟩
    have k0 : (S : ℝ) ≤ Ψ := by rw [hS]; exact_mod_cast h5 _ (hG ω hω)
    have k1 : ∑ k, ∑ o, (∑ f, n k (ε (o, f)) fun j => ω (ι j)) ^ 2 ≤ card H * S := by
      simp only [hS, ← ε.sum_comp, Fintype.sum_prod_type, mul_sum (s := (univ : Finset D)),
        mul_sum (s := (univ : Finset X'))]
      exact sum_le_sum fun k _ => sum_le_sum fun o _ => sq_sum_le_card_mul_sum_sq
    have k2 := cost_sum_sq_new_links_le (fun o => hE (al o fun j => ω (ι j)))
      (hS ▸ sum_edge_ends_eq_two_mul π' ε v fun k x => n k x (fun j => ω (ι j)) ^ 2) (hM2 ω hω)
    have k3 := (Nat.cast_le (α := ℝ)).2 (add_le_add k1 (k2.trans
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left (2 * C) hX) _) _)))
    simp only [hbe, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, smul_eq_mul]
    refine k3.trans ?_
    push_cast
    linarith [mul_le_mul_of_nonneg_left k0 (by positivity : (0 : ℝ) ≤ (8 * lam + 1) * card H)]

end
end AbcFoundations.Diagonal.Splitting
