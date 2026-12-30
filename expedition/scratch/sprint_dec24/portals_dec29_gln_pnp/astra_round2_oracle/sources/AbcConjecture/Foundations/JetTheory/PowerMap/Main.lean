module

public import AbcConjecture.Foundations.JetTheory.PowerMap.Blocks
public import AbcConjecture.Foundations.JetTheory.PowerMap.Graph
public import AbcConjecture.Foundations.JetTheory.PowerMap.BlockPermutations

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.PowerMap
open HCone
variable {p : ℕ} [Fact p.Prime]

theorem cone_pair {M M' : FiniteLengthSystem.{0} (Kb p)} (B : Bands p M) (B' : Bands p M') {𝒦 : Set (M.F × M'.F)}
    (h𝒦 : FibCone₂ 𝒦) (hF : ∀ d, d ≠ 0 → (B.F 1 d, B'.F 1 d) ∈ 𝒦) (hH : ∀ φ, FinForm p φ → (B.H 1 φ, B'.H 1 φ) ∈ 𝒦)
    {γ} (hγ : IsBoundedBorelProfile p γ) :
    (B.F γ (e p 0), B'.F γ (e p 0)) ∈ 𝒦 ∧ (B.H γ (eStar p 0), B'.H γ (eStar p 0)) ∈ 𝒦 :=
  have h := B.cone₂ B' h𝒦 1 0 (fun d hd => hF d fun e => hd (by simp [e, InInitialSpan])) (fun φ hφ _ => hH φ hφ) hγ
  ⟨h.1 _ (e_ne_zero 0), h.2 _ (finForm_eStar 0) (by simp [VanishesOnInitialSpan])⟩

theorem comm_coords {M : FiniteLengthSystem.{0} (Kb p)} (B : Bands p M) {σ : Type} [Fintype σ] [DecidableEq σ] {n : σ → ℕ}
    (hn : Function.Injective n) : Fil.Comm (fun j : σ × {γ : ℝ → ℝ≥0 // IsBoundedBorelProfile p γ} => B.F j.2.1 (e p (n j.1)))
      fun j => B.H j.2.1 (eStar p (n j.1)) := by
  obtain ⟨𝒦, -, mem, keeps⟩ := B.flat_frame (fun α => e p (n α)) (fun α => eStar p (n α))
    (fun _ => finForm_eStar _) (by simp [hn.eq_iff])
  exact ⟨fun j => B.opp j.2.2 (finForm_eStar _) (by simp),
    fun i j => ⟨keeps _ _ i.2.2 _ (mem _ _ j.2.2).1, keeps _ _ i.2.2 _ (mem _ _ j.2.2).2⟩⟩

theorem exists_apart (L : Type) [Finite L] : ∃ t : L → ℕ ↪ ℕ, Apart t := by
  obtain ⟨c, hc⟩ := exists_injective_nat L
  refine ⟨fun l => ⟨Nat.pair (c l), fun _ _ e => (Nat.pair_eq_pair.1 e).2⟩, fun a b ne => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨m, rfl⟩ ⟨m', e⟩
  exact ne (hc (Nat.pair_eq_pair.1 e).1).symm
theorem Apart.injective {L : Type} {t : L → ℕ ↪ ℕ} (h : Apart t) : Function.Injective fun l => t l 0 :=
  fun _ _ e => by_contra fun ne => Set.disjoint_left.1 (h ne) ⟨0, rfl⟩ ⟨0, e.symm⟩

variable {W : ResData p} {σ : Type} [Fintype σ] {q : σ → ℕ} (hq : ∀ α, 0 < q α)
  {s : σ → ℕ ↪ ℕ} (hs : Apart s) {t : (Σ α, Fin (q α)) → ℕ ↪ ℕ} (ht : Apart t)
include hq hs ht

theorem exists_power_map : ∃ (M₀ : FiniteLengthSystem.{0} (Kb p)) (φ ψ : M₀.toPP.Hom W.M.toPP)
    (hφ : ∀ S : M₀.Sub Unit, FiniteLengthSystem.lg (M := W.M) (φ.app Unit S) = FiniteLengthSystem.lg S)
    (hψ : ∀ S : M₀.Sub Unit, FiniteLengthSystem.lg (M := W.M) (ψ.app Unit S) = FiniteLengthSystem.lg S),
    ∀ α (y : (ℕ ↪ ℕ) → W.M.F), (∀ᶠ i in atTop, OnBlocks i y) → ∃ x, FiniteLengthSystem.mapFiltration₂ φ hφ x = y (s α) ∧
      FiniteLengthSystem.mapFiltration₂ ψ hψ x = (NNReal.sqrt (q α))⁻¹ • finsetBoxSum Finset.univ fun l => y (t ⟨α, l⟩) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, h⟩ := exists_graph (M := W.M) (N := W.M)
    {z | ∀ᶠ i in atTop, z = (0, 0) ∨ ∃ α y, OnBlocks i y ∧
      z = (y (s α), (NNReal.sqrt (q α))⁻¹ • finsetBoxSum Finset.univ fun l => y (t ⟨α, l⟩))}
    (.of_forall fun _ => .inl rfl) fun v z a hz => by
      obtain ⟨i, hi⟩ := (eventually_all.2 hz).exists
      have c : ∀ α l, Carry i (s α) (t ⟨α, l⟩) := fun α l => (Carry.nonempty ..).some
      refine lengthStepSpan_power (I := fun α => nms p (s α) i) (fun _ _ ne => disjoint_names₂ (hs ne)) hq
        (fun α l => (c α l).move) (fun _ _ ne => disjoint_names₂ (ht ne)) v z a fun k => (hi k).imp_right ?_
      rintro ⟨α, y, hy, e⟩
      obtain ⟨x, on, hx⟩ := hy.exists_partition_of_onBlocks (s α)
      exact ⟨α, x, on, by simp only [e, hx, hy.carry]⟩
  exact ⟨M₀, φ, ψ, hφ, hψ, fun α y hy => h _ (hy.mono fun i hi => .inr ⟨α, y, hi, rfl⟩)⟩

theorem powerMap_band_names [DecidableEq σ] (D : Digits W) : ∃ (M₀ : FiniteLengthSystem.{0} (Kb p)) (φ ψ : M₀.toPP.Hom W.M.toPP)
    (hφ : ∀ S : M₀.Sub Unit, FiniteLengthSystem.lg (M := W.M) (φ.app Unit S) = FiniteLengthSystem.lg S)
    (hψ : ∀ S : M₀.Sub Unit, FiniteLengthSystem.lg (M := W.M) (ψ.app Unit S) = FiniteLengthSystem.lg S)
    (x x' : σ × {γ : ℝ → ℝ≥0 // IsBoundedBorelProfile p γ} → M₀.F), Fil.Comm x x' ∧ ∀ α γ,
      FiniteLengthSystem.mapFiltration₂ φ hφ (x (α, γ)) = D.band γ.1 (coord p (s α 0)) ∧ FiniteLengthSystem.mapFiltration₂ ψ hψ (x (α, γ)) =
        (NNReal.sqrt (q α))⁻¹ • finsetBoxSum Finset.univ fun l => D.band (γ.1 ∘ rot p √(q α)) (coord p (t ⟨α, l⟩ 0)) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, h⟩ := exists_power_map (W := W) hq hs ht
  have link : ∀ γ, IsBoundedBorelProfile p γ → ∀ n, (D.B all).F γ (e p n) = D.band γ (coord p n) := fun γ hγ n => by
    rw [D.link all γ _ hγ (e_ne_zero n), e, form_single]; rfl
  have key : ∀ j : σ × {γ : ℝ → ℝ≥0 // IsBoundedBorelProfile p γ}, ∃ x x', FiniteLengthSystem.mapFiltration₂ φ hφ x = (D.B all).F j.2.1 (e p (s j.1 0)) ∧
      FiniteLengthSystem.mapFiltration₂ φ hφ x' = (D.B all).H j.2.1 (eStar p (s j.1 0)) ∧ FiniteLengthSystem.mapFiltration₂ ψ hψ x = (NNReal.sqrt (q j.1))⁻¹ •
        finsetBoxSum Finset.univ fun l => D.band (j.2.1 ∘ rot p √(q j.1)) (coord p (t ⟨j.1, l⟩ 0)) := by
    rintro ⟨α, γ, hγ⟩
    have : Nonempty (Fin (q α)) := ⟨⟨0, hq α⟩⟩
    have pos : 0 < NNReal.sqrt (q α) := by simpa using hq α
    obtain ⟨B, hB⟩ := exists_res (D.B all) (s α)
    obtain ⟨B', hB'⟩ := exists_power (D.B all) (t := fun l => t ⟨α, l⟩) (fun _ _ ne => ht (by simpa using ne)) pos
    have one : IsBoundedBorelProfile p 1 := IsBoundedBorelProfile.const 1
    obtain ⟨⟨x, hx⟩, x', hx'⟩ := cone_pair B B' (fibCone_graph φ ψ hφ hψ)
      (fun d hd => (h α _ (onBlocks_F D hd)).imp fun x hx =>
        Prod.ext (hx.1.trans ((hB 1 one).1 d).symm) (hx.2.trans ((hB' 1 one).1 d hd).symm))
      (fun χ hχ => (h α _ (onBlocks_H D hχ)).imp fun x hx =>
        Prod.ext (hx.1.trans ((hB 1 one).2 χ).symm) (hx.2.trans ((hB' 1 one).2 χ hχ).symm)) hγ
    rw [(hB γ hγ).1, (hB' γ hγ).1 _ (e_ne_zero 0), up_e, Prod.mk.injEq] at hx
    rw [(hB γ hγ).2, extendForm_dualBasis, Prod.mk.injEq] at hx'
    refine ⟨x, x', hx.1, hx'.1, hx.2.trans ?_⟩
    simp only [up_e, link _ (isProfile₂_rot hγ (NNReal.coe_pos.2 pos))]
    rw [Real.coe_sqrt, NNReal.coe_natCast]
  choose x x' hx hx' hψx using key
  have comm := comm_coords (D.B all) hs.injective
  refine ⟨M₀, φ, ψ, hφ, hψ, x, x', ⟨fun j => (opp_mapFiltration_iff φ hφ).1 ?_, fun i j => ?_⟩,
    fun α γ => ⟨(hx _).trans (link _ γ.2 _), hψx _⟩⟩
  · rw [hx, hx']; exact comm.opp j
  · rw [← keeps_mapFiltration_iff φ hφ, ← keeps_mapFiltration_iff φ hφ, hx, hx', hx, hx']; exact comm.keeps i j

end AbcFoundations.JetTheory.PowerMap
