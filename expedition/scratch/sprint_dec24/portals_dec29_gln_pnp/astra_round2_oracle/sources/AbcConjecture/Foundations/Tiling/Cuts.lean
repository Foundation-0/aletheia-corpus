module

public import AbcConjecture.Foundations.Tiling.Pencil
import AbcConjecture.Foundations.Tiling.PencilProducts.Products
import AbcConjecture.Foundations.Tiling.PencilProducts.SingleRowCut
import AbcConjecture.Foundations.Preliminaries.Ends.Flip

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling

variable {A B ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (F : Flat)

private theorem mul_exp_pi_le_mul_exp_seven_for_cost {x R c G : ℝ} (hx : 0 ≤ x) (hR : 0 ≤ R) (hc : 0 ≤ c) (hG : 0 < G) :
    x * Real.exp (Real.pi * R * c / G) ≤ x * Real.exp (7 * R * c / G) := by
  have : Real.pi ≤ 7 := Real.pi_le_four.trans (by norm_num)
  gcongr

theorem ex_pencil_mul {s R G : ℝ} (hG : 0 < G) (b : κ → End A) (a : ι → End A) (m : Matrix κ ι ℚ) (b' : κ' → End B)
    (a' : ι' → End B) (m' : Matrix κ' ι' ℚ) (hR : 0 ≤ R) (hb : ∀ k, (b k).rad ≤ R) (ha : ∀ i, (a i).rad ≤ R)
    (hb' : ∀ k, (b' k).rad ≤ R) (ha' : ∀ i, (a' i).rad ≤ R) [Nonempty A] [Nonempty B] :
    let P := (pencil s (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m')).ex F G
    let Q := (pencil s b a m).ex F G * (pencil s b' a' m').ex F G
    Q ≤ P ∧ P ≤ Q * Real.exp (7 * R *
      (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ'))) / G) :=
  ⟨PencilProducts.mul_le_ex_pencil F b a m b' a' m' hG, (PencilProducts.ex_pencil_le_mul F b a m b' a' m' hG hR
    (fun k l => ((b k).norm_le_rad l).trans (hb k)) (fun i l => ((a i).norm_le_rad l).trans (ha i))
    (fun k l => ((b' k).norm_le_rad l).trans (hb' k)) fun i l => ((a' i).norm_le_rad l).trans (ha' i)).trans
    (mul_exp_pi_le_mul_exp_seven_for_cost (mul_nonneg (WeightedPlacedTensor.ex_nonneg ..) (WeightedPlacedTensor.ex_nonneg ..)) hR
      (add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)) hG)⟩

theorem ex_pair_mul (s G : ℝ) (t u : End A) (t' u' : End B) :
    (pair s (t.mul t') (u.mul u')).ex F G = (pair s t u).ex F G * (pair s t' u').ex F G :=
  PencilProducts.ex_pair_mul F s G t u t' u'
theorem ex_pencil_up (s G c d : ℝ) (b : κ → End A) (a : ι → End A) (m : Matrix κ ι ℚ) :
    (pencil s (fun k => (b k).up d) (fun i => (a i).up c) m).ex F G =
      Real.exp ((c + d) / G) * (pencil s b a m).ex F G := add_comm d c ▸ ex_pencil_up' F b a m d c
theorem ex_pair_pi {P : Type} [Fintype P] [DecidableEq P] {A : P → Type} [∀ p, Fintype (A p)] (s G : ℝ)
    (t u : ∀ p, End (A p)) :
    (pair s (End.pi t) (End.pi u)).ex F G = ∏ p, (pair s (t p) (u p)).ex F G := PencilProducts.ex_pair_pi F s G t u
theorem le_ex_pencil_pi {P : Type} [Fintype P] [DecidableEq P] (s : ℝ) {G : ℝ} (hG : 0 < G) (t : End A)
    (a : ι → End A) : (pencil s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (pencil s (fun _ : Unit => End.pi fun _ : P => t) (fun f : P → ι => End.pi fun p => a (f p))
        fun _ _ => 1).ex F G := PencilProducts.le_ex_pencil_pi F hG t a
theorem pair_cut_mid (s s' : ℝ) (t u : End A) :
    (pair (s + s') t u).Img ((pair s (End.plain A) u).mul ((pair s' t (End.plain A)).shift !₂[0, s])) :=
  PencilProducts.pair_cut_mid s s' t u

theorem pair_cut (s : ℝ) (τ u : End A) : (pair s τ u).Img ((pair s (End.plain A) u).mul
    ((pair 0 τ (End.plain A)).shift !₂[0, s])) := by
  simpa only [add_zero] using pair_cut_mid s 0 τ u

variable {S C R C' R' : Type} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)] [∀ σ, Fintype (ℬ σ)] {𝒰 : Filter S} [𝒰.NeBot]
  {s : ℝ} {u : C → ∀ σ, End (𝒜 σ)} {t : R → ∀ σ, End (𝒜 σ)} {u' : C' → ∀ σ, End (ℬ σ)} {t' : R' → ∀ σ, End (ℬ σ)}

theorem IsRk.mul (hs : 0 < s) {r : HeightedRankFunction C R} {r' : HeightedRankFunction C' R'} {r₂ : HeightedRankFunction (C × C') (R × R')} (h : IsRk F 𝒰 s u t r)
    (h' : IsRk F 𝒰 s u' t' r')
    (h₂ : IsRk F 𝒰 s (fun c σ => (u c.1 σ).mul (u' c.2 σ)) (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂)
    (hu : Shrinks 𝒰 u) (ht : Shrinks 𝒰 t) (hu' : Shrinks 𝒰 u') (ht' : Shrinks 𝒰 t')
    (hA : ∀ᶠ σ in 𝒰, Nonempty (𝒜 σ) ∧ Nonempty (ℬ σ))
    (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C') (m' : Matrix κ' ι' ℚ) :
    r₂.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = r.N b a m * r'.N b' a' m' := by
  obtain ⟨ρ, hρ, h0, ha, hb⟩ := PencilLaws.exists_radius₂ hu ht (fun i => (a i).c) fun k => (b k).c
  obtain ⟨ρ', hρ', h0', ha', hb'⟩ := PencilLaws.exists_radius₂ hu' ht' (fun i => (a' i).c) fun k => (b' k).c
  have hP := h₂ (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
    (Matrix.kroneckerMap (· * ·) m m')
  simp only [Tag.mul, mul_add, neg_add, ← EndAlg.up_mul_up] at hP
  have hQ := (h b a m).mul (h' b' a' m')
  refine NNReal.coe_injective (le_antisymm ?_ ?_)
  · refine le_of_tendsto_of_tendsto hP (PencilLaws.cost_tendsto_mul_exp_of_tendsto_zero (s := s) hQ (by simpa using hρ.add hρ')
      (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ')))) ?_
    filter_upwards [hA] with σ ⟨_, _⟩
    exact PencilProducts.ex_pencil_le_mul F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m (fun k => (t' (b' k).c σ).up (-(s * (b' k).h)))
      (fun i => (u' (a' i).c σ).up (s * (a' i).h)) m' hs (add_nonneg (h0 σ) (h0' σ))
      (fun k l => (hb σ k l).trans (le_add_of_nonneg_right (h0' σ)))
      (fun i l => (ha σ i l).trans (le_add_of_nonneg_right (h0' σ)))
      (fun k l => (hb' σ k l).trans (le_add_of_nonneg_left (h0 σ)))
      fun i l => (ha' σ i l).trans (le_add_of_nonneg_left (h0 σ))
  · refine le_of_tendsto_of_tendsto hQ hP ?_
    filter_upwards [hA] with σ ⟨_, _⟩
    exact PencilProducts.mul_le_ex_pencil F _ _ m _ _ m' hs

private theorem IsRk.belowR_of_beside (hs : 0 < s) {r : HeightedRankFunction C R} (h : IsRk F 𝒰 s u t r) {τ t₀ : R} {ρ : S → ℝ}
    (hρ : Tendsto ρ 𝒰 (𝓝 0)) (h0 : ∀ σ, 0 ≤ ρ σ) (hY : ∀ᶠ σ in 𝒰, ∃ Y : WeightedPlacedTensor, Y.T ≠ 0 ∧ Y.rv F ≤ 0 ∧
      (∀ v, ‖Y.y v‖ ≤ ρ σ) ∧ (t τ σ).Img (PencilProducts.beside (t t₀ σ) Y)) : r.BelowR τ t₀ := by
  intro ι κ _ _ b a m c
  have e (k : R) (σ) : (fun o : Option κ => (t (o.elim ⟨k, c⟩ b).c σ).up (-(s * (o.elim ⟨k, c⟩ b).h))) =
      fun o => o.elim ((t k σ).up (-(s * c))) fun k => (t (b k).c σ).up (-(s * (b k).h)) :=
    funext fun o => by cases o <;> rfl
  refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto (h _ a m)
    (PencilLaws.cost_tendsto_mul_exp_of_tendsto_zero (s := s) (h _ a m) hρ (Real.log 2)) ?_)
  filter_upwards [hY] with σ ⟨Y, hY, hv, hq, hi⟩
  rw [e, e]
  refine (PencilProducts.ex_pencil_row_cut F hi hY (h0 σ) hq hs ..).trans (mul_le_mul_of_nonneg_right
    ((pencil_img ?_ (fun _ => End.Img.refl _) m).ex_le F hs) (Real.exp_pos _).le)
  rintro (_ | k)
  exacts [(End.Img.refl _).up (add_le_of_nonpos_right hv), End.Img.refl _]

omit [𝒰.NeBot] in
private theorem eventually_beside {τ t₀ : R} (h₀ : ∀ᶠ σ in 𝒰, (End.plain _).Img (t t₀ σ))
    (hg : ∀ᶠ σ in 𝒰, (t τ σ).gain F ≤ 0) : ∀ᶠ σ in 𝒰, ∃ Y : WeightedPlacedTensor, Y.T ≠ 0 ∧ Y.rv F ≤ 0 ∧
      (∀ v, ‖Y.y v‖ ≤ (t τ σ).rad) ∧ (t τ σ).Img (PencilProducts.beside (t t₀ σ) Y) := by
  filter_upwards [h₀, hg] with σ h₀ hg
  obtain ⟨Y, hY, hv, hq, h⟩ := PencilProducts.exists_cut F (t τ σ) (t τ σ).rad_nonneg (t τ σ).norm_le_rad
  exact ⟨Y, hY, hv.trans_le hg, hq, h.trans (PencilProducts.beside_img h₀ Y)⟩

theorem IsRk.belowR (hs : 0 < s) {r : HeightedRankFunction C R} (h : IsRk F 𝒰 s u t r) (ht : Shrinks 𝒰 t) {τ t₀ : R}
    (h₀ : ∀ᶠ σ in 𝒰, (End.plain _).Img (t t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t τ σ).gain F ≤ 0) : r.BelowR τ t₀ :=
  h.belowR_of_beside F hs (ht τ) (fun σ => (t τ σ).rad_nonneg) (eventually_beside F h₀ hg)

theorem IsRk.belowR₁ (hs : 0 < s) {u₂ : C → ∀ σ, End (𝒜 σ × ℬ σ)} {r₂ : HeightedRankFunction C (R × R')}
    (h : IsRk F 𝒰 s u₂ (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : Shrinks 𝒰 t) {τ t₀ : R}
    (h₀ : ∀ᶠ σ in 𝒰, (End.plain _).Img (t t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t τ σ).gain F ≤ 0) (k : R') :
    r₂.BelowR (τ, k) (t₀, k) :=
  h.belowR_of_beside F hs (ht τ) (fun σ => (t τ σ).rad_nonneg) ((eventually_beside F h₀ hg).mono
    fun _ ⟨Y, hY, hv, hq, hi⟩ => ⟨Y, hY, hv, hq, (hi.mul (End.Img.refl _)).trans (PencilProducts.beside_mul_img ..)⟩)
theorem IsRk.belowR₂ (hs : 0 < s) {u₂ : C → ∀ σ, End (𝒜 σ × ℬ σ)} {r₂ : HeightedRankFunction C (R × R')}
    (h : IsRk F 𝒰 s u₂ (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : Shrinks 𝒰 t') {τ t₀ : R'}
    (h₀ : ∀ᶠ σ in 𝒰, (End.plain _).Img (t' t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t' τ σ).gain F ≤ 0) (k : R) :
    r₂.BelowR (k, τ) (k, t₀) :=
  h.belowR_of_beside F hs (ht τ) (fun σ => (t' τ σ).rad_nonneg) ((eventually_beside F h₀ hg).mono
    fun _ ⟨Y, hY, hv, hq, hi⟩ => ⟨Y, hY, hv, hq, ((End.Img.refl _).mul hi).trans (PencilProducts.mul_beside_img ..)⟩)

theorem TwoSided.BelowR.of_flip {r : HeightedRankFunction C R} {u u₀ : C} (h : r.flip.BelowR u u₀) : r.BelowC u u₀ := by
  intro ι κ _ _ b a m c
  simpa only [EndAlg.flip_flip_N] using EndAlg.belowC_flip h b a m c

end AbcFoundations.Tiling
