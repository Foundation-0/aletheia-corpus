import PCurvature.Monodromy.PolynomialBodies

noncomputable section
namespace PCurvatureTheory.Monodromy
open Hull Filter Real MvPolynomial Module NumberField
open Fintype (card)
variable {F ξ σ Λ κ m : Type} [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] [Fintype Λ] [Fintype κ] [Fintype m] {ι : F →+* ℂ}

def Short (r : ℝ) (v : κ → F) : Prop := ∃ D : ℕ, 0 < D ∧ D ≤ r ∧ Low r ((D : F) • v)

theorem low_iff {r : ℝ} {v : κ → F} : Low r v ↔ (∀ k, IsIntegral ℤ (v k)) ∧ ∀ (φ : F →+* ℂ) k, ‖φ (v k)‖ ≤ r := by
  rw [forall_comm]; simp [Low, house, forall_and, pi_norm_le_iff_of_nonempty]

theorem Short.tens {W : ℕ} {r : ℝ} {u : σ → Fin W → F} (h : ∀ s, Short r (u s)) : Short (r ^ card σ) (tens u) := by
  choose D pos le low using h
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine ⟨∏ s, D s, Finset.prod_pos fun s _ => pos s, by push_cast; gcongr with s; exact le s, fun k => ?_⟩
  rw [Nat.cast_prod, ← tens_smul]
  simp only [low_iff] at low
  refine (low_iff (v := Monodromy.tens fun s => (D s : F) • u s)).2 ⟨fun k => .prod _ fun s _ => (low s).1 _, fun φ k => ?_⟩ k
  simp only [Monodromy.tens, map_prod, norm_prod]
  gcongr with s; exact (low s).2 φ _

theorem Short.mem_hull {v : κ → F} {N : ℕ} {b e L : ℝ} {S : Set (κ → ℂ)} (hv : Short (exp (b * N)) v) (he : 0 ≤ e)
    (h : Close {x | Combo S (exp (e * N)) x} (exp (-L * N)) (ι ∘ v)) : v ∈ hull ι (conv S) L (b + e) N := by
  obtain ⟨D, pos, le, low⟩ := hv
  obtain ⟨x, hx, h⟩ := h.smul (D : ℂ)
  refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := F).2 pos.ne')).1 (Submodule.subset_span
    ⟨fun k => ⟨(low k).1, (low k).2.trans (exp_le (by linarith))⟩, _, (Combo.smul ((exp ((b + e) * N))⁻¹ : ℝ) hx).mono ?_, ?_⟩)
  · rw [Complex.norm_real, norm_inv, norm_of_nonneg (exp_nonneg _), inv_mul_le_one₀ (exp_pos _), Complex.norm_natCast]
    exact mul_le_exp le le_rfl
  rw [Complex.coe_smul, smul_inv_smul₀ (exp_ne_zero _), show ι ∘ ((D : F) • v) = (D : ℂ) • ι ∘ v by ext; simp]
  rw [Complex.norm_natCast] at h
  exact h.trans (mul_le_exp le le_rfl)

namespace Approx
variable {A A' : Approx ξ ι} {𝒰 : Ultrafilter ℕ} {c : Λ → ℕ → ℂ} {z : ξ → ℂ} {w : ℕ}

variable (A 𝒰 c z) in
structure Coords (Q : ℕ → Λ → (σ → A.X) → F) : Prop where
  top : (𝒰 : Filter ℕ) ≤ atTop
  orthogonal : Orthogonal 𝒰 ι c
  size : ∀ᶠ N : ℕ in 𝒰, ∀ l, exp (-1 * N) ≤ ‖c l N‖ ∧ ‖c l N‖ ≤ exp (1 * N)
  small (l μ) : Hull.Small 𝒰 (Q · l μ)
  value (L : ℝ) : ∀ᶠ N : ℕ in 𝒰, ∀ μ, ‖eval₂ ι z (A.pp σ μ) - ∑ l, c l N * ι (Q N l μ)‖ ≤ exp (-L * N)

variable (A) in
def polys (Q : ℕ → m → (σ → A.X) → F) (N : ℕ) : Set (m → MvPolynomial σ ℂ) :=
  (fun f i => ∑ μ, ι (Q N i μ) • ∏ s, Polynomial.toMvPolynomial s (f s (μ s))) '' Set.univ.pi fun _ : σ => A.S N

theorem boxed_polys (top : (𝒰 : Filter ℕ) ≤ atTop) {Q : ℕ → m → (σ → A.X) → F} (h : ∀ i μ, Hull.Small 𝒰 (Q · i μ)) :
    Boxed (.small ι top) (A.polys Q) := by
  simpa only [Set.image_image] using!
    (Boxed₁.prod fun _ : σ => A.boxed 𝒰 top).image (fun N i μ => ι (Q N i μ)) fun i μ => Scale.mem_small ι top (h i μ)

variable {Q : ℕ → Λ → (σ → A.X) → F} {Q' : ℕ → Λ → (σ → A'.X) → F} {C : ℝ}

variable (σ) in
theorem Bounded.pair (h : A.Bounded w C) : ∀ᶠ N : ℕ in atTop, ∀ f : σ → _, (∀ s, f s ∈ A.S N) → ∀ (v : _ → ℂ) (a : ℝ), (∀ μ, ‖v μ‖ ≤ exp (a * N)) →
    ‖pair (w * N) f v‖ ≤ exp ((card σ * C + 1 + a) * N) := by
  filter_upwards [h.coord σ, const_le (card (σ → A.X))] with N h hN f hf v a hv
  refine (pi_norm_le_iff_of_nonneg (exp_nonneg _)).2 fun k => (norm_sum_le_card (x := exp ((card σ * C + a) * N)) fun μ => ?_).trans (mul_le_exp hN le_rfl)
  rw [norm_smul]; exact mul_le_exp ((norm_le_pi_norm _ μ).trans (h f hf k)) (hv μ)

theorem Coords.pair (h : A.Coords 𝒰 c z Q) (hC : A.Bounded w C) (L : ℝ) : ∀ᶠ N : ℕ in 𝒰, ∀ f : σ → _, (∀ s, f s ∈ A.S N) →
    ‖pair (w * N) f (A.vals σ (aeval z)) - ∑ l, c l N • pair (w * N) f fun μ => ι (Q N l μ)‖ ≤ exp (-L * N) := by
  filter_upwards [h.top (hC.pair σ), h.value (card σ * C + 1 + L)] with N b h f hf
  simp only [← map_smul, ← map_sum, ← map_sub]
  exact (b f hf _ (-(card σ * C + 1 + L)) fun μ => by simpa [vals] using h μ).trans (exp_le (by linarith))

variable (A Q w) in
def hull (L a : ℝ) (N : ℕ) : Submodule F (Jet Unit σ (w * N) F) := Hull.hull ι (conv (A.body w N fun l μ => ι (Q N l μ))) L a N

variable [Nonempty σ] {Y : ℕ → Set (PowerSeries F)} {L L' a : ℝ}

theorem Coords.mem_hull (h : A.Coords 𝒰 c z Q) (hC : A.Bounded w C) (hY : ∀ᶠ N : ℕ in atTop, ∀ y ∈ Y N, Short (exp (a * N)) (cut (w * N) y))
    (reach : A.Reaches (aeval z) w L' (PowerSeries.map ι '' Y ·)) (h₀ : 0 ≤ L') (hL : card σ * (C + 4) + L + 2 ≤ L') :
    ∀ᶠ N : ℕ in 𝒰, ∀ y : σ → _, (∀ s, y s ∈ Y N) → (tens fun s => cut _ (y s)) ∈ A.hull w Q L (card σ * a + (card σ + 2)) N := by
  filter_upwards [h.top hY, h.top (reach.tens σ hC h₀), h.size, h.pair hC (card σ + L + 1), h.top (const_le (card Λ)),
    h.top (eventually_ge_atTop 1)] with N hY reach size value hΛ hN y hy
  refine Short.mem_hull (by rw [mul_assoc, exp_nat_mul]; exact .tens fun s => hY _ (hy s)) (by positivity) ?_
  obtain ⟨x, hx, le⟩ := reach _ fun s => ⟨_, hy s, rfl⟩
  rw [show ι ∘ tens (fun s => cut (w * N) (y s)) = tens fun s => cut _ ((y s).map ι) by ext; simp [tens, cut]]
  refine (((Close.combo' .id hx (exp_nonneg (2 * N)) (exp_nonneg (-(card σ + L + 1) * N)) ?_).of_norm_le le).mono
    (add_le_exp hN le_rfl (mul_le_exp le_rfl le_rfl le_rfl))).subset fun _ h => Combo.mono h (mul_le_exp le_rfl le_rfl)
  rintro _ ⟨o, ho, f, hf, rfl⟩
  refine ((Close.smul ⟨_, ?_, value f hf⟩ o).mono (mul_le_of_le_one_left (exp_nonneg _) ho)).subset
    fun _ h => Combo.mono h (mul_le_of_le_one_left (exp_nonneg _) ho)
  refine (Combo.sum _ fun l _ => (Combo.mem (by exact ⟨l, f, hf, rfl⟩)).smul (c l N)).mono (le_trans ?_ (mul_le_exp (b := 1) hΛ le_rfl))
  simpa using Finset.sum_le_sum (s := .univ) fun l _ => (size l).2

theorem Coords.near [IsGalois ℚ F] (K : TheoremK) (hι : ¬ComplexEmbedding.IsReal ι) (h : A.Coords 𝒰 c z Q) (h' : A'.Coords 𝒰 c z Q') (hC : A'.Bounded w C)
    (mem : ∀ᶠ N : ℕ in 𝒰, ∀ y : σ → _, (∀ s, y s ∈ Y N) → (tens fun s => cut _ (y s)) ∈ A.hull w Q L a N)
    (inside : A'.Inside (aeval z) w L' (PowerSeries.map ι '' Y ·)) {R ε : ℝ} (h₀ : 0 ≤ L') (hL : card σ * (C + 3) + R + 4 ≤ L') (hε : 0 < ε) :
    ∀ᶠ N : ℕ in 𝒰, Near ι (A'.body w N fun l μ => ι (Q' N l μ)) (A.hull w Q L (a + 1) N) (exp (-R * N)) (ε * N ^ card σ) := by
  have e a N : hullOf ι (⋃ l, A.polys (fun N (_ : Unit) => Q N l) N) w L a N = A.hull w Q L a N := by
    unfold hullOf hull; congr 2; ext; simp [polys, body, Set.image_iUnion, Set.image_image, jet_pair]
  have := Boxed.part_one K hι (.iUnion fun l => boxed_polys (Q := fun N (_ : Unit) => Q N l) h.top fun _ => h.small l)
    (boxed_polys (Q := fun N (l : Λ × Unit) => Q' N l.1) h.top fun l => h'.small l.1) h.orthogonal (w := w) (L := L) (lt_add_one a)
    (show R + 1 < R + 2 by simp) (fun δ hδ => ?_) hε
  · filter_upwards [this, h.size] with N near size
    rw [e] at near
    convert near.combo (s := exp (1 * N)) (exp_nonneg _) ?_ using 1
    · rw [← exp_add]; ring_nf
    rintro _ ⟨l, f, hf, rfl⟩
    have pos := (exp_pos _).trans_le (size l).1
    rw [← inv_smul_smul₀ (norm_pos_iff.1 pos) (Monodromy.pair _ _ _)]
    refine ((Combo.mem (by exact Set.mem_iUnion.2 ⟨l, _, ⟨f, fun s _ => hf s, rfl⟩, by simp only [jet_pair]⟩)).smul _).mono ?_
    simpa [exp_neg] using inv_anti₀ (exp_pos _) (size l).1
  filter_upwards [mem, h.top (inside.tens σ hC h₀), h'.pair hC (R + 3), h.top (eventually_ge_atTop 1)] with N mem inside value hN
  refine ⟨⊥, by simp only [finrank_bot, Nat.cast_zero]; positivity, ?_⟩
  rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
  simp only [jet_pair, e, sup_bot_eq]
  replace hf s := hf s trivial
  refine (((inside f hf).of_norm_le ((norm_sub_rev ..).trans_le (value f hf))).mono (add_le_exp hN le_rfl le_rfl)).subset (Submodule.span_mono ?_)
  rintro _ ⟨y, hy, rfl⟩
  choose u hu e using hy
  exact ⟨_, mem u hu, by ext; simp [tens, cut, ← e]⟩

end Approx
end PCurvatureTheory.Monodromy
