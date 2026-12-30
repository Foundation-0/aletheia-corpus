import PCurvature.Hull.Use.One
import PCurvature.Hull.Use.Almost

noncomputable section
namespace PCurvatureTheory.Hull
open Filter NumberField Module Real Submodule
open Fintype (card)

variable {F : Type} [Field F] [NumberField F] {m σ Λ : Type} {ι : F →+* ℂ} [Fintype m] [Fintype σ] [DecidableEq σ] [Fintype Λ] {a a' ε : ℝ}
  {𝓕 : Filter ℕ} {w : ℕ} {Z Z' : (F ≃ₐ[ℚ] F) → ∀ N, Submodule F (Jet m σ (w * N) F)} {S : (F ≃ₐ[ℚ] F) × ℕ → Set (m → MvPolynomial σ ℂ)}

variable (ι 𝓕 w Z Z') in
def Between : Prop := ∀ ε > 0, ∃ (B : Box m σ) (A : B.I → B.J → F) (L a a' : ℝ), a < a' ∧ ∀ τ : F ≃ₐ[ℚ] F, ∀ᶠ N : ℕ in 𝓕,
  Almost (ε * N ^ card σ) (Z τ N) (B.hull ι (fun i j => τ (A i j)) w L a N) ∧ Almost (ε * N ^ card σ) (B.hull ι (fun i j => τ (A i j)) w L a' N) (Z' τ N)

theorem Boxed.between (h : Boxed (.conj ι) S) (w L) (ha : a < a') :
    Between ι atTop w (fun τ N => hullOf ι (S (τ, N)) w L a N) fun τ N => hullOf ι (S (τ, N)) w L a' N := fun ε hε => by
  obtain ⟨P, hP, le, ge⟩ := h
  obtain ⟨B, A, e⟩ := hP.exists_box
  have (x : (Scale.conj ι).coeffs) : ∃ y, ∀ t, x.1 t = ι (t.1 y) := x.2.imp fun _ e => congrFun e.symm
  choose y hy using this
  obtain ⟨a₁, h₁, ha⟩ := exists_between ha
  obtain ⟨a₂, h₂, ha⟩ := exists_between ha
  refine ⟨B, fun i j => y (A i j), L, a₁, a₂, h₂, fun τ => ?_⟩
  filter_upwards [eventually_comap.1 (e.and ((le.hull_le ι w L h₁).and (ge.hull_le ι w L ha)))] with N h
  obtain ⟨e, le, ge⟩ := h (τ, N) rfl
  simp only [hy] at e
  rw [Box.hull, Box.hull, (e _).1, ← (e _).2]
  exact ⟨.of_le le (by positivity), .of_le ge (by positivity)⟩

theorem Geometric.between (h : Geometric ι 𝓕 w Z) (top : 𝓕 ≤ atTop) : Between ι 𝓕 w Z Z := fun ε hε => by
  obtain ⟨S, hS, L, a, a', ha, h⟩ := h _ (half_pos hε)
  obtain ⟨B, A, L', b, b', hb, H⟩ := hS.between w L ha _ (half_pos hε)
  refine ⟨B, A, L', b, b', hb, fun τ => ?_⟩
  filter_upwards [h τ, top (H τ)] with N h H using ⟨(h.1.trans H.1).mono (by linarith), (H.2.trans h.2).mono (by linarith)⟩

namespace Between
variable [IsGalois ℚ F] (K : TheoremK) (hι : ¬ComplexEmbedding.IsReal ι) [Nonempty σ] (hZ : Between ι 𝓕 w Z Z')
include K hι hZ

theorem rank_le (top : 𝓕 ≤ atTop) (τ ρ : F ≃ₐ[ℚ] F) (f : Matrix Λ m F) (hε : 0 < ε) : ∀ᶠ N : ℕ in 𝓕,
    finrank F ((Z ρ N).map (onJets f _).mulVecLin) ≤ finrank F ((Z' (τ * ρ) N).map (onJets (f.map τ) _).mulVecLin) + ε * (N : ℝ) ^ card σ := by
  have pos : 0 < ε / 3 := by positivity
  obtain ⟨B, A, L, a, a', ha, h⟩ := hZ _ pos
  obtain ⟨⟨d, hd⟩, int⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 F)) fun x : Λ × m => f x.1 x.2
  choose g hg using int
  have hd : (d : F) ≠ 0 := by simpa using hd
  have e {f f' : Matrix Λ m F} {c : F} (hc : c ≠ 0) (e : ∀ i j, f' i j = c * f i j) (W) (Y : Submodule F (Jet m σ W F)) :
      Y.map (onJets f' W).mulVecLin = Y.map (onJets f W).mulVecLin := by
    obtain rfl : f' = c • f := Matrix.ext e
    rw [← Y.map_smul (onJets f W).mulVecLin c hc, show onJets (σ := σ) (c • f) W = c • onJets f W from Matrix.blockDiagonal_smul c fun _ => f]
    exact congrArg Y.map (LinearMap.ext (Matrix.smul_mulVec c _))
  filter_upwards [h ρ, h (τ * ρ), top ((K F ι hι m σ).2.1 B (fun i j => ρ (A i j)) w L a a' ha τ Λ (.of fun i j => g (i, j)) _ pos).1] with N h h' H
  rw [e (f := f) (f' := .map _ RingOfIntegers.val) hd (by exact fun i j => hg (i, j)) _ (B.hull ι _ w L a N),
    e (f := f.map τ) (f' := .map _ RingOfIntegers.val) (c := τ d) (by simpa using hd)
      (by exact fun i j => (congrArg τ (hg (i, j))).trans (map_mul τ (d : F) _)) _ (B.hull ι _ w L a' N)] at H
  have a := (h.1.map (onJets f _).mulVecLin).finrank_le
  have b := (h'.2.map (onJets (f.map τ) _).mulVecLin).finrank_le
  exact (a.trans (add_le_add (H.trans (add_le_add b le_rfl)) le_rfl)).trans (by linarith)

theorem length_le (top : 𝓕 ≤ atTop) (τ ρ : F ≃ₐ[ℚ] F) (f : Matrix Λ m (𝓞 F)) {𝔞 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (c : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in 𝓕,
    Hull.length (𝔞 ^ ⌊c * N⌋₊) (onJets f _) (Z ρ N) ≤ Hull.length (𝔞 ^ ⌊c * N⌋₊) (onJets (f.map (τ • ·)) _) (Z' (τ * ρ) N) + ε * N ^ (card σ + 1) := by
  have pos : 0 < ε / 3 := by positivity
  obtain ⟨δ, hδ, lt⟩ := exists_pos_mul_lt pos (finrank ℚ F * |c| * log 𝔞.absNorm)
  obtain ⟨B, A, L, a, a', ha, h⟩ := hZ δ hδ
  filter_upwards [h ρ, h (τ * ρ), top (((K F ι hι m σ).2.1 B (fun i j => ρ (A i j)) w L a a' ha τ Λ f _ pos).2 𝔞 h𝔞 c)] with N h h' H
  have : δ * N ^ card σ * finrank ℚ F * log (𝔞 ^ ⌊c * N⌋₊).absNorm ≤ ε / 3 * N ^ (card σ + 1) := by
    have le : (⌊c * N⌋₊ : ℝ) ≤ |c| * N := le_trans (by gcongr; exact le_abs_self c) (Nat.floor_le (by positivity))
    grw [map_pow, Nat.cast_pow, log_pow, le, ← lt]; ring_nf; rfl
  have a := h.1.length_le (pow_ne_zero ⌊c * N⌋₊ h𝔞) (onJets f _)
  have b := h'.2.length_le (pow_ne_zero ⌊c * N⌋₊ h𝔞) (onJets (f.map (τ • ·)) _)
  exact (a.trans (add_le_add (le_trans H (add_le_add b le_rfl)) le_rfl)).trans (by linarith)

theorem lucas {𝒰 : Ultrafilter ℕ} (top : (𝒰 : Filter ℕ) ≤ atTop) (ρ : F ≃ₐ[ℚ] F) (hε : 0 < ε) : ∃ h > (0 : ℝ),
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ 𝔭 : Ideal (𝓞 F), 𝔭.IsPrime → ↑p ∈ 𝔭 → ∀ φ : F ≃ₐ[ℚ] F, (∀ x : 𝓞 F, φ • x - x ^ p ∈ 𝔭) →
    ∀ t > (0 : ℝ), Tendsto (fun N : ℕ => ⌊t * N⌋₊) 𝒰 𝓕 → Tendsto (fun N : ℕ => p * ⌊t * N⌋₊) 𝒰 𝓕 → ∀ᶠ N : ℕ in 𝒰,
      let n := ⌊t * N⌋₊
      Congruent (𝔭 ^ ⌊h * n⌋₊) (ε * (p * n) ^ card σ) (lucas p φ (Z ρ n) _) (Z' (φ * ρ) (p * n)) ∧
      Congruent (𝔭 ^ ⌊h * n⌋₊) (ε * (p * n) ^ card σ) (Z (φ * ρ) (p * n)) (lucas p φ (Z' ρ n) _) := by
  have pos : 0 < ε / 3 := by positivity
  obtain ⟨B, A, L, a, a', ha, near⟩ := hZ _ pos
  obtain ⟨h, hh, H⟩ := (K F ι hι m σ).2.2 𝒰 top B (fun i j => ρ (A i j)) w L a a' ha _ pos
  refine ⟨h, hh, H.mono fun p H hp 𝔭 h𝔭 mem φ hφ t ht low high => ?_⟩
  filter_upwards [H hp 𝔭 h𝔭 mem φ hφ t ht, low.eventually (near ρ), high.eventually (near (φ * ρ))] with N H low high
  refine ⟨(((low.1.lucas p φ _).congruent.comp H.1).comp high.2.congruent).weaken ?_,
    ((high.1.congruent.comp H.2).comp (low.2.lucas p φ _).congruent).weaken ?_⟩ <;> push_cast <;> ring_nf <;> rfl

end Between

end PCurvatureTheory.Hull
