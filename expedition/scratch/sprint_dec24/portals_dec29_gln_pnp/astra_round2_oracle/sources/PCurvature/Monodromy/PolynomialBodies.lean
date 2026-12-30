import PCurvature.Monodromy.SeriesProducts
import PCurvature.Monodromy.Scales.Defs

noncomputable section
namespace PCurvatureTheory.Monodromy
open Hull Filter Real MvPolynomial Module
open Fintype (card)
variable {F ξ σ Λ R : Type} [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] [NormedCommRing R] [NormedAlgebra ℂ R] {ι : F →+* ℂ}

variable (ι ξ) in
structure Approx where
  X : Type
  [fintype : Fintype X]
  p : X → MvPolynomial ξ F
  S : ℕ → Set (X → Polynomial ℂ)
  boxed (𝒰 : Filter ℕ) (top : 𝒰 ≤ atTop) : Boxed₁ (.small ι top) S

namespace Approx
attribute [instance] fintype
variable (A : Approx ξ ι) (θ : MvPolynomial ξ ℂ →ₐ[ℂ] R)

def val (x : A.X) : R := θ (map ι (A.p x))

variable (σ) in
def pp (μ : σ → A.X) : MvPolynomial ξ F := ∏ s, A.p (μ s)

variable (σ) in
def vals (μ : σ → A.X) : R := θ (map ι (A.pp σ μ))

def body (w N : ℕ) (Q : Λ → (σ → A.X) → ℂ) : Set (Jet Unit σ (w * N) ℂ) :=
  {x | ∃ l f, (∀ s, f s ∈ A.S N) ∧ pair (w * N) f (Q l) = x}

def Bounded (w : ℕ) (C : ℝ) : Prop := 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ f ∈ A.S N, ∀ x, ∀ k < w * N, ‖(f x).coeff k‖ ≤ exp (C * N)

def Reaches (w : ℕ) (L : ℝ) (Y : ℕ → Set (PowerSeries R)) : Prop := ∀ᶠ N : ℕ in atTop, ∀ y ∈ Y N,
  Close {x | Combo {v | ∃ o : R, ‖o‖ ≤ 1 ∧ ∃ f ∈ A.S N, v = o • ev (w * N) f (A.val θ)} (exp (1 * N)) x} (exp (-L * N)) (cut _ y)

def Inside (w : ℕ) (L : ℝ) (Y : ℕ → Set (PowerSeries R)) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ f ∈ A.S N, Close (E := Fin (w * N) → R) (Submodule.span ℂ (cut (w * N) '' Y N)) (exp (-L * N)) (ev (w * N) f (A.val θ))

variable (σ) in
def Thin (rel : Set (MvPolynomial ξ F)) (d ν B w : ℕ) (G ε : ℝ) : Prop :=
  ∃ δ > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ ζ : MvPolynomial ξ ℂ →ₐ[ℂ] Matrix (Fin ν) (Fin ν) (MvPolynomial (Fin d) ℂ), (∀ h ∈ rel, ζ (map ι h) = 0) →
    (∀ s i j, (ζ (.X s) i j).totalDegree ≤ B ∧ ∀ α, ‖(ζ (.X s) i j).coeff α‖ ≤ exp (δ * N)) →
    ∃ E : Submodule ℂ (Jet Unit σ (w * N) ℂ), finrank ℂ E ≤ ε * (w * N) ^ card σ ∧ ∀ t : Fin d → ℂ, ‖t‖ ≤ 1 → ∀ f : σ → _, (∀ s, f s ∈ A.S N) →
      ∀ a b : σ → Fin ν, Close E (exp (-G * N)) (tens fun s => ev (w * N) (f s) fun x => eval t (ζ (map ι (A.p x)) (a s) (b s)))

variable {A θ} {w : ℕ} {C L : ℝ} {Y : ℕ → Set (PowerSeries R)}

theorem tens_val {W} (f : σ → A.X → Polynomial ℂ) : tens (fun s => ev W (f s) (A.val θ)) = pair W f (A.vals σ θ) := by
  rw [tens_ev]; congr; ext; simp [val, vals, pp]

theorem Bounded.ev (h : A.Bounded w C) (v : A.X → R) : ∀ᶠ N : ℕ in atTop, ∀ f ∈ A.S N, ‖ev (w * N) f v‖ ≤ exp ((C + 2) * N) := by
  filter_upwards [h.2, const_le (card A.X), const_le ‖v‖] with N h a b f hf
  refine (pi_norm_le_iff_of_nonneg (exp_nonneg _)).2 fun k => (norm_sum_le_card (x := exp ((C + 1) * N)) fun x => ?_).trans (mul_le_exp a le_rfl)
  rw [norm_smul]; exact mul_le_exp (h f hf x k k.2) ((norm_le_pi_norm v x).trans b)

variable (σ) in
theorem Bounded.coord (h : A.Bounded w C) :
    ∀ᶠ N : ℕ in atTop, ∀ f : σ → _, (∀ s, f s ∈ A.S N) → ∀ k, ‖coord (W := w * N) f k‖ ≤ exp (card σ * C * N) := by
  filter_upwards [h.2] with N h f hf k
  refine (pi_norm_le_iff_of_nonneg (exp_nonneg _)).2 fun μ => le_trans ?_ (pow_le_exp le_rfl _)
  rw [Monodromy.coord, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with s; exact h _ (hf s) _ _ (k.2 s).2

variable [Nonempty σ]

variable (σ) in
theorem Reaches.tens (h : A.Reaches θ w L Y) (hC : A.Bounded w C) (hL : 0 ≤ L) : ∀ᶠ N : ℕ in atTop, ∀ y : σ → _, (∀ s, y s ∈ Y N) →
    Close {x | Combo {v | ∃ o : R, ‖o‖ ≤ 1 ∧ ∃ f, (∀ s, f s ∈ A.S N) ∧ v = o • pair (w * N) f (A.vals σ θ)} (exp (card σ * N)) x}
      (exp ((1 + card σ * (C + 4) - L) * N)) (tens fun s => cut _ (y s)) := by
  filter_upwards [h, hC.ev (A.val θ), const_le (card σ), eventually_ge_atTop 1] with N h b hn hN y hy
  choose x hx le using fun s => h _ (hy s)
  refine ⟨Monodromy.tens x, (combo_multilinear (tensMap σ R _) (exp_nonneg _) (fun x hx => ?_) hx).mono (by simp [exp_nat_mul]), ?_⟩
  · choose o ho f hf e using hx
    refine ⟨∏ s, o s, (Finset.norm_prod_le' _ Finset.univ_nonempty _).trans ?_, f, hf, ?_⟩
    · rw [← Finset.prod_const_one (s := (.univ : Finset σ))]; gcongr with s; exact ho s
    · rw [← tens_val, ← tens_smul, funext e]; rfl
  rw [norm_sub_rev]
  refine (norm_tens_sub (C := C + 3) hN hn (by linarith [hC.1]) hL (fun s => ?_) fun s => norm_sub_rev (x s) _ ▸ le s).trans (exp_le (by linarith))
  refine (Combo.norm_le (hx s) .id (exp_nonneg ((C + 2) * N)) ?_).trans (mul_le_exp le_rfl le_rfl)
  rintro _ ⟨o, ho, f, hf, rfl⟩
  exact (norm_smul_le o _).trans ((mul_le_of_le_one_left (norm_nonneg _) ho).trans (b f hf))

theorem _root_.PCurvatureTheory.Monodromy.eventually_combo {V : Type} [AddCommGroup V] [Module ℂ V] {S : Set V} {x : V} (h : x ∈ Submodule.span ℂ S) :
    ∀ᶠ r in atTop, Combo S r x := by
  obtain ⟨n, c, v, rfl⟩ := Submodule.mem_span_set'.1 h
  exact (eventually_ge_atTop _).mono fun r => (Combo.sum .univ fun i _ => (Combo.mem (v i).2).smul (c i)).mono

variable (σ) in
theorem Inside.tens (h : A.Inside θ w L Y) (hC : A.Bounded w C) (hL : 0 ≤ L) : ∀ᶠ N : ℕ in atTop, ∀ f : σ → _, (∀ s, f s ∈ A.S N) →
    Close (E := Jet Unit σ (w * N) R) (Submodule.span ℂ {v | ∃ y : σ → _, (∀ s, y s ∈ Y N) ∧ v = tens fun s => cut (w * N) (y s)})
      (exp ((1 + card σ * (C + 3) - L) * N)) (pair (w * N) f (A.vals σ θ)) := by
  filter_upwards [h, hC.ev (A.val θ), const_le (card σ), eventually_ge_atTop 1] with N h b hn hN f hf
  choose x hx le using fun s => h _ (hf s)
  obtain ⟨r, hr, hx⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun s => eventually_combo (hx s))).exists
  refine ⟨Monodromy.tens x, combo_mem (combo_multilinear (tensMap σ R _) hr (fun x hx => ?_) hx), ?_⟩
  · choose y hy e using hx
    exact Submodule.subset_span ⟨y, hy, by simp only [e]; rfl⟩
  rw [← tens_val]
  exact (norm_tens_sub hN hn (by linarith [hC.1]) hL (fun s => b _ (hf s)) le).trans (exp_le (by linarith))

theorem Thin.near {rel d ν B G ε} (h : A.Thin σ rel d ν B w (G + 2) ε) : ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∀ᶠ N : ℕ in atTop, ∀ (Λ : Type) (Q : Λ → _),
    FromFamily (fun μ => map ι (A.pp σ μ)) (map ι '' rel) d ν B (exp (δ * N)) Q → Near ι (A.body w N Q) ⊥ (exp (-G * N)) (ε * (w * N) ^ card σ) := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨min δ 1, by positivity, min_le_right .., ?_⟩
  filter_upwards [h, const_le (ν ^ card σ)] with N h hN Λ Q ⟨ζ, hr, hB, hQ⟩
  obtain ⟨E, hE, h⟩ := h ζ (by simpa using hr) fun s i j => (hB s i j).imp_right fun h α => (h α).trans (exp_le (min_le_left ..))
  refine ⟨E, hE, ?_⟩
  rintro _ ⟨l, f, hf, rfl⟩
  refine ((Close.combo (I := E) (pair (w * N) f) (hQ l) (exp_nonneg ((-G - 1) * N)) ?_).mono
    (mul_le_exp (exp_le (min_le_right ..)) le_rfl)).subset fun _ => Submodule.mem_sup_right
  rintro _ ⟨t, ht, i, j, rfl⟩
  refine (Close.combo (pair (w * N) f) (combo_entries (((eval t).mapMatrix.comp ζ.toRingHom).comp (map ι)).toMonoidHom A.p .univ i j)
    (exp_nonneg (-(G + 2) * N)) ?_).mono (mul_le_exp hN le_rfl)
  rintro _ ⟨a, b, rfl⟩
  simpa [tens_ev] using h t ht f hf a b

end Approx
end PCurvatureTheory.Monodromy
