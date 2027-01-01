import Ising.PaperII.Arithmetic.Supports.Main
import Ising.PaperII.Pressure.Truncation.Append
import Ising.PaperII.Arithmetic.SpinReversal.Reduce
import Ising.PaperII.DifferentialAlgebra.Layers.Gap
import Ising.PaperII.DifferentialAlgebra.Closure.Classes

set_option autoImplicit false

/-!
# Paper II, appendices A, C, G, I: translations, traces, axes, convexity, composition

Short assertions of the running text and steps of proofs. Statements and proofs by the independent
auditor of 2026-12-16, who compared every sentence of the appendices with the library. Each
docstring names the passage.
-/

namespace Ising3D

universe u

open Filter Topology Polynomial

/-- (Appendix A, l.162-164) "coincident placements would have the same lift rooted at the origin,
giving a nonzero translation preserving a finite set" (a contradiction): a translation that
preserves a nonempty finite set of `ℤ^d` is zero. -/
theorem p2X_translation_free {d : ℕ} (A : Finset (Fin d → ℤ)) (hA : A.Nonempty) (a : Fin d → ℤ)
    (h : A.image (· + a) = A) : a = 0 := by
  funext i
  have h1 := p2J_lo_add A hA a i
  rw [h] at h1
  simp only [Pi.zero_apply]
  omega

/-- (Appendix C, l.64-65) "Every order therefore contributes to the constant term of the pressure
after subtraction of `3K`": the term `ξ₀^n B_n(y)/n` at `y = 0` (`ξ₀ = 1/4`) is `binom(2n,
n)/(2n 4^n)`, which is positive. -/
theorem p2X_constant_term_positive (n : ℕ) (hn : 1 ≤ n) :
    ((1 - (0 : ℝ)) / 4) ^ n * aeval (0 : ℝ) (exAE_B n) / n =
        1 / 2 * (1 / (n * 4 ^ n) * (Nat.choose (2 * n) n : ℝ)) ∧
      0 < ((1 - (0 : ℝ)) / 4) ^ n * aeval (0 : ℝ) (exAE_B n) / n := by
  have h1 : ((1 - (0 : ℝ)) / 4) ^ n * aeval (0 : ℝ) (exAE_B n) / n =
      1 / 2 * (1 / (n * 4 ^ n) * (Nat.choose (2 * n) n : ℝ)) := by
    rw [(p2F_B_eval_zero n hn).2, Nat.centralBinom, sub_zero, div_pow, one_pow]
    field_simp
  refine ⟨h1, h1 ▸ ?_⟩
  have h2 : 0 < Nat.choose (2 * n) n := Nat.choose_pos (by omega)
  positivity

/-- (Appendix G, l.198-205) "Eliminating the vertical factors at every vertex leaves a product of
`c` independent traces, one for each square lattice": the normalized Kummer trace of `Φ^{(3)}`
of the `a × b × c` box at `y_3 = 1` is the `c`-th power of the one of `Φ^{(2)}` of a single
layer, for every order `q > 6` (the paper: `q = 7`). -/
theorem p2X_independent_traces {k : Type*} [Field k] {ζ : k} {q : ℕ} [NeZero q]
    (hζ : IsPrimitiveRoot ζ q) (hq : 6 < q)
    (a b c : ℕ) (t y₁ y₂ : k) (h₁ : y₁ ≠ 0) (h₂ : y₂ ≠ 0) :
    ∃ τ : k,
      p2A_Tq k {x // x ∈ p2N_box ![a, b]} q (p2A_PhiDir (p2A_latSrc (p2N_box ![a, b]))
        (p2A_latDst (p2N_box ![a, b])) (p2A_latDir (p2N_box ![a, b])) t ![y₁, y₂]) =
          algebraMap k (p2A_Estar k {x // x ∈ p2N_box ![a, b]} q) τ ∧
      p2A_Tq k {x // x ∈ p2N_box ![a, b, c]} q (p2A_PhiDir (p2A_latSrc (p2N_box ![a, b, c]))
        (p2A_latDst (p2N_box ![a, b, c])) (p2A_latDir (p2N_box ![a, b, c])) t ![y₁, y₂, 1]) =
          algebraMap k (p2A_Estar k {x // x ∈ p2N_box ![a, b, c]} q) (τ ^ c) := by
  refine ⟨p2N_QB (p2N_box ![a, b]) t ![y₁, y₂], ?_, ?_⟩
  · obtain ⟨h3, h4⟩ := p2A_trace4_general hζ (p2A_latSrc (p2N_box ![a, b]))
      (p2A_latDst (p2N_box ![a, b])) (p2A_latDir (p2N_box ![a, b])) (p2A_lat_hsrc _) t ![y₁, y₂]
      (by intro i; fin_cases i <;> simp [h₁, h₂])
      (fun v ↦ lt_of_le_of_lt (p2A_lat_deg_le _ v) (by omega))
    rw [h3, h4, p2N_QB_eq_QDir]
  · obtain ⟨h3, h4⟩ := p2A_trace4_general hζ (p2A_latSrc (p2N_box ![a, b, c]))
      (p2A_latDst (p2N_box ![a, b, c])) (p2A_latDir (p2N_box ![a, b, c])) (p2A_lat_hsrc _) t
      ![y₁, y₂, 1] (by intro i; fin_cases i <;> simp [h₁, h₂])
      (fun v ↦ lt_of_le_of_lt (p2A_lat_deg_le _ v) (by omega))
    rw [h3, h4, ← p2N_QB_eq_QDir, (p2N_reduce_box_three a b c).1 t y₁ y₂]

/-- (Appendix G, l.220-221) "We sum over ordered triples of side lengths because permuting the axes
permutes the couplings": `Q_{σ(L)}(t, σ(𝐲)) = Q_L(t, 𝐲)` for every permutation `σ` of the axes.
-/
theorem p2X_axes_permutation {d : ℕ} (σ : Equiv.Perm (Fin d)) (L : Fin d → ℕ) {R : Type*}
    [CommRing R] (t : R)
    (y : Fin d → R) :
    p2N_QB (p2N_box (L ∘ σ)) t (y ∘ σ) = p2N_QB (p2N_box L) t y := by
  classical
  let φ : (Fin d → ℤ) ↪ (Fin d → ℤ) := ⟨fun x ↦ x ∘ σ, fun x x' h ↦ by
    funext i
    have := congrFun h (σ.symm i)
    simpa using this⟩
  have hφ : ∀ x i, φ (x + p2N_lu d (σ i)) = φ x + p2N_lu d i := by
    intro x i
    funext j
    change (x + p2N_lu d (σ i)) (σ j) = x (σ j) + p2N_lu d i j
    rw [Pi.add_apply, p2N_lu, p2N_lu]
    congr 1
    by_cases h : j = i
    · subst h; simp
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' ↦ h (σ.injective h')]
  have hbox : p2N_box (L ∘ σ) = (p2N_box L).map φ := by
    ext x
    rw [Finset.mem_map, p2N_box, Fintype.mem_piFinset]
    constructor
    · intro h
      refine ⟨x ∘ σ.symm, ?_, ?_⟩
      · rw [p2N_box, Fintype.mem_piFinset]
        intro i
        have := h (σ.symm i)
        simpa using this
      · funext j
        change x (σ.symm (σ j)) = x j
        rw [Equiv.symm_apply_apply]
    · rintro ⟨z, hz, rfl⟩
      rw [p2N_box, Fintype.mem_piFinset] at hz
      exact fun i ↦ hz (σ i)
  rw [hbox, p2N_QB, p2N_QB, p2N_Q, p2N_Q]
  symm
  refine Finset.sum_bij (fun S _ ↦ S.map φ) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powerset] at hS ⊢
    exact Finset.map_subset_map.2 hS
  · intro S _ T _ h
    exact Finset.map_injective _ h
  · intro T hT
    rw [Finset.mem_powerset, Finset.subset_map_iff] at hT
    obtain ⟨S, hS, rfl⟩ := hT
    exact ⟨S, Finset.mem_powerset.2 hS, rfl⟩
  · intro S _
    rw [Finset.card_map, ← Equiv.prod_comp σ]
    refine congrArg (t ^ S.card * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
    rw [Function.comp_apply]
    refine congrArg (y (σ i) ^ ·) ?_
    rw [p2N_pi, p2N_pi, Finset.card_map, p2N_ei, p2N_ei, Finset.filter_map, Finset.card_map]
    refine congrArg (fun n ↦ S.card - n) (congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_))
    rw [Function.comp_apply, ← hφ, Finset.mem_map' φ]

/-- (Appendix I, l.134-135) "Along the subsequence where equality holds, `φ(s) → ∞`." -/
theorem p2X_phi_tends_to_infinity (φ : ℝ → ℝ) (hφ : ∀ x, 0 ≤ x → 0 ≤ φ x) (σ : ℕ → ℕ)
    (hσ : ∀ i, 1 ≤ σ i)
    (hgap : Tendsto (fun i ↦ φ (σ i) - φ ((σ i : ℝ) - 1)) atTop atTop) :
    Tendsto (fun i ↦ φ (σ i)) atTop atTop := by
  refine tendsto_atTop_mono (fun i ↦ ?_) hgap
  have h : (1 : ℝ) ≤ σ i := by exact_mod_cast hσ i
  have := hφ ((σ i : ℝ) - 1) (by linarith)
  linarith

/-- (Appendix I, l.140-152) "Transferring one unit from a smaller positive index to a larger one can
only increase the sum of the convex bounds, up to the cap `s - 1`. […] Concentrating the indices
in this way leaves at most two positive entries": for indices `0 ≤ s_i ≤ a` with `Σ s_i ≤ a +
b`, `b ≤ a`, `Σ φ(s_i) ≤ φ(a) + φ(b)` (the paper: `a = s - 1`, `b = h_0 + 1`). -/
theorem p2X_convex_transfer (φ : ℕ → ℝ) (hφ0 : φ 0 = 0) (hmono : Monotone φ)
    (hconv : ∀ s, φ (s + 1) - φ s ≤ φ (s + 2) - φ (s + 1)) :
    (∀ p q : ℕ, 1 ≤ p → p ≤ q → φ p + φ q ≤ φ (p - 1) + φ (q + 1)) ∧
    ∀ {ι : Type*} (T : Finset ι) (s : ι → ℕ) (a b : ℕ), b ≤ a → (∀ i ∈ T, s i ≤ a) →
      ∑ i ∈ T, s i ≤ a + b → ∑ i ∈ T, φ (s i) ≤ φ a + φ b := by
  classical
  refine ⟨fun p q hp hpq ↦ ?_, fun {ι} T s a b hba hs hsum ↦ ?_⟩
  · obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    have h := p2Q_convex_shift φ hconv p q 1 (by omega)
    rw [Nat.add_sub_cancel]
    linarith
  · have hnn : ∀ n, 0 ≤ φ n := fun n ↦ hφ0 ▸ hmono (Nat.zero_le n)
    have key : ∀ T' : Finset ι, (∀ i ∈ T', s i ≤ a) → ∑ i ∈ T', s i ≤ 2 * a →
        ∑ i ∈ T', φ (s i) ≤ p2Q_cap φ a (∑ i ∈ T', s i) := by
      intro T'
      induction T' using Finset.induction_on with
      | empty => intro _ _; simp [p2Q_cap, hφ0]
      | insert i T' hi ih =>
        intro hs' hsum'
        rw [Finset.sum_insert hi] at hsum' ⊢
        rw [Finset.sum_insert hi]
        have h1 := ih (fun j hj ↦ hs' j (Finset.mem_insert_of_mem hj)) (by omega)
        have h2 := p2Q_cap_superadd φ hφ0 hconv a (s i) (∑ j ∈ T', s j) hsum'
        rw [p2Q_cap_of_le φ (hs' i (Finset.mem_insert_self i T'))] at h2
        linarith
    refine (key T hs (by omega)).trans ?_
    rcases Nat.lt_or_ge a (∑ i ∈ T, s i) with h | h
    · rw [p2Q_cap_of_lt φ h]
      have := hmono (show (∑ i ∈ T, s i) - a ≤ b by omega)
      linarith
    · rw [p2Q_cap_of_le φ h]
      have := hmono h
      have := hnn b
      linarith

/-- (Appendix I, l.459-466) "For nonconstant `b` use `D_b = (∂_ξ b)^{-1} ∂_ξ`. The equation for `a`
becomes an equation in the `D_b` derivatives of the composite": `D_b^n (a ∘ b) = a^{(n)} ∘ b`,
and a polynomial relation with constant coefficients between the derivatives of `a` is one
between the `D_b`-derivatives of `a ∘ b`. -/
theorem p2X_composite_derivatives {E : Type u} [Field E] {𝒦₁ 𝒦₂ : p2R_GermField E}
    (φ : p2R_Comp 𝒦₁ 𝒦₂)
    (hb : 𝒦₂.d (φ.map ⟨𝒦₁.x, φ.x_mem⟩) ≠ 0) (a : φ.dom) :
    (∀ n : ℕ, ∃ h : (⇑𝒦₁.d)^[n] (a : 𝒦₁.K) ∈ φ.dom,
      (⇑((𝒦₂.d (φ.map ⟨𝒦₁.x, φ.x_mem⟩))⁻¹ • 𝒦₂.d))^[n] (φ.map a) = φ.map ⟨_, h⟩) ∧
    ∀ P : MvPolynomial ℕ E, MvPolynomial.aeval (fun n ↦ (⇑𝒦₁.d)^[n] (a : 𝒦₁.K)) P = 0 →
      MvPolynomial.aeval (fun n ↦
        (⇑((𝒦₂.d (φ.map ⟨𝒦₁.x, φ.x_mem⟩))⁻¹ • 𝒦₂.d))^[n] (φ.map a)) P = 0 := by
  have h1 : ∀ n : ℕ, ∃ h : (⇑𝒦₁.d)^[n] (a : 𝒦₁.K) ∈ φ.dom,
      (⇑((𝒦₂.d (φ.map ⟨𝒦₁.x, φ.x_mem⟩))⁻¹ • 𝒦₂.d))^[n] (φ.map a) = φ.map ⟨_, h⟩ := by
    intro n
    induction n with
    | zero => exact ⟨a.2, rfl⟩
    | succ n ih =>
      obtain ⟨h, he⟩ := ih
      refine ⟨by rw [Function.iterate_succ_apply']; exact φ.d_mem _ h, ?_⟩
      rw [Function.iterate_succ_apply', he, smul_apply, φ.chain ⟨_, h⟩, smul_eq_mul,
        mul_comm, mul_assoc, mul_inv_cancel₀ hb, mul_one]
      congr 1
      exact Subtype.ext (Function.iterate_succ_apply' _ _ _).symm
  refine ⟨h1, fun P hP ↦ ?_⟩
  choose hm he using h1
  simp only [he]
  have h2 := MvPolynomial.map_aeval (R := E) (fun n ↦ (⟨_, hm n⟩ : φ.dom))
    ((φ.map : φ.dom →ₐ[E] 𝒦₂.K) : φ.dom →+* 𝒦₂.K) P
  have h3 : MvPolynomial.aeval (fun n ↦ (⟨_, hm n⟩ : φ.dom)) P = 0 := by
    apply Subtype.ext
    have h4 := MvPolynomial.aeval_algebraMap_apply 𝒦₁.K (fun n ↦ (⟨_, hm n⟩ : φ.dom)) P
    exact h4.symm.trans hP
  have h5 : φ.map (MvPolynomial.aeval (fun n ↦ (⟨_, hm n⟩ : φ.dom)) P) =
      MvPolynomial.aeval (fun n ↦ φ.map ⟨_, hm n⟩) P :=
    (MvPolynomial.comp_aeval_apply (fun n ↦ (⟨_, hm n⟩ : φ.dom)) φ.map P)
  rw [← h5, h3, map_zero]

end Ising3D
