import ZilberPink.Siegel.GaloisAction.MarkingsIsogenyKey
import ZilberPink.Siegel.GaloisAction.ThetaSeries
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.ThetaGaloisAction
open Matrix Complex MvPolynomial
variable {g : ℕ} {N : ℕ} {σ : ℂ ≃+* ℂ}

def TraceExponential (N : ℕ) (τ : Pt g) (G : Matrix (Fin g) (Fin g) ℤ) : ℂ := ex ((mc G * τ).trace / (2 * N ^ 2))
theorem traceExponential_add (τ : Pt g) (G G' : Matrix (Fin g) (Fin g) ℤ) : TraceExponential N τ (G + G') = TraceExponential N τ G * TraceExponential N τ G' := by
  simp [TraceExponential, add_mul, add_div, ex_add]
def ConjugateExpansions (N : ℕ) (σ : ℂ ≃+* ℂ) (F F' : Pt g → ℂ) : Prop :=
  ∃ (Ξ : Type) (G : Ξ → Matrix (Fin g) (Fin g) ℤ) (b : Ξ → ℂ), (∀ ξ, 0 ≤ (G ξ).trace ∧ (G ξ).IsSymm) ∧
    (∀ C : ℤ, {ξ | (G ξ).trace ≤ C}.Finite) ∧ ∀ τ ∈ siegel g,
      HasSum (fun ξ => b ξ * TraceExponential N τ (G ξ)) (F τ) ∧ HasSum (fun ξ => σ (b ξ) * TraceExponential N τ (G ξ)) (F' τ)
theorem qr_const (c : ℂ) : ConjugateExpansions (g := g) N σ (fun _ => c) (fun _ => σ c) :=
  ⟨Unit, fun _ => 0, fun _ => c, by simp, fun _ => Set.toFinite _, fun τ _ => by
    simpa [TraceExponential, ex_zero] using And.intro (hasSum_fintype fun _ : Unit => c) (hasSum_fintype fun _ : Unit => σ c)⟩
theorem ConjugateExpansions.add {F F' H H' : Pt g → ℂ} (h : ConjugateExpansions N σ F F') (h' : ConjugateExpansions N σ H H') :
    ConjugateExpansions N σ (fun τ => F τ + H τ) (fun τ => F' τ + H' τ) := by
  obtain ⟨Ξ, G, b, a1, a2, a3⟩ := h
  obtain ⟨Ξ', G', b', b1, b2, b3⟩ := h'
  refine ⟨Ξ ⊕ Ξ', Sum.elim G G', Sum.elim b b', by rintro (ξ | ξ) <;> simp [a1, b1], fun C => ?_, fun τ hτ =>
    ⟨HasSum.sum (a3 τ hτ).1 (b3 τ hτ).1, HasSum.sum (a3 τ hτ).2 (b3 τ hτ).2⟩⟩
  refine (((a2 C).image .inl).union ((b2 C).image .inr)).subset ?_
  rintro (ξ | ξ) h
  exacts [Or.inl ⟨ξ, h, rfl⟩, Or.inr ⟨ξ, h, rfl⟩]
theorem hs_congr {Ξ : Type} {f f' : Ξ → ℂ} {a : ℂ} (h : HasSum f a) (e : ∀ ξ, f ξ = f' ξ) : HasSum f' a :=
  (_root_.funext e : f = f') ▸ h
theorem hs_mul {Ξ Ξ' : Type} {f : Ξ → ℂ} {f' : Ξ' → ℂ} {a a' : ℂ} (h : HasSum f a) (h' : HasSum f' a') :
    HasSum (fun p : Ξ × Ξ' => f p.1 * f' p.2) (a * a') :=
  h.mul h' (summable_mul_of_summable_norm h.summable.norm h'.summable.norm)
theorem ConjugateExpansions.mul {F F' H H' : Pt g → ℂ} (h : ConjugateExpansions N σ F F') (h' : ConjugateExpansions N σ H H') :
    ConjugateExpansions N σ (fun τ => F τ * H τ) (fun τ => F' τ * H' τ) := by
  obtain ⟨Ξ, G, b, a1, a2, a3⟩ := h
  obtain ⟨Ξ', G', b', b1, b2, b3⟩ := h'
  refine ⟨Ξ × Ξ', fun p => G p.1 + G' p.2, fun p => b p.1 * b' p.2, fun p => ⟨?_, (a1 _).2.add (b1 _).2⟩,
    fun C => ((a2 C).prod (b2 C)).subset fun p hp => ?_, fun τ hτ => ⟨?_, ?_⟩⟩
  · rw [trace_add]; exact add_nonneg (a1 _).1 (b1 _).1
  · have h1 : (G p.1).trace + (G' p.2).trace ≤ C := by simpa using hp
    have h2 := (a1 p.1).1
    have h3 := (b1 p.2).1
    exact ⟨show (G p.1).trace ≤ C by linarith, show (G' p.2).trace ≤ C by linarith⟩
  · simpa only [traceExponential_add, mul_mul_mul_comm (b _)] using hs_mul (a3 τ hτ).1 (b3 τ hτ).1
  · simpa only [traceExponential_add, map_mul, mul_mul_mul_comm (σ (b _))] using hs_mul (a3 τ hτ).2 (b3 τ hτ).2
theorem qr_poly {κ : Type} {f f' : Pt g → κ → ℂ} (h : ∀ c, ConjugateExpansions N σ (fun τ => f τ c) fun τ => f' τ c)
    (P : MvPolynomial κ ℂ) : ConjugateExpansions N σ (fun τ => eval (f τ) P) fun τ => eval (f' τ) (map (σ : ℂ →+* ℂ) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using qr_const c
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p c hp => simpa only [map_mul, map_X, eval_X] using hp.mul (h c)
theorem ConjugateExpansions.zero (hN : 0 < N) {F F' : Pt g → ℂ} (h : ConjugateExpansions N σ F F') (h0 : ∀ τ ∈ siegel g, F τ = 0) {τ : Pt g}
    (hτ : τ ∈ siegel g) : F' τ = 0 := by
  obtain ⟨Ξ, G, b, a1, a2, a3⟩ := h
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 := four_uniq (a3 τ hτ).1.summable.norm (fun ξ (p : Fin g × Fin g) => G ξ p.1 p.2) fun t => by
    let S : Pt g := Matrix.of fun i j => (t (i, j) : ℂ)
    have hs : τ + (N : ℂ) ^ 2 • (S + Sᵀ) ∈ siegel g := by
      refine ⟨hτ.1.add ((isSymm_add_transpose_self S).smul _), ?_⟩
      convert hτ.2 using 1
      ext i j; simp [S, sq]
    rw [← h0 _ hs, ← (a3 _ hs).1.tsum_eq]
    congr 1; ext ξ
    rw [mul_assoc, TraceExponential, TraceExponential, ← ex_add]
    congr 2
    have e1 : (mc (G ξ) * S).trace = (mc (G ξ) * Sᵀ).trace := by
      rw [← trace_transpose, transpose_mul, ← mc_T, (a1 ξ).2.eq, trace_mul_comm]
    have e2 : (mc (G ξ) * Sᵀ).trace = cz (fun p : Fin g × Fin g => G ξ p.1 p.2) ⬝ᵥ cr t := by
      simp [trace, mul_apply, dotProduct, cz_apply_eq_intCast, cr, S, mc_apply, Fintype.sum_prod_type]
    rw [mul_add, mul_smul_comm, mul_add, trace_add, trace_smul, trace_add, e1, e2, smul_eq_mul]
    field_simp; ring
  have h2 := ((Equiv.sigmaFiberEquiv G).hasSum_iff.2 (a3 τ hτ).2).sigma (g := fun _ => 0) fun G₀ => by
    have : Fintype {ξ // G ξ = G₀} := ((a2 G₀.trace).subset fun ξ (h : G ξ = G₀) => h ▸ le_refl (G ξ).trace).fintype
    have h3 : HasSum (fun ξ : {ξ // G ξ = G₀} => b ξ * TraceExponential N τ G₀) 0 := by
      refine (hasSum_subtype_iff_indicator (s := {ξ | G ξ = G₀}) (f := fun ξ => b ξ * TraceExponential N τ G₀)).2 ?_
      refine hs_congr (h1 fun p => G₀ p.1 p.2) fun ξ => ?_
      by_cases h : G ξ = G₀
      · simp [h]
      · rw [Set.indicator_of_notMem (s := {ξ | G ξ = G₀}) h, if_neg fun h' => h (by ext i j; exact (congrFun h' (i, j)).symm)]
    have h4 := (hasSum_fintype _).unique h3
    rw [← Finset.sum_mul, mul_eq_zero_iff_right (show TraceExponential N τ G₀ ≠ 0 from ex_ne _)] at h4
    have h5 := hasSum_fintype fun ξ : {ξ // G ξ = G₀} => σ (b ξ) * TraceExponential N τ G₀
    rw [← Finset.sum_mul, ← map_sum, h4, map_zero, zero_mul] at h5
    refine hs_congr h5 fun ξ => ?_
    simp [ξ.2]
  exact h2.unique hasSum_zero

def dg (g : ℕ) (k : ℤ) : Mat g ℤ := fromBlocks (k • 1) 0 0 1
theorem dg_mulVec_comp_inl (k : ℤ) (y : SymplecticIndex g → ℤ) : (dg g k *ᵥ y) ∘ .inl = k • (y ∘ .inl) := by
  simp [dg, fromBlocks_mulVec, smul_mulVec, -zsmul_eq_mul]
theorem dg_mulVec_comp_inr (k : ℤ) (y : SymplecticIndex g → ℤ) : (dg g k *ᵥ y) ∘ .inr = y ∘ .inr := by simp [dg, fromBlocks_mulVec]
theorem diagonalTwist_one : dg g 1 = 1 := by simp [dg]
theorem term_div (hN : 0 < N) (τ : Pt g) (y : SymplecticIndex g → ℤ) (k : ℤ) (n : Fin g → ℤ) :
    term τ ((N : ℂ)⁻¹ • cz (dg g k *ᵥ y)) n =
      ex ((2 * ((N : ℤ) • n - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) : ℤ) * (k / (2 * N ^ 2 : ℕ))) *
        TraceExponential N τ (vecMulVec ((N : ℤ) • n - y ∘ .inr) ((N : ℤ) • n - y ∘ .inr)) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have e1 : ((N : ℂ)⁻¹ • cz (dg g k *ᵥ y)) ∘ .inl = (N : ℂ)⁻¹ • (k : ℂ) • cz (y ∘ .inl) := by
    rw [← cz_zsmul, ← dg_mulVec_comp_inl]; rfl
  have e2 : ((N : ℂ)⁻¹ • cz (dg g k *ᵥ y)) ∘ .inr = (N : ℂ)⁻¹ • cz (y ∘ .inr) := by rw [← dg_mulVec_comp_inr k y]; rfl
  have e3 : cz n - (N : ℂ)⁻¹ • cz (y ∘ .inr) = (N : ℂ)⁻¹ • cz ((N : ℤ) • n - y ∘ .inr) := by
    rw [map_sub, cz_zsmul, smul_sub, Int.cast_natCast, inv_smul_smul₀ hN']
  rw [term, e1, e2, e3, TraceExponential, ← ex_add]
  generalize (N : ℤ) • n - y ∘ .inr = w
  have e4 : (mc (vecMulVec w w) * τ).trace = cz w ⬝ᵥ τ *ᵥ cz w := by
    rw [trace_mul_comm]
    simp [trace, mul_apply, dotProduct, mulVec, cz_apply_eq_intCast, mc_apply, vecMulVec_apply, Finset.mul_sum, mul_comm,
      mul_left_comm]
  congr 1
  simp only [e4, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, cz_dotProduct_cz]
  generalize w ⬝ᵥ (y ∘ .inl) = p
  generalize (y ∘ Sum.inr) ⬝ᵥ (y ∘ .inl) = q
  push_cast; field_simp; ring
theorem qr_th (hN : 0 < N) {k : ℤ} (hk : σ (ex (1 / (2 * N ^ 2 : ℕ))) = ex (k / (2 * N ^ 2 : ℕ))) (y : SymplecticIndex g → ℤ) :
    ConjugateExpansions N σ (fun τ => thC τ ((N : ℂ)⁻¹ • cz y)) fun τ => thC τ ((N : ℂ)⁻¹ • cz (dg g k *ᵥ y)) := by
  have ht : ∀ w : Fin g → ℤ, (vecMulVec w w).trace = ∑ i, w i * w i := fun w => rfl
  refine ⟨Fin g → ℤ, fun n => vecMulVec ((N : ℤ) • n - y ∘ .inr) ((N : ℤ) • n - y ∘ .inr), fun n =>
    ex ((2 * ((N : ℤ) • n - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) : ℤ) * (1 / (2 * N ^ 2 : ℕ))),
    fun n => ⟨Finset.sum_nonneg fun i _ => mul_self_nonneg _, transpose_vecMulVec _ _⟩, fun C => ?_, fun τ hτ => ⟨?_, ?_⟩⟩
  · refine ((Set.finite_Icc (fun _ : Fin g => -C) fun _ => C).preimage (f := fun n : Fin g → ℤ => (N : ℤ) • n - y ∘ .inr)
      fun a _ b _ h => smul_right_injective _ (Int.natCast_ne_zero.2 hN.ne') (sub_left_injective h)).subset fun n hn => ?_
    rw [Set.mem_setOf_eq, ht] at hn
    rw [Set.mem_preimage]
    generalize (N : ℤ) • n - y ∘ .inr = w at hn ⊢
    have := fun i => (Finset.single_le_sum (fun i _ => mul_self_nonneg (w i)) (Finset.mem_univ i)).trans hn
    exact ⟨fun i => by nlinarith [this i, Int.le_self_sq (-w i)], fun i => by nlinarith [this i, Int.le_self_sq (w i)]⟩
  · have := (term_summable hτ ((N : ℂ)⁻¹ • cz y)).of_norm.hasSum
    refine hs_congr this fun n => ?_
    have := term_div hN τ y 1 n
    rwa [diagonalTwist_one, one_mulVec, Int.cast_one] at this
  · have := (term_summable hτ ((N : ℂ)⁻¹ • cz (dg g k *ᵥ y))).of_norm.hasSum
    refine hs_congr this fun n => ?_
    rw [term_div hN, sig_pow hk]

end SiegelZilberPink.ThetaGaloisAction
