import ZilberPink.Siegel.HeightBound.AdmissibleAlgebraStatements
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
variable {g : ℕ}

theorem geo_sym (j2 : AxSchanuelOnArc.J2) (γ : Sp g) {v : SymmetricCoordinateSpace g} (hv : v ∈ HS g) : sym (actV γ v) = act γ.1 (sym v) := by
  obtain ⟨h1, -, h2, -⟩ := (j2 g).2.2.2 γ v hv
  rw [← fromBlocks_toBlocks (spR ℂ γ), fromBlocks_mul_fromRows, fromRows_mul] at h2
  have h3 := congrArg toRows₁ h2
  simp only [toRows₁_fromRows, Matrix.mul_one] at h3
  exact (mul_nonsing_inv_cancel_right _ _ h1.isUnit).symm.trans (congrArg (· * (den γ.1 (sym v))⁻¹) h3.symm)

theorem geo_cont : Continuous (sym (g := g)) := continuous_matrix fun i j => by
  simp only [sym, of_apply]
  split_ifs <;> exact continuous_apply _

theorem geo_frac {G : Type} [Group G] {K c c' : ℕ} {lam : G → Prop} (h : Frac K c lam) (hc : c ≤ c') : Frac K c' lam :=
  h.imp fun _ h γ => (h γ).trans hc

theorem geo_small {τ : Pt g} {Y Y' : ℝ} (h : Small τ Y) (hY : Y ≤ Y') : Small τ Y' := by
  obtain ⟨𝔫, N, h1, h2, h3, h4, h5⟩ := h
  exact ⟨𝔫, N, h1, h2, h3, h4, h5.trans hY⟩

theorem geo_prod {n : ℕ} {B : ℝ} (p p' : Fin n → ℕ → Prop)
    (h : ∀ i, ∃ Nb : ℕ, 0 < Nb ∧ (Nb : ℝ) ≤ Real.exp B ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ Nb → p i l)
    (h' : ∀ i, ∃ Nb : ℕ, 0 < Nb ∧ (Nb : ℝ) ≤ Real.exp B ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ Nb → p' i l) :
    ∃ Nb : ℕ, 0 < Nb ∧ (Nb : ℝ) ≤ Real.exp (n * (2 * B)) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ Nb → ∀ i, p i l ∧ p' i l := by
  choose a a1 a2 a3 using h
  choose b b1 b2 b3 using h'
  refine ⟨∏ i, a i * b i, Finset.prod_pos fun i _ => mul_pos (a1 i) (b1 i), ?_, fun l hl hd i => ?_⟩
  · rw [Nat.cast_prod, Real.exp_nat_mul]
    refine (Finset.prod_le_prod₀ (g := fun _ => Real.exp (2 * B)) (fun i _ => Nat.cast_nonneg _)
      fun i _ => ?_).trans_eq (by simp)
    rw [Nat.cast_mul, two_mul, Real.exp_add]
    exact mul_le_mul (a2 i) (b2 i) (Nat.cast_nonneg _) (Real.exp_pos _).le
  · have := Finset.dvd_prod_of_mem (fun i => a i * b i) (Finset.mem_univ i)
    exact ⟨a3 i l hl fun h => hd ((h.mul_right _).trans this), b3 i l hl fun h => hd ((h.mul_left _).trans this)⟩

theorem geo : GeometricBoundOfParts := by
  intro j2 _ tpm one1 one2 g c₀ d _
  obtain ⟨c1, h1⟩ := tpm g c₀
  obtain ⟨c2, h2⟩ := one1 g c₀
  obtain ⟨c3, h3⟩ := one2 g c₀
  refine ⟨(c1 + 2) * (c2 + c3) + 2, fun e _ X h S Γ ρ hX a1 a2 a3 a4 a5 a6 a7 a8 a9 => ?_⟩
  obtain ⟨r, y, n, β, per, T, A, a, τ₀, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 d e X h S Γ ρ hX a1 a2 a3 a4 a5 a6 a7 a8 a9
  refine ⟨r, y, n, β, per, T, hP, fun s hs 𝔥 N v K κ b1 b2 b3 => ?_⟩
  by_cases hsm : Small (sym (prV false s.2.1)) (X ^ ((c1 + 2) * (c2 + c3) + 2))
  · exact Or.inl hsm
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hW1 : 1 ≤ X + K := by linarith
  have hno : ∀ c ≤ c2 + c3, ¬ Small (sym (prV false s.2.1)) ((X ^ c1) ^ c) := fun c hc h => hsm (geo_small h (by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hX1 (by nlinarith [Nat.mul_le_mul_left c1 hc])))
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ hW1 (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ hW1 (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have hB : ∀ c ≤ c2 + c3, Real.exp ((X ^ c1 + K) ^ c) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + c3))) :=
    fun c hc => Real.exp_le_exp.2 (by
      rw [pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hW _).trans (pow_le_pow_right₀ (one_le_pow₀ hW1) hc))
  have hN := b3.trans (Real.exp_le_exp.2 hXY)
  have hone : ((1 : ℕ) : ℝ) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + c3))) := by
    rw [Nat.cast_one]
    exact Real.one_le_exp (by positivity)
  refine Or.inr ((geo_prod (B := (X + K) ^ ((c1 + 2) * (c2 + c3))) _ _ (fun i => ?_) fun i => ?_).imp
    fun Nb h => ⟨h.1, h.2.1.trans (Real.exp_le_exp.2 ?_), h.2.2⟩)
  · by_cases hb : ∃ b, Lim (fun u => prV false (β i u).1) b ∧ Lim (fun u => prV true (β i u).1) (actV (κ i) b)
    swap
    · exact ⟨1, one_pos, hone, fun _ _ _ h => absurd h hb⟩
    by_cases hne : prV true s.2.1 = actV (κ i) (prV false s.2.1)
    · exact ⟨1, one_pos, hone, fun _ _ _ _ h => absurd hne h⟩
    obtain ⟨b, l1, l2⟩ := hb
    have hk := geo_sym j2 (κ i) l1.1
    obtain ⟨Nb, n1, n2, n3⟩ := (h2 Γ ρ (projectionDatum S) A a τ₀ _ α (κ i) (sym b) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ b1 b2 hN l1.1
      (mem_closure_of_tendsto (f := fun (t : ℝ) j => sym (prV j (β i (t * I)).1)) (b := atTop)
        (tendsto_pi_nhds.2 fun j => by
          cases j
          · exact (geo_cont.tendsto _).comp l1.2
          · rw [← hk]
            exact (geo_cont.tendsto _).comp l2.2)
        ((eventually_gt_atTop 0).mono fun t ht => ⟨_, (hP.br i).2 (t * I) (by simpa [UpperHalfPlaneSet₃] using ht), rfl⟩))
      ((hE i false).2 b l1) (hk ▸ (hE i true).2 _ l2)
      fun h => hne (((j2 g).2.1 _).1.symm.trans (congrArg upperTriangleCoords h))).resolve_left (hno _ (by omega))
    exact ⟨Nb, n1, n2.trans (hB _ (by omega)), fun l hl hd _ _ v' => geo_frac (n3 l hl hd v') (by nlinarith)⟩
  · by_cases hne : ρ false (T i) = 1
    · exact ⟨1, one_pos, hone, fun _ _ _ h => absurd hne h⟩
    obtain ⟨Nb, n1, n2, n3⟩ := (h3 Γ ρ (projectionDatum S) A a τ₀ _ α (T i) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ b1 b2 hN (hE i false).1
      hne (hP.uni i false).1 (hP.uni i false).2).resolve_left (hno _ (by omega))
    exact ⟨Nb, n1, n2.trans (hB _ (by omega)), fun l hl hd _ => geo_frac (n3 l hl hd) (by nlinarith)⟩
  · have := hP.card
    calc (n : ℝ) * (2 * (X + K) ^ ((c1 + 2) * (c2 + c3)))
        ≤ (X + K) * ((X + K) * (X + K) ^ ((c1 + 2) * (c2 + c3))) := by gcongr <;> linarith
      _ = _ := by ring

end SiegelZilberPink.SiegelHeightBound
