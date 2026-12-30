module
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.SiegelBound

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial

variable {g : ℕ}

private theorem thetaConstant_congr {M N : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : Characteristic g M) (c' : Characteristic g N)
    (h1 : ∀ j, ((c'.1 j : ℕ) : ℂ) / N = ((c.1 j : ℕ) : ℂ) / M)
    (h2 : ∀ j, ((c'.2 j : ℕ) : ℂ) / N = ((c.2 j : ℕ) : ℂ) / M) :
    thetaConstant N τ c' = thetaConstant M τ c := by
  unfold thetaConstant thetaFunction
  simp only [h1, h2]

private theorem exists_level_lift (g M : ℕ) : ∃ N, 2 ∣ N ∧ 0 < N ∧
    ∃ ι : Characteristic g M → Characteristic g N, Function.Injective ι ∧
      ∀ τ c, thetaConstant N τ (ι c) = thetaConstant M τ c := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨2, dvd_refl 2, two_pos, fun c => (fun j => (c.1 j).elim0, fun j => (c.1 j).elim0),
      fun c c' _ => Prod.ext (funext fun j => (c.1 j).elim0) (funext fun j => (c.1 j).elim0),
      fun τ c => thetaConstant_congr τ c _ (fun j => (c.1 j).elim0) (fun j => (c.1 j).elim0)⟩
  · refine ⟨2 * M, dvd_mul_right 2 M, by omega,
      fun c => (fun j => ⟨2 * c.1 j, by have := (c.1 j).isLt; omega⟩,
        fun j => ⟨2 * c.2 j, by have := (c.2 j).isLt; omega⟩), ?_, ?_⟩
    · intro c c' h
      simp only [Prod.mk.injEq] at h
      refine Prod.ext (funext fun j => Fin.ext ?_) (funext fun j => Fin.ext ?_)
      · have := congrArg Fin.val (congrFun h.1 j); simp only at this; omega
      · have := congrArg Fin.val (congrFun h.2 j); simp only at this; omega
    · intro τ c
      have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      refine thetaConstant_congr τ c _ (fun j => ?_) (fun j => ?_) <;>
      · simp only
        push_cast
        field_simp

private theorem weight_mapDomain {σ τ : Type} (w : σ → ℕ) (w' : τ → ℕ) (f : σ → τ)
    (hw : ∀ i, w' (f i) = w i) (d : σ →₀ ℕ) :
    Finsupp.weight w' (d.mapDomain f) = Finsupp.weight w d := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => rw [Finsupp.mapDomain_add, map_add, map_add, hd, he]
  | single i k => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single, hw]

private theorem isWeightedHomogeneous_rename {σ τ : Type} {w : σ → ℕ} {w' : τ → ℕ}
    (f : σ → τ) (hw : ∀ i, w' (f i) = w i) {φ : MvPolynomial σ ℂ} {m : ℕ}
    (hφ : φ.IsWeightedHomogeneous w m) :
    (rename f φ).IsWeightedHomogeneous w' m := by
  classical
  rw [φ.as_sum, map_sum, ← mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [rename_monomial, mem_weightedHomogeneousSubmodule]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [weight_mapDomain w w' f hw, hφ (mem_support_iff.1 hd)]

private theorem frameJacobian_comp {M N : ℕ} (ι : Characteristic g M → Characteristic g N)
    (hι : ∀ τ c, thetaConstant N τ (ι c) = thetaConstant M τ c)
    (τ : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M) :
    frameJacobian N τ (ι ∘ f) = frameJacobian M τ f := by
  unfold frameJacobian thetaConstantDeriv
  simp only [Function.comp_apply, hι]

private def twistSubst {N : ℕ} (σ : Characteristic g N ≃ Characteristic g N)
    (ζ : Characteristic g N → ℂ) :
    MvPolynomial (Characteristic g N ⊕ Frame g N) ℂ →ₐ[ℂ]
      MvPolynomial (Characteristic g N ⊕ Frame g N) ℂ :=
  bind₁ (Sum.elim (fun c => C (ζ c) * X (Sum.inl (σ c)))
    (fun f => C (∏ s, ζ (f s)) * X (Sum.inr (fun s => σ (f s)))))

private theorem aeval_twistSubst {N : ℕ} (σ : Characteristic g N ≃ Characteristic g N)
    (ζ : Characteristic g N → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (Characteristic g N ⊕ Frame g N) ℂ) :
    aeval (thetaFrameValue N τ) (twistSubst σ ζ G) =
      aeval (Sum.elim (fun c => ζ c * thetaConstant N τ (σ c))
        (fun f => (∏ s, ζ (f s)) * frameJacobian N τ (fun s => σ (f s)))) G := by
  unfold twistSubst
  rw [aeval_bind₁]
  refine congrArg (fun v => aeval v G) (funext fun x => ?_)
  rcases x with c | f <;> simp [thetaFrameValue]

private theorem dimensionBound_even (hF : FourierExpansion) (hC : PosSemidefExponentCountBound)
    (hV : SiegelVanishing) (g N : ℕ) (hN2 : 2 ∣ N) (hN : 0 < N) :
    ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ {ι : Type} [Fintype ι]
      (G : ι → MvPolynomial (Characteristic g N ⊕ Frame g N) ℂ),
      (∀ i, (G i).IsWeightedHomogeneous (thetaFrameWeight g N) k) →
      LinearIndependent ℂ (fun i (τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ}) =>
        aeval (thetaFrameValue N τ.1) (G i)) →
      (Fintype.card ι : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2) := by
  classical
  obtain ⟨L, hL, Φ, hΦpsd, hΦsum, -, -⟩ := hF g N hN
  obtain ⟨ρ, hρ⟩ := hV g N hN2 hN L hL
  obtain ⟨Cc, hCc⟩ := hC g
  have : NeZero (8 * N ^ 2) := ⟨mul_ne_zero (by norm_num) (pow_ne_zero _ hN.ne')⟩
  have : Fintype (rootsOfUnity (8 * N ^ 2) ℂ) := Fintype.ofFinite _
  let Y : ℝ := max 0 ρ
  have hY : 0 ≤ Y := le_max_left _ _
  let R : ℝ := Fintype.card (Equiv.Perm (Characteristic g N) ×
    (Characteristic g N → rootsOfUnity (8 * N ^ 2) ℂ))
  refine ⟨R * (|Cc| * Y + 1) ^ (g * (g + 1) / 2), ?_⟩
  intro k hk ι _ G hG hli
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨S, hS, hScard⟩ := hCc (k * Y) (by positivity)
  let sub : (Equiv.Perm (Characteristic g N) ×
      (Characteristic g N → rootsOfUnity (8 * N ^ 2) ℂ)) →
      MvPolynomial (Characteristic g N ⊕ Frame g N) ℂ →ₐ[ℂ]
        MvPolynomial (Characteristic g N ⊕ Frame g N) ℂ :=
    fun q => twistSubst q.1 (fun c => ((q.2 c : ℂˣ) : ℂ))
  let Λ : (ι → ℂ) →ₗ[ℂ] ((Equiv.Perm (Characteristic g N) ×
      (Characteristic g N → rootsOfUnity (8 * N ^ 2) ℂ)) × S → ℂ) :=
    LinearMap.pi fun r => LinearMap.proj r.2.1 ∘ₗ Φ ∘ₗ (sub r.1).toLinearMap ∘ₗ
      Fintype.linearCombination ℂ G
  by_contra hlt
  push Not at hlt
  have hcard : Fintype.card ((Equiv.Perm (Characteristic g N) ×
      (Characteristic g N → rootsOfUnity (8 * N ^ 2) ℂ)) × S) < Fintype.card ι := by
    have h1 : |Cc * (k * Y) + 1| ≤ (|Cc| * Y + 1) * k := by
      calc |Cc * (k * Y) + 1| ≤ |Cc * (k * Y)| + |1| := abs_add_le _ _
        _ = |Cc| * Y * k + 1 := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k * Y), abs_one]; ring
        _ ≤ (|Cc| * Y + 1) * k := by nlinarith [abs_nonneg Cc]
    have h2 : (S.card : ℝ) ≤
        (|Cc| * Y + 1) ^ (g * (g + 1) / 2) * (k : ℝ) ^ (g * (g + 1) / 2) := by
      calc (S.card : ℝ) ≤ (Cc * (k * Y) + 1) ^ (g * (g + 1) / 2) := hScard
        _ ≤ |Cc * (k * Y) + 1| ^ (g * (g + 1) / 2) := by
          rw [← abs_pow]; exact le_abs_self _
        _ ≤ ((|Cc| * Y + 1) * k) ^ (g * (g + 1) / 2) :=
          pow_le_pow_left₀ (abs_nonneg _) h1 _
        _ = _ := mul_pow _ _ _
    have h3 : ((Fintype.card ((Equiv.Perm (Characteristic g N) ×
        (Characteristic g N → rootsOfUnity (8 * N ^ 2) ℂ)) × S) : ℕ) : ℝ) <
        Fintype.card ι := by
      rw [Fintype.card_prod, Fintype.card_coe]
      push_cast
      calc R * (S.card : ℝ) ≤ R * ((|Cc| * Y + 1) ^ (g * (g + 1) / 2) *
            (k : ℝ) ^ (g * (g + 1) / 2)) := by gcongr
        _ = R * (|Cc| * Y + 1) ^ (g * (g + 1) / 2) * (k : ℝ) ^ (g * (g + 1) / 2) := by ring
        _ < _ := hlt
    exact_mod_cast h3
  obtain ⟨c, hc, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := Λ) (by simpa using hcard))
  rw [LinearMap.mem_ker] at hc
  set G0 := Fintype.linearCombination ℂ G c with hG0def
  have hG0 : G0.IsWeightedHomogeneous (thetaFrameWeight g N) k := by
    rw [hG0def, Fintype.linearCombination_apply, ← mem_weightedHomogeneousSubmodule]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (hG i))
  have hker : ∀ q T (hT : T ∈ S), Φ (sub q G0) T = 0 := fun q T hT => by
    simpa [Λ] using congrFun hc (q, ⟨T, hT⟩)
  have hvan := hρ k G0 hk hG0 (fun σ ζ hζ => by
    let q : Equiv.Perm (Characteristic g N) ×
        (Characteristic g N → rootsOfUnity (8 * N ^ 2) ℂ) :=
      (σ, fun c => rootsOfUnity.mkOfPowEq (ζ c) (hζ c))
    have hq : (fun c => ((q.2 c : ℂˣ) : ℂ)) = ζ :=
      funext fun c => rootsOfUnity.coe_mkOfPowEq _
    refine ⟨Φ (sub q G0), fun T hT => ⟨hΦpsd _ _ hT, ?_⟩, fun τ hτ => ?_⟩
    · by_contra htr
      push Not at htr
      refine hT (hker q T (hS T (hΦpsd _ _ hT) ?_))
      calc (siegelExponentTrace T : ℝ) ≤ ρ * k := htr.le
        _ ≤ k * Y := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (le_max_right 0 ρ) (by positivity)
    · have := hΦsum (sub q G0) τ hτ
      simp only [sub, aeval_twistSubst, hq] at this
      exact this)
  rw [Fintype.linearIndependent_iff] at hli
  refine c0 (funext fun i => hli c (funext fun τ => ?_) i)
  have h := hvan τ.1 τ.2
  rw [hG0def, Fintype.linearCombination_apply, map_sum] at h
  simpa [map_smul] using h

public theorem siegelDimensionBoundOfVanishing_holds : SiegelDimensionBoundOfVanishing := by
  intro hF hC hV g M
  obtain ⟨N, hN2, hN, ι, hι, hθ⟩ := exists_level_lift g M
  obtain ⟨K, hK⟩ := dimensionBound_even hF hC hV g N hN2 hN
  refine ⟨K, fun k hk s hs hli => ?_⟩
  let e : Characteristic g M ⊕ Frame g M → Characteristic g N ⊕ Frame g N :=
    Sum.map ι (fun f => ι ∘ f)
  have hval : ∀ τ, thetaFrameValue N τ ∘ e = thetaFrameValue M τ := fun τ => by
    funext x
    rcases x with c | f
    · simp [e, thetaFrameValue, hθ]
    · simp [e, thetaFrameValue, frameJacobian_comp ι hθ]
  have hw : ∀ x, thetaFrameWeight g N (e x) = thetaFrameWeight g M x := fun x => by
    rcases x with c | f <;> rfl
  have h := hK k hk (ι := s) (fun G => rename e G.1)
    (fun G => isWeightedHomogeneous_rename e hw (hs G.1 G.2)) (by
      convert hli using 1
      funext G τ
      rw [aeval_rename, hval])
  simpa [Fintype.card_coe] using h

end AbcNumberFields.ThetaHeights
