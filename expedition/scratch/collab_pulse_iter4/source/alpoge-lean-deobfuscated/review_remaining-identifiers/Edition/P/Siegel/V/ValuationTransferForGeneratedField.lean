/- Reading edition
Compares valuation smallness and congruence conditions for generators of an intermediate
field, pulled back along restricted automorphisms, with the corresponding conditions on
the original elements in the ambient field or ℂ.
-/

import P.Siegel.R.ReindexingAndExponentBounds
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology
open Siegel2.AnalyticUniformization (Point3 sym ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber act5)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2 diagonalEqualizer HasPermutationExpansion)

section
variable {g M m n : ℕ} {L : Type} [Field L] [CharZero L] (G : GeneralPosition2 g L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
def Place2 (O : ValuationSubring L) (ι : G.K T ξ →ₐ[baseKernel T] L) : ValuationSubring (G.K T ξ) := O.comap (ι : G.K T ξ →+* L)

theorem transfer_iff (hP : CoordinateDenominatorBound) (I : BoundedIndexData g M m) (O : ValuationSubring L) (σ : L ≃ₐ[baseKernel T] L) (l : ℕ) (v v' : TensorMatrix g ℤ)
    (t : IsPrimrecBoundedIndex g M) : ((Place2 G T ξ O (upper_companion _ σ)).valuation (G.x T ξ I.z) < 1 ↔ O.valuation (σ (ξ I.z)) < 1) ∧
    (liftExists4 (G.x T ξ I.ζ) (G.a T ξ) (G.b T ξ) (Place2 G T ξ O (upper_companion _ σ)) ↔ liftExists4 (ξ I.ζ) G.U G.U' (bracket2 O σ)) ∧
    (SubmoduleModel l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) (Place2 G T ξ O (upper_companion _ σ)) t ↔
      SubmoduleModel l v v' (ξ I.ζ) (ξ I.z) G.U G.U' (bracket2 O σ) t) :=
  ⟨(hP g M _ _ (upper_companion (G.K T ξ) σ : G.K T ξ →+* L) O l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) t).1,
    (hP g M _ _ (algebraMap (G.K T ξ) L) (bracket2 O σ) l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) t).2⟩

theorem comap_transfer_iff (hP : CoordinateDenominatorBound) (I : BoundedIndexData g M m) (O : ValuationSubring ℂ) {σ : L ≃ₐ[baseKernel T] L} {l : ℕ} {c₀ : LayeredIndex g M}
    {p : baseMultiplicity g n m} (h : IsSpecialization4 G c₀ l T ξ (fun a => G.j (σ a)) p) (v v' : TensorMatrix g ℤ) (t : IsPrimrecBoundedIndex g M) :
    ((Place2 G T ξ (O.comap G.j) (upper_companion _ σ)).valuation (G.x T ξ I.z) < 1 ↔ O.valuation (p.2.2 I.z) < 1) ∧
    (liftExists4 (G.x T ξ I.ζ) (G.a T ξ) (G.b T ξ) (Place2 G T ξ (O.comap G.j) (upper_companion _ σ)) ↔
      liftExists4 (p.2.2 I.ζ) (modular_uniform_below_budget l c₀ (zilber_pink_main p.2)) (modular_uniform_below_budget l c₀ (symTrueBlock p.2)) O) ∧
    (SubmoduleModel l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) (Place2 G T ξ (O.comap G.j) (upper_companion _ σ)) t ↔
      SubmoduleModel l v v' (p.2.2 I.ζ) (p.2.2 I.z) (modular_uniform_below_budget l c₀ (zilber_pink_main p.2)) (modular_uniform_below_budget l c₀ (symTrueBlock p.2)) O t) := by
  have e1 : modular_uniform_below_budget l c₀ (zilber_pink_main p.2) = fun a => G.j (σ (G.U a)) := funext fun a => (h.2.2.2 a).1.symm
  have e2 : modular_uniform_below_budget l c₀ (symTrueBlock p.2) = fun a => G.j (σ (G.U' a)) := funext fun a => (h.2.2.2 a).2.symm
  rw [e1, e2, h.2.1 I.z, h.2.1 I.ζ]
  exact hP g M _ _ (G.j.comp (upper_companion (G.K T ξ) σ : G.K T ξ →+* L)) O l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ)
    (G.b T ξ) t
end

theorem exists_finset_iff {α : Type} [Finite α] (P : α → Prop) : ∃ B : Finset α, ∀ a, a ∈ B ↔ P a :=
  ⟨(Set.toFinite {a | P a}).toFinset, fun _ => Set.Finite.mem_toFinset _⟩

set_option maxHeartbeats 800000 in
theorem level_bound : MainReduction10 := by
  intro exists_remaining_witness hPeriodChart hSourceThree hHeightBound16 hHeightComparison hProjectorRealization existsBinaryField existsSmallSol existsUnitLift hConstStep hHeightAux hBetaInput hOptimalInput hApproxOf hLogLe hOneLeAPow hAuxInput hOptimalBound hJ2 hLeAux hBase g M m n lv
  classical
  have M0 : 0 < M := lv.2.1.choose_spec.1.1
  obtain ⟨c1, hPeriodChart⟩ := hPeriodChart g M m n lv
  obtain ⟨c2, hSourceThree⟩ := hSourceThree g M m n lv
  obtain ⟨remainingWitness, exists_remaining_witness⟩ := exists_remaining_witness g c2 (Fin n)
  obtain ⟨_, hHeightBound16⟩ := hHeightBound16 g M m n lv.1 M0
  obtain ⟨_, hConstStep⟩ := hConstStep g M m n lv
  refine ⟨(c1 + 1) * remainingWitness + 1 + (c1 + 1) + M + remainingWitness, ?_⟩
  intro L _ _ _ I c₀ t τ τ' S X Z T ξ ev N 𝔥 N₀ v K hD fibreInterpInt hInterpAux hEvalAux hN
  have hTwo := hD.two
  have hPowMono : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  obtain ⟨chartData, 𝒮, Γ, ρ, hC, s, hs, s1, s2, ofThreeIterates, hFrame⟩ := hPeriodChart L I c₀ t τ τ' S X Z T ξ ev N hD ((hPowMono (by omega)).trans fibreInterpInt)
  replace hC := hC.mono (hPowMono (Nat.le_add_right c1 1))
  have hXLePow : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨r, y, k, β, remaining_condition, R, hP, hG⟩ := exists_remaining_witness (Fin m) (X ^ (c1 + 1) : ℕ) (shiftedRenamedPoly chartData) 𝒮 Γ ρ (by exact_mod_cast hTwo.trans hXLePow)
    hC.size ⟨MvPolynomial.rename (finSuccEquiv n) chartData, by simp [shiftedRenamedPoly]⟩ hC.cast_val_of_dvd hC.hs hC.conn hC.matrixBlock hC.four hC.bound7
    (hSourceThree L I c₀ S X Z T ξ ev N _ chartData 𝒮 Γ ρ hD.mod hTwo hXLePow hC)
  have hL := hOptimalInput g M m n lv L I c₀ t τ τ' S X Z T ξ ev N _ chartData 𝒮 Γ ρ r y k β remaining_condition R hD hC hP
  have hκ : ∀ i, ∃ κ : SubFamily g, (∃ s, 0 < s ∧ hasExpAsymptotic (fun u => (β i u).2 I.z) s) → t.isLeft → κ ∈ diagonal_equalizer_stable g M ∧ CongruentMod 32 κ.1 1 ∧
      ∃ b, thetaConstantAtLevel M (sym b) c₀ ≠ 0 ∧ HasTaggedMatrixLimit (fun u => blockComponent3 false (β i u).1) b ∧
        HasTaggedMatrixLimit (fun u => blockComponent3 true (β i u).1) (act5 κ b) := fun i => by
    by_cases h : (∃ s, 0 < s ∧ hasExpAsymptotic (fun u => (β i u).2 I.z) s) ∧ t.isLeft
    · obtain ⟨κ, h1, h2⟩ := (hL i h.1).1 h.2
      exact ⟨κ, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨1, fun a b => (h ⟨a, b⟩).elim⟩
  choose κ hκ using hκ
  have hb := hD.mod.basis
  have hXiMem : ∀ i, ξ i ∈ integralClosureSubring T := fun i => mem_closure_of_nat_mul_mem hD.mod.pos (hD.mod.hs i).1
  have S0 : S I.z ≠ 0 := fun e => by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have : s.1 none = 0 := by
      have := reindex_finSuccEquiv_apply (fun i => val ev (T i)) 0
      rw [finSuccEquiv_zero, ← s1] at this
      rw [this, hQ, FrobeniusProjectiveFiltration.val_mul52 ev (hXiMem _) (FrobeniusProjectiveFiltration.aeval_mem _ hXiMem Q), hD.mod.ev_eq_matrix_expression, e, zero_mul]
    exact (hC.cast_val_of_dvd.mem s hs).1 (by simp [complexify2, shiftedRenamedPoly, this])
  have x0 : ξ I.z ≠ 0 := fun e => S0 (by rw [← hD.mod.ev_eq_matrix_expression, e, FrobeniusProjectiveFiltration.val_zero2])
  have hN' : (N₀ : ℝ) ≤ Real.exp (X ^ (c1 + 1) : ℕ) := by
    have a : (N₀ : ℝ) ≤ 2 ^ (X ^ (c1 + 1)) := by exact_mod_cast hN.trans (Nat.pow_le_pow_right (by norm_num) hXLePow)
    rw [← mul_one ((X ^ (c1 + 1) : ℕ) : ℝ), Real.exp_nat_mul]
    exact a.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)
  have s2' : sym (blockComponent3 false s.2.1) = τ := s2
  rcases hG s hs 𝔥 N₀ v K κ (s2' ▸ hInterpAux) hEvalAux hN' with hFirstCase3 | ⟨levelPowerOperator, hLevelPow, hLevelSpec, hl⟩
  · left
    rw [s2'] at hFirstCase3
    obtain ⟨𝔫, a, h1, h2, h3, h4, h5⟩ := hFirstCase3
    refine ⟨𝔫, a, h1, h2, h3, h4, h5.trans ?_⟩
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  refine Or.inr ⟨chartData, levelPowerOperator, hC.nd, hC.deg.trans (hPowMono (by omega)), hLevelPow, (exp_bound_to_pow_two hTwo hLevelSpec).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun l lp hlLarge hlPrime => ?_⟩
  have hMLtL : M < l := lt_trans (lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < X)) (hPowMono (by omega))) hlPrime
  have lo : Odd l := lp.odd_of_ne_two (by have := Nat.le_of_dvd M0 lv.1; omega)
  have hF : ∀ i v', (∃ s, 0 < s ∧ hasExpAsymptotic (fun u => (β i u).2 I.z) s) →
      IsSpanQuotient K remainingWitness fun γ : Γ => lam ρ l v v' (κ i) (R i) γ t := by
    intro i v' h
    rcases t with ⟨tVal, c₁⟩ | t
    · obtain ⟨adjointPairs, hkAddTwo, b, -, hLower⟩ := hκ i h rfl
      refine (hl l lp hlLarge i).1 ⟨b, hLower⟩ (fun e => S0 ?_) v'
      have hFalseMem : blockComponent3 false s.2.1 ∈ AnalyticUniformization.heightSubmodule g := (hC.periodPoints2 s hs).1.1
      have e2 : τ' = act2 (κ i).1 τ := by
        rw [← ofThreeIterates, ← s2', symTrueBlock, e]
        exact ((hLeAux g _).2 _ ((hJ2 g).2.2.2 _ _ hFalseMem).1).2.1
      obtain ⟨-, _, hk⟩ := hOneLeAPow g M lv c₀ (κ i) adjointPairs fun a b => dvd_trans (by norm_num) (hkAddTwo a b)
      rw [← hD.mod.ev_eq_matrix_expression, hD.ty.2.2.2.1, FrobeniusProjectiveFiltration.val_sub19 ev (hXiMem _) (hXiMem _), hD.mod.ev_eq_matrix_expression, hD.mod.ev_eq_matrix_expression,
        (hD.loc.2.2.2.2.2 c₁).1, (hD.loc.2.2.2.2.2 c₁).2, e2, (hk τ hD.loc.1 hD.loc.2.2.1).2.1, sub_self]
    · exact (hl l lp hlLarge i).2 ((hL i h).2 rfl)
  obtain ⟨u₀, approxTranslates, forAllBounded, hO, hUSpec⟩ := existsUnitLift n r y hP.pos hP.ind
  have uH := hUSpec.1
  obtain ⟨q₀, hq₀⟩ := hBase _ _ _ _ 𝒮 Γ hC.cast_val_of_dvd hC.conn.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, ok, hGSpec, hφ, hσ⟩ := hHeightComparison g M m n lv L I c₀ T ξ _ chartData 𝒮 Γ ρ l hb hXiMem hC lo _ hq₀ approxTranslates
  obtain ⟨evS, e1, -⟩ := hφ s hs
  have eT : (fun j => val evS (T j)) = fun j => val ev (T j) := funext fun j =>
    (reindex_finSuccEquiv_apply (fun j => val evS (T j)) j).symm.trans (by rw [← e1.1, s1, reindex_finSuccEquiv_apply])
  haveI := (hConstStep L I c₀ S X Z T ξ ev N l G hD.mod hTwo lp.pos ok).1
  have hUMem : ∀ a, G.U a ∈ integralClosureSubring T ∧ G.U' a ∈ integralClosureSubring T := fun a => by
    have := (hHeightBound16 L I c₀ S X Z T ξ ev N l G hD.mod hTwo lo ok).2.1 a
    have p0 : 0 < 2 ^ g * N := mul_pos (by positivity) hD.mod.pos
    exact ⟨mem_closure_of_nat_mul_mem p0 (by push_cast; exact this.1), mem_closure_of_nat_mul_mem p0 (by push_cast; exact this.2)⟩
  have hOver : FrobeniusProjectiveFiltration.Over (intPolyEval T) (MvPolynomial.X 0) (forAllBounded.comap G.j) := fun x => by
    have e : G.j (intPolyEval T x) = intPolyEval (fun i => upperRay r y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (intPolyEval T) = intPolyEval fun i => upperRay r y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun hGSpec.1 (finSuccEquiv n i)
        rw [reindex_finSuccEquiv_apply] at this
        simpa [intPolyEval] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (hO x).1), ?_⟩
    rw [(hAuxInput g M L ℂ G.j forAllBounded l v v 0 (intPolyEval T x) G.U G.U' t).1, e]
    exact (hO x).2
  have mem : ∀ i (γ : Γ), (upperRay r y u₀, actFiber γ.1 (β i u₀)) ∈ 𝒮 := fun i γ =>
    hC.cast_val_of_dvd.exists_stabilize_of_monotone _ γ.2 _ ((hP.monoElt i).2 u₀ uH)
  choose σ σa hComp13 using fun i (γ : Γ) => hσ _ (mem i γ) rfl
  have mul : ∀ i (x a : Γ), actFiber (x * a).1 (β i u₀) = actFiber x.1 (actFiber a.1 (β i u₀)) := fun i x a =>
    Prod.ext (((hJ2 _).2.2.2 a.1 _ (hC.hs _ ((hP.monoElt i).2 u₀ uH))).2.2.2 x.1) rfl
  have eqv : ∀ i i' (a b x : Γ), upper_companion (G.K T ξ) (σ i a) = upper_companion (G.K T ξ) (σ i' b) →
      upper_companion (G.K T ξ) (σ i (x * a)) = upper_companion (G.K T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [upper_companion_eq_iff G T ξ (hComp13 _ _) (hComp13 _ _)] at e ⊢
    have pa := (hC.periodPoints2 _ (mem i a)).1
    have pb := (hC.periodPoints2 _ (mem i' b)).1
    simp only [change_support_weight_bound, Prod.mk.injEq] at e ⊢
    rw [mul, mul, (hC.stab x _ (mem i a)).1, (hC.stab x _ (mem i a)).2, (hC.stab x _ (mem i' b)).1,
      (hC.stab x _ (mem i' b)).2]
    exact ⟨e.1, translate_mem_special_of_mem hOneLeAPow lv (hC.st _ _) lp.pos pa.1 pa.2.2.1 pb.1 pb.2.2.1 e.2.1,
      translate_mem_special_of_mem hOneLeAPow lv (hC.st _ _) lp.pos pa.2.1 pa.2.2.2.1 pb.2.1 pb.2.2.2.1 e.2.2⟩
  obtain ⟨H, H1, H2, hHBound⟩ := exists_normal_finiteIndex_congruence ρ (32 * l ^ 2 * M ^ 2) (by have := lp.pos; positivity)
  have hSigmaInv : ∀ i (a : Γ), ∀ h ∈ H, upper_companion (G.K T ξ) (σ i (h * a)) = upper_companion (G.K T ξ) (σ i a) := fun i a h hh => by
    rw [upper_companion_eq_iff G T ξ (hComp13 _ _) (hComp13 _ _)]
    have pa := (hC.periodPoints2 _ (mem i a)).1
    simp only [change_support_weight_bound, Prod.mk.injEq]
    rw [mul, (hC.stab h _ (mem i a)).1, (hC.stab h _ (mem i a)).2]
    obtain ⟨-, _, a1⟩ := hOneLeAPow g M lv c₀ _ (hC.st false h).1 (hC.st false h).2
    obtain ⟨-, _, a2⟩ := hOneLeAPow g M lv c₀ _ (hC.st true h).1 (hC.st true h).2
    exact ⟨rfl, ((a1 _ pa.1 pa.2.2.1).2.2 l lp.pos).2 (hHBound h hh _), ((a2 _ pa.2.1 pa.2.2.2.1).2.2 l lp.pos).2 (hHBound h hh _)⟩
  obtain ⟨I₀, hI⟩ := exists_finset_iff fun ι : G.K T ξ →ₐ[baseKernel T] L =>
    ∃ σ : L ≃ₐ[baseKernel T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = upper_companion _ σ
  have hI' : (⋃ i, Set.range fun γ => upper_companion (G.K T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨⟨w, q⟩, hp, up⟩ := hProjectorRealization g M m n lv L I c₀ T ξ _ chartData 𝒮 Γ ρ l G hb hXiMem hUMem hC lp.pos ok hφ s' h1
      obtain rfl : upperRay r y u₀ = w := hGSpec.1.trans (by simpa only [FrobeniusProjectiveFiltration.alg_equiv_fixes_var] using up.1.symm)
      obtain ⟨β', hBetaMem, rfl⟩ := hP.existsUnique_lift2 u₀ uH q hp
      obtain ⟨i, γ, hγ, e⟩ := hP.all β' hBetaMem
      exact ⟨i, ⟨γ, hγ⟩, (upper_companion_eq_iff G T ξ (hComp13 _ _) up).2 (by rw [e u₀ uH])⟩
  obtain ⟨hIBasis, hIdealBound⟩ := existsBinaryField n L T hb (G.K T ξ) _ I₀ hOver hI
  have z0 : ∀ i, (β i u₀).2 I.z ≠ 0 := fun i => by
    have : (β i u₀).2 I.z = _ := (hComp13 i 1).2.1 I.z
    rw [this]; simpa using x0
  have hValLt : ∀ i, forAllBounded.valuation ((β i u₀).2 I.z) < 1 → ∃ s, 0 < s ∧ hasExpAsymptotic (fun u => (β i u).2 I.z) s := fun i h => by
    have hBetaApplied := (hBetaInput g M m n lv L I c₀ T ξ _ chartData 𝒮 Γ ρ r y (β i) hb hXiMem hC (hP.monoElt i)).1 I.z
    obtain ⟨s, -, h2⟩ := existsSmallSol _ r y _ hBetaApplied ⟨u₀, uH, z0 i⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (hUSpec.2.2 _ _ _ _ (constant_one_admissible r y).1 hBetaApplied (constant_one_admissible r y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this)
  have hBranch := fun i (γ : Γ) v' (h : forAllBounded.valuation ((β i u₀).2 I.z) < 1) =>
    hOptimalBound g M m n lv L I c₀ t X T ξ _ chartData 𝒮 Γ ρ r y (β i) (remaining_condition i) l (R i) γ (κ i) u₀ forAllBounded v v' hb hXiMem hD.ty x0 hC (hP.monoElt i)
      hUSpec (z0 i) lp hMLtL (hP.remaining_condition i).1 (hP.remaining_condition i).2.2 (hP.wittVariables i false).1 (hP.wittVariables i false).2 (hκ i (hValLt i h))
  refine ⟨G, evS, forAllBounded.comap G.j, { hD with mod := { hD.mod with
      ev_eq_matrix_expression := fun i => by rw [← e1.2.1 i, hFrame]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, by rw [← s2, ← ofThreeIterates]; exact e1.2.2,
    hHeightAux g M m n lv L I c₀ t τ τ' S X Z T ξ ev N _ chartData 𝒮 Γ ρ l G hD hC lp lo ok, hOver, fun sIdx s' h => ?_, fun v' => ?_⟩
  · obtain ⟨ι, h1, h2⟩ := hIBasis (upper_companion _ s')
    have e : Place2 G T ξ (forAllBounded.comap G.j) (upper_companion _ s') = Place2 G T ξ (forAllBounded.comap G.j) ι := ValuationSubring.ext _ _ h2
    have a := transfer_iff G T ξ hAuxInput I (forAllBounded.comap G.j) s' l v v t
    rw [← Finset.mem_coe, ← hI', Set.mem_iUnion] at h1
    obtain ⟨i, γ, rfl⟩ := h1
    have b := comap_transfer_iff G T ξ hAuxInput I forAllBounded (hComp13 i γ) v v t
    rw [e] at a
    exact a.2.1.1 (b.2.1.2 ((hBranch i γ v (b.1.1 (a.1.2 h))).1 sIdx))
  · obtain ⟨B, hB⟩ := exists_finset_iff fun ι : G.K T ξ →ₐ[baseKernel T] L =>
      (Place2 G T ξ (forAllBounded.comap G.j) ι).valuation (G.x T ξ I.z) < 1 ∧
        SubmoduleModel l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) (Place2 G T ξ (forAllBounded.comap G.j) ι) t
    have sat : IsSaturated2 (forAllBounded.comap G.j) B := fun ι h ι' h2 => by
      have e : Place2 G T ξ (forAllBounded.comap G.j) ι = Place2 G T ξ (forAllBounded.comap G.j) ι' := ValuationSubring.ext _ _ h2
      rw [hB] at h ⊢
      rwa [← e]
    refine ⟨B, ?_, sat, fun s' h1 h2 => ?_⟩
    · have u := hLogLe _ k K remainingWitness (fun i => Set.range fun γ => upper_companion (G.K T ξ) (σ i γ)) B (fun i i' => ?_) fun i => ?_
      · rw [hI', ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset] at u
        have f := hIdealBound B sat
        have pos : 0 < I₀.card := Finset.card_pos.2 ⟨_, (hI _).2 ⟨1, fun _ _ => rfl, rfl⟩⟩
        refine le_trans (Nat.le_of_mul_le_mul_right ?_ pos) (Nat.mul_le_mul_right _ (by omega : remainingWitness ≤ _))
        calc B.card * K * I₀.card = B.card * I₀.card * K := by ring
          _ = (B ∩ I₀).card * K * Module.finrank (baseKernel T) (G.K T ξ) := by rw [f]; ring
          _ ≤ remainingWitness * I₀.card * Module.finrank (baseKernel T) (G.K T ξ) := Nat.mul_le_mul_right _ u
          _ = _ := by ring
      · rw [or_iff_not_imp_right, Set.not_disjoint_iff]
        rintro ⟨_, ⟨a, rfl⟩, b, e⟩
        ext ι
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x * a⁻¹ * b, by simpa using eqv i' i b a (x * a⁻¹) e⟩
        · rintro ⟨x, rfl⟩
          exact ⟨x * b⁻¹ * a, by simpa using eqv i i' a b (x * b⁻¹) e.symm⟩
      · by_cases h : forAllBounded.valuation ((β i u₀).2 I.z) < 1
        · exact hApproxOf Γ _ (fun γ => upper_companion (G.K T ξ) (σ i γ)) (fun γ => lam ρ l v v' (κ i) (R i) γ t) B K remainingWitness H (eqv i i) (hSigmaInv i) (fun a ha => (hBranch i a v' h).2
            ((comap_transfer_iff G T ξ hAuxInput I forAllBounded (hComp13 i a) v v' t).2.2.1 ((hB _).1 ha).2)) (hF i v' (hValLt i h))
        · have : ((B : Set _) ∩ Set.range fun γ => upper_companion (G.K T ξ) (σ i γ)) = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro _ ⟨h1, a, rfl⟩
            exact h ((comap_transfer_iff G T ξ hAuxInput I forAllBounded (hComp13 i a) v v' t).1.1 ((hB _).1 h1).1)
          rw [this]; simp
    · have a := transfer_iff G T ξ hAuxInput I (forAllBounded.comap G.j) s' l v v' t
      exact (hB _).2 ⟨a.1.2 h1, a.2.2.2 h2⟩
end Siegel2.uniformHeightOrSubspace
