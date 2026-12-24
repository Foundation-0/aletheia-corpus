/- Reading edition
Shows that validity of analytic discs and chains of overlapping discs are preserved under
analytic maps between Siegel spaces, and that discs with equal center, radius and maps are
related.
-/

import P.Siegel.S.SiegelPeriodComparisonStatements
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)
variable {g g' : ℕ}

theorem valid_map_of_analytic {a : SubmoduleReindexing g} (ha : a.IsAnalyticDisc) {f : Point3 g → Point3 g'} (hf : AnalyticOnNhd ℂ f (heightSubmodule g))
    (hm : Set.MapsTo f (heightSubmodule g) (heightSubmodule g')) : (a.map f).IsAnalyticDisc :=
  ⟨ha.1, hf.comp ha.2.1 ha.2.2, hm.comp ha.2.2⟩

theorem chain_map_of_analytic {k : ℕ} {a b : SubmoduleReindexing g} (h : RelChain IntegralAdjoints k a b) {f : Point3 g → Point3 g'} (hf : AnalyticOnNhd ℂ f (heightSubmodule g))
    (hm : Set.MapsTo f (heightSubmodule g) (heightSubmodule g')) : RelChain IntegralAdjoints k (a.map f) (b.map f) := by
  obtain ⟨x, rfl, rfl, hx⟩ := h
  refine ⟨fun i => (x i).map f, rfl, rfl, fun i hi => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx i hi
  exact ⟨valid_map_of_analytic h1 hf hm, valid_map_of_analytic h2 hf hm, h3, h4, fun t ht => congrArg f (h5 ht)⟩

theorem related_of_eqOn_same_center {a b : SubmoduleReindexing g} (ha : a.IsAnalyticDisc) (hc : b.c = a.c) (hR : b.R = a.R) (h : Set.EqOn a.β b.β (ball a.c a.R)) :
    IntegralAdjoints a b := by
  have := ha.1
  refine ⟨ha, ⟨hR ▸ ha.1, ?_, ?_⟩, ?_, ?_, h.mono Set.inter_subset_left⟩
  · rw [hc, hR]
    exact ha.2.1.congr isOpen_ball h
  · rw [hc, hR]
    exact ha.2.2.congr h
  · rw [hc, hR, sub_self, norm_zero, min_self]
    positivity
  · rw [hc, hR, sub_self, sub_self, abs_zero, norm_zero]

theorem selectCoordinateBlock : boundedPrimeChain := by
  intro hSum hCubic hExponentBound hAAux hExistsC g k a ha
  obtain ⟨C, -, hE⟩ := hExistsC g
  have hs : ∀ b : SubmoduleReindexing g, b.IsAnalyticDisc → sym (b.β b.c) ∈ siegelProof g := fun b hb => hb.2.2 (mem_ball_self hb.1)
  have two : ∀ b b' : SubmoduleReindexing g, IntegralAdjoints b b' → Eqv 2 (sym (b.β b.c)) (sym (b'.β b'.c)) := by
    rintro b b' ⟨h1, h2, h3, -, h5⟩
    have hR := h1.1
    have hCenterDistLe : ‖b'.c - b.c‖ ≤ b.R / 10 := by
      rw [norm_sub_rev]
      exact h3.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have h7 : b'.c ∈ ball b.c b.R := by
      rw [mem_ball, dist_eq_norm]
      linarith
    have hBallAux := hAAux g b h1 _ h7
    rw [h5 ⟨h7, mem_ball_self h2.1⟩] at hBallAux
    have hCenterNormNonneg := norm_nonneg (b'.c - b.c)
    refine (((hE _ (hs b h1)).2.2.2 _ (hs b' h2)).2 _ ?_ hBallAux).2.1 2 ?_
    · rw [le_div_iff₀ (by linarith)]
      linarith
    · rw [div_le_iff₀ (by linarith)]
      linarith
  refine ⟨fun b hb => ?_, fun b => related_of_eqOn_same_center ha, fun G _ ρ A m γ hA ⟨L, hL, hLCond, hγ⟩ => ?_⟩
  · have key : b.IsAnalyticDisc ∧ Eqv (2 ^ k) (sym (a.β a.c)) (sym (b.β b.c)) := by
      obtain ⟨x, rfl, rfl, hx⟩ := hb
      induction k with
      | zero => exact ⟨ha, by simpa using (hE _ (hs _ ha)).2.2.1⟩
      | succ k ih =>
        obtain ⟨h1, h2⟩ := ih fun i hi => hx i (by omega)
        have h3 := hx k (by omega)
        refine ⟨h3.2.1, ?_⟩
        rw [pow_succ]
        exact (((hE _ (hs _ ha)).2.2.2 _ (hs _ h1)).2 _ (one_le_pow₀ one_le_two) h2).2.2.1 2 _ zero_le_two
          (two _ _ h3)
    exact ⟨key.1, key.2, fun g' f hf hm => ⟨valid_map_of_analytic ha hf hm, chain_map_of_analytic hb hf hm⟩⟩
  have han : ∀ δ : SubFamily g, AnalyticOnNhd ℂ (act5 δ) (heightSubmodule g) := fun δ => ((hCubic g).2.2 δ).1
  have hmp : ∀ δ : SubFamily g, Set.MapsTo (act5 δ) (heightSubmodule g) (heightSubmodule g) := fun δ v hVMem => ((hSum g).2.2.2 δ v hVMem).2.1
  have one : ∀ b b' : SubmoduleReindexing g, IntegralAdjoints b b' → RelChain IntegralAdjoints 1 b b' := fun b b' => (hExponentBound _ _ IntegralAdjoints (IntegralAdjoints (g := g)) 0 0 b b' b).2.2.2.1.1
  have cat : ∀ (i j : ℕ) (b b' b'' : SubmoduleReindexing g), RelChain IntegralAdjoints i b b' → RelChain IntegralAdjoints j b' b'' → RelChain IntegralAdjoints (i + j) b b'' :=
    fun i j b b' b'' => (hExponentBound _ _ IntegralAdjoints (IntegralAdjoints (g := g)) i j b b' b'').2.1
  have key : RelChain IntegralAdjoints (L.length * (k + 1) + 1) a (a.map (act5 (ρ L.prod))) := by
    clear hL hγ
    induction L with
    | nil =>
      simp only [List.length_nil, zero_mul, zero_add, List.prod_nil, map_one]
      exact one _ _ (related_of_eqOn_same_center ha rfl rfl fun t ht => ((hSum g).2.2.1 _ (ha.2.2 ht)).symm)
    | cons δ L ih =>
      have h1 := chain_map_of_analytic (ih fun x hx => hLCond x (List.mem_cons_of_mem _ hx)) (han (ρ δ)) (hmp _)
      have h2 : IntegralAdjoints ((a.map (act5 (ρ L.prod))).map (act5 (ρ δ))) (a.map (act5 (ρ δ * ρ L.prod))) :=
        related_of_eqOn_same_center (valid_map_of_analytic (valid_map_of_analytic ha (han _) (hmp _)) (han _) (hmp _)) rfl rfl fun t ht =>
          (((hSum g).2.2.2 _ _ (ha.2.2 ht)).2.2.2 _).symm
      have h3 := cat _ _ _ _ _ (cat _ _ _ _ _ (hA δ (hLCond δ List.mem_cons_self)) h1) (one _ _ h2)
      rw [List.prod_cons, map_mul, List.length_cons]
      convert h3 using 1
      ring
  subst hγ
  exact (hExponentBound _ _ IntegralAdjoints (IntegralAdjoints (g := g)) _ _ a _ a).1 (by gcongr)
    (related_of_eqOn_same_center (valid_map_of_analytic ha (han _) (hmp _)) rfl rfl fun _ _ => rfl) key

end Siegel2.uniformHeightOrSubspace
