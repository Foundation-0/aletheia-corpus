import ZilberPink.Siegel.HeightBound.PunctureStatements
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
variable {g g' : ℕ}

theorem chainElement_ok_map {a : El g} (ha : a.ok) {f : SymmetricCoordinateSpace g → SymmetricCoordinateSpace g'} (hf : AnalyticOnNhd ℂ f (HS g))
    (hm : Set.MapsTo f (HS g) (HS g')) : (a.map f).ok :=
  ⟨ha.1, hf.comp ha.2.1 ha.2.2, hm.comp ha.2.2⟩

theorem steps_adj_map {k : ℕ} {a b : El g} (h : Steps Adj k a b) {f : SymmetricCoordinateSpace g → SymmetricCoordinateSpace g'} (hf : AnalyticOnNhd ℂ f (HS g))
    (hm : Set.MapsTo f (HS g) (HS g')) : Steps Adj k (a.map f) (b.map f) := by
  obtain ⟨x, rfl, rfl, hx⟩ := h
  refine ⟨fun i => (x i).map f, rfl, rfl, fun i hi => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx i hi
  exact ⟨chainElement_ok_map h1 hf hm, chainElement_ok_map h2 hf hm, h3, h4, fun t ht => congrArg f (h5 ht)⟩

theorem adj_of_eqOn_ball {a b : El g} (ha : a.ok) (hc : b.c = a.c) (hR : b.R = a.R) (h : Set.EqOn a.β b.β (ball a.c a.R)) :
    Adj a b := by
  have := ha.1
  refine ⟨ha, ⟨hR ▸ ha.1, ?_, ?_⟩, ?_, ?_, h.mono Set.inter_subset_left⟩
  · rw [hc, hR]
    exact ha.2.1.congr isOpen_ball h
  · rw [hc, hR]
    exact ha.2.2.congr h
  · rw [hc, hR, sub_self, norm_zero, min_self]
    positivity
  · rw [hc, hR, sub_self, sub_self, abs_zero, norm_zero]

theorem ch : ChainLengthBoundOfParts := by
  intro j2 j3 stp ha2 eq1 g k a ha
  obtain ⟨C, -, hE⟩ := eq1 g
  have hs : ∀ b : El g, b.ok → sym (b.β b.c) ∈ siegel g := fun b hb => hb.2.2 (mem_ball_self hb.1)
  have two : ∀ b b' : El g, Adj b b' → Eqv 2 (sym (b.β b.c)) (sym (b'.β b'.c)) := by
    rintro b b' ⟨h1, h2, h3, -, h5⟩
    have hR := h1.1
    have h6 : ‖b'.c - b.c‖ ≤ b.R / 10 := by
      rw [norm_sub_rev]
      exact h3.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have h7 : b'.c ∈ ball b.c b.R := by
      rw [mem_ball, dist_eq_norm]
      linarith
    have h8 := ha2 g b h1 _ h7
    rw [h5 ⟨h7, mem_ball_self h2.1⟩] at h8
    have h9 := norm_nonneg (b'.c - b.c)
    refine (((hE _ (hs b h1)).2.2.2 _ (hs b' h2)).2 _ ?_ h8).2.1 2 ?_
    · rw [le_div_iff₀ (by linarith)]
      linarith
    · rw [div_le_iff₀ (by linarith)]
      linarith
  refine ⟨fun b hb => ?_, fun b => adj_of_eqOn_ball ha, fun G _ ρ A m γ hA ⟨L, hL, hLA, hγ⟩ => ?_⟩
  · have key : b.ok ∧ Eqv (2 ^ k) (sym (a.β a.c)) (sym (b.β b.c)) := by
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
    exact ⟨key.1, key.2, fun g' f hf hm => ⟨chainElement_ok_map ha hf hm, steps_adj_map hb hf hm⟩⟩
  have han : ∀ δ : Sp g, AnalyticOnNhd ℂ (actV δ) (HS g) := fun δ => ((j3 g).2.2 δ).1
  have hmp : ∀ δ : Sp g, Set.MapsTo (actV δ) (HS g) (HS g) := fun δ v hv => ((j2 g).2.2.2 δ v hv).2.1
  have one : ∀ b b' : El g, Adj b b' → Steps Adj 1 b b' := fun b b' => (stp _ _ Adj (Adj (g := g)) 0 0 b b' b).2.2.2.1.1
  have cat : ∀ (i j : ℕ) (b b' b'' : El g), Steps Adj i b b' → Steps Adj j b' b'' → Steps Adj (i + j) b b'' :=
    fun i j b b' b'' => (stp _ _ Adj (Adj (g := g)) i j b b' b'').2.1
  have key : Steps Adj (L.length * (k + 1) + 1) a (a.map (actV (ρ L.prod))) := by
    clear hL hγ
    induction L with
    | nil =>
      simp only [List.length_nil, zero_mul, zero_add, List.prod_nil, map_one]
      exact one _ _ (adj_of_eqOn_ball ha rfl rfl fun t ht => ((j2 g).2.2.1 _ (ha.2.2 ht)).symm)
    | cons δ L ih =>
      have h1 := steps_adj_map (ih fun x hx => hLA x (List.mem_cons_of_mem _ hx)) (han (ρ δ)) (hmp _)
      have h2 : Adj ((a.map (actV (ρ L.prod))).map (actV (ρ δ))) (a.map (actV (ρ δ * ρ L.prod))) :=
        adj_of_eqOn_ball (chainElement_ok_map (chainElement_ok_map ha (han _) (hmp _)) (han _) (hmp _)) rfl rfl fun t ht =>
          (((j2 g).2.2.2 _ _ (ha.2.2 ht)).2.2.2 _).symm
      have h3 := cat _ _ _ _ _ (cat _ _ _ _ _ (hA δ (hLA δ List.mem_cons_self)) h1) (one _ _ h2)
      rw [List.prod_cons, map_mul, List.length_cons]
      convert h3 using 1
      ring
  subst hγ
  exact (stp _ _ Adj (Adj (g := g)) _ _ a _ a).1 (by gcongr)
    (adj_of_eqOn_ball (chainElement_ok_map ha (han _) (hmp _)) rfl rfl fun _ _ => rfl) key

end SiegelZilberPink.SiegelHeightBound
