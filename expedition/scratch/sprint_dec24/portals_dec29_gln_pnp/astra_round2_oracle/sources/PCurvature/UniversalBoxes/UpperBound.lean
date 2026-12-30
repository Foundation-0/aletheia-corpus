import PCurvature.UniversalBoxes.RegularRepresentation
import PCurvature.UniversalBoxes.OrbifoldFundamentalGroup
import PCurvature.UniversalBoxes.TaylorPolynomialApproximation
import PCurvature.VectorBundles.ApproximateSections

namespace PCurvatureTheory.Universal
open Filter Real Metric Polynomial

variable {P : Finset ℂ} {ν e : ℕ} {Γ : Type} [Group Γ] {s : Cochain P Γ} {word : Γ → List (Chart P × Chart P)}

theorem norm_holonomy_smul_le {G V : Type} [Monoid G] [NormedAddCommGroup V] [MulAction G V] {M : Cochain P G} {Λ : ℝ} (h : NormLE V M Λ) (h₀ : 0 ≤ Λ) (v : V) :
    ∀ γ, ‖holonomy M γ • v‖ ≤ Λ ^ γ.length * ‖v‖
  | [] => by simp
  | p :: γ => by grw [holonomy_cons, mul_smul, h _ _ _, norm_holonomy_smul_le h h₀ v γ, List.length_cons, pow_succ', mul_assoc]

theorem exists_discs (o : Disc P ν) {K : Set ℂ} (hK : IsCompact K) (hP : Disjoint K P) : ∃ Z : Finset (Disc P ν), o ∈ Z ∧ K ⊆ ⋃ a : Z, ball a.1.c a.1.r := by
  classical
  obtain ⟨Z, h⟩ := hK.elim_finite_subcover (fun a : Disc P ν => ball a.c a.r) (fun _ => isOpen_ball) fun z hz => by
    obtain ⟨a, rfl⟩ := Disc.exists_centre ν (Set.disjoint_left.1 hP hz)
    exact Set.mem_iUnion.2 ⟨a, mem_ball_self a.pos⟩
  exact ⟨insert o Z, by simp, h.trans (Set.iUnion₂_subset fun a ha => Set.subset_iUnion_of_subset ⟨a, by simp [ha]⟩ le_rfl)⟩

theorem IsInitial.upper (hs : IsInitial e s word) (he : 0 < e) (o : Disc P ν) (L : ℝ) :
    ∃ (Z : Finset (Disc P ν)) (ho : o ∈ Z), ∃ ε > 0, ∀ W, ∃ δ > 0, ∀ᶠ N : ℕ in atTop,
      ∀ (G V : Type) [Monoid G] [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] [DistribMulAction G V] [SMulCommClass G ℂ V] (M : Cochain P G),
        IsRep e M → NormLE V M (exp (δ * N)) → ∀ f, IsMember s Z W 1 ε N f → ∀ v : V, ‖v‖ ≤ 1 → ∃ u, IsSection M u ∧ AtMost u (pole P · ^ ((ν + 8) * N)) ∧
          ∀ z ∈ ball o.c o.r, ‖u o.chart z - ∑ g ∈ W, (f ⟨o, ho⟩ g).eval z • holonomy M (word g) • v‖ ≤ exp (-L * N) := by
  have one {a : Disc P ν} {z} (h : z ∈ ball a.c a.r) : z ∈ a.set 1 := a.set_one ▸ ball_subset_closedBall h
  have mem {a : Disc P ν} {z} (h : z ∈ a.set 1) : z ∈ a.chart.set := a.subset (a.mono (l := 6) h)
  obtain ⟨K, L', hK, hP, H⟩ := exists_section_near (P := P) he (ν + 5) L (K₀ := o.set 1) (isCompact_closedBall ..)
    (Set.disjoint_left.2 fun z hz => Chart.notMem (mem hz))
  obtain ⟨Z, ho, cover⟩ := exists_discs o hK hP
  obtain ⟨δ, hδ, H⟩ := H Z (·.1.chart) (fun a => ball a.1.c a.1.r) (fun a => ⟨isOpen_ball, fun z hz => mem (one hz)⟩) cover
  refine ⟨Z, ho, exp (-L') / 2, by positivity, fun W => ?_⟩
  obtain ⟨T, hW, hT⟩ := exists_border s W
  obtain ⟨l, hl⟩ : ∃ l : ℕ, ∀ g ∈ T, (word g).length ≤ l := ⟨_, fun g => T.le_sup (f := fun g => (word g).length)⟩
  have log : 0 < log (4 / 3) := log_pos (by norm_num)
  refine ⟨min δ (Real.log (4 / 3) / (l + 1)), by positivity, ?_⟩
  filter_upwards [H, (tendsto_pow_atTop_atTop_of_one_lt (r := (3 / 2 : ℝ)) (by norm_num)).eventually_ge_atTop T.card] with N H card G V _ _ _ _ _ _ M hM norm f hf v hv
  set Λ := exp (min δ (Real.log (4 / 3) / (l + 1)) * N)
  have Λ₁ : 1 ≤ Λ := one_le_exp (by positivity)
  have Λ₂ : Λ ^ (l + 1) ≤ (4 / 3) ^ N := by
    rw [← exp_nat_mul, ← exp_log (x := (4 / 3) ^ N) (by positivity), log_pow]
    grw [min_le_right]
    exact le_of_eq (by congr 1; push_cast; field_simp)
  obtain ⟨φ, hφ, hM'⟩ := hs.lift hM
  have sum {S : Finset Γ} (hS : S ⊆ T) {x : Γ → ℂ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ g ∈ S, ‖x g‖ ≤ b) : Λ * ‖∑ g ∈ S, x g • φ g • v‖ ≤ 2 ^ N * b := by
    have (g) (hg : g ∈ S) : ‖x g • φ g • v‖ ≤ b * Λ ^ l := by
      grw [norm_smul, h g hg, ← hφ, norm_holonomy_smul_le norm (exp_pos _).le, hv, mul_one, pow_le_pow_right₀ Λ₁ (hl g (hS hg))]
    grw [norm_sum_le_of_le _ this, Finset.sum_const, nsmul_eq_mul, Finset.card_le_card hS, card]
    calc _ = (3 / 2) ^ N * Λ ^ (l + 1) * b := by ring
      _ ≤ _ := by grw [Λ₂, ← mul_pow]; norm_num
  obtain ⟨u, hu, le, near⟩ := H G V M hM (norm.mono (by grw [← min_le_left δ])) (fun a z => ∑ g ∈ W, (f a g).eval z • φ g • v)
    (fun a => ⟨by fun_prop, fun z hz => by
      have := pole_pos P a.1.c
      have := pole_pos P z
      refine (le_mul_of_one_le_left (norm_nonneg _) Λ₁).trans ((sum hW (by positivity) fun g hg => hf.le a g hg z (one hz)).trans ?_)
      rw [← mul_pow, pow_mul, pow_succ' _ (ν + 4)]
      gcongr ?_ ^ N
      exact mul_le_mul (two_le_pole P z) (a.1.weight z (ball_subset_closedBall hz)).2 (by positivity) this.le⟩)
    fun a b z hz => by
      have eq := hM' (mem (one hz.1)) (mem (one hz.2))
      set t := s a.1.chart b.1.chart
      have shift : ∑ g ∈ W, (f a g).eval z • φ g • v = φ t • ∑ g ∈ T, (f a (t * g)).eval z • φ g • v := by
        rw [Finset.smul_sum]
        refine Finset.sum_of_injOn (t⁻¹ * ·) (mul_right_injective _).injOn (fun g hg => hT a.1.chart b.1.chart _ (by simpa [t] using hg)) (fun g _ h => ?_) fun g _ => ?_
        · simp [hf.zero a (t * g) fun k => h ⟨_, k, by simp⟩]
        · rw [smul_comm (φ t), ← mul_smul, ← map_mul, mul_inv_cancel_left]
      rw [shift, ← eq, Finset.sum_subset hW fun g _ h => by simp [hf.zero b g h], ← smul_sub, ← Finset.sum_sub_distrib]
      simp only [← sub_smul]
      refine (norm _ _ _).trans ((sum le_rfl (by positivity) fun g _ => hf.near a b g z ⟨one hz.1, one hz.2⟩).trans_eq ?_)
      rw [← mul_pow, mul_div_cancel₀ _ two_ne_zero, ← exp_nat_mul, mul_comm]
  exact ⟨u, hu, le, fun z hz => by simpa only [hφ] using near ⟨o, ho⟩ z ⟨hz, one hz⟩⟩

end PCurvatureTheory.Universal
