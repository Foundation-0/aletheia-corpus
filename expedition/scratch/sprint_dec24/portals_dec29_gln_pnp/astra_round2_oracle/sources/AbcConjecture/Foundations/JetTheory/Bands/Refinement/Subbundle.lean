module

public import AbcConjecture.Foundations.JetTheory.Bands.Refinement.Level
public import AbcConjecture.Foundations.JetTheory.Bands.Refinement.Grid

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Refine
open HCone HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {α α' : M.F} (h : Fil.Opp α α') {ϱ : ℕ}

def riseAt (ϱ f : ℕ) (x : Cv (Lev.frob K p) M) (i : ℕ) : ℝ :=
  rise (fun n => (cell₃ p h f 0 ϱ).z'.step n) (Finset.Icc (-(ϱ * p ^ f : ℕ)) (ϱ * p ^ f : ℕ))
    (Cv.gradedEval (f + i) (0 : K) (cell₃ p h (f + i) 0 ϱ) x)

theorem d1_chart {I : Type} [Fintype I] {e c : HarderNarasimhan.Cells M} {Γ Γ₀ Γ₁ : Set ℝ} (C : Chart e α α' ϱ Γ I)
    (h₁ : Fil.Keeps e.z e.z' α) (h₂ : Fil.Keeps e.z e.z' α') {f i₀ i i' : ℕ} {τ : ℤ → ℝ}
    (hτ : ∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) (hc : IsMix e c fun m => cell₃ p h (f + i) (τ m) ϱ) {X : Subbundle₂ M}
    (hX : X.FinDeg) (hXe : ∀ u : M.toPP.defEnd, (∀ S, Fil.KeepsSub e.z e.z' S → S.mapEnd u ≤ S) →
      ∀ q, (X.b q).mapEnd u ≤ X.b q)
    (g₀ : grid (p ^ (f + i₀)) 0 ⊆ Γ₀) (g₁ : ∀ k, grid (p ^ (f + i)) (τ (C.m k)) ⊆ Γ₁)
    (g' : grid (p ^ (f + i')) 0 ⊆ Γ) (s₀ : Γ₀ ⊆ Γ) (s₁ : Γ₁ ⊆ Γ) {δ₀ δ₁ β : ℝ} (hδ₀ : 2 / ((p ^ i : ℕ) : ℝ) ≤ δ₀)
    (hδ₁ : 2 / ((p ^ i' : ℕ) : ℝ) ≤ δ₁) (b₀ : val (C.E (C.below Γ₀ δ₀)) ≤ β) (b₁ : val (C.E (C.below Γ₁ δ₁)) ≤ β) :
    ValLat.d1 (Cv.gradedEval (f + i') (0 : K) (cell₃ p h (f + i') 0 ϱ) (Cv.gen (Lev.frob K p) f X hX))
      ((cell₃ p h (f + i') 0 ϱ).grSub Unit (Cv.gradedEval (f + i) (0 : K) c (Cv.gen (Lev.frob K p) f X hX))) ≤
      (8 + 16 * (2 * (ϱ * p ^ f : ℕ) + 1)) * β +
        2 * (riseAt h ϱ f (Cv.gen (Lev.frob K p) f X hX) i' - riseAt h ϱ f (Cv.gen (Lev.frob K p) f X hX) i₀) := by
  have pos : ∀ n, 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos
  have hN : (1 : ℝ) ≤ p ^ f := by exact_mod_cast pos f
  have zero : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have gf := (grid_subset p f i₀).trans g₀
  have hx := C.abs_floor_le (p := p) f
  have rep₀ := C.rep_cells_digit h h₁ h₂ f i₀ (g₀.trans s₀)
  have rep' := C.rep_cells_digit h h₁ h₂ f i' g'
  have repf := C.rep_cells_floor h h₁ h₂ f zero (gf.trans s₀)
  have rep := C.rep_mix hc (f := fun m k => ⌊p ^ (f + i) * C.a k + τ m⌋) fun k =>
    C.rep_cells_floor h h₁ h₂ (f + i) (hτ _) ((g₁ k).trans s₁)
  obtain ⟨d, repd⟩ := C.exists_rep' fun k =>
    (p ^ i : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + digit (p ^ i) (τ (C.m k)) (p ^ f * C.a k)
  have near : ValLat.d1 (Cv.gradedEval (f + i) (0 : K) d (Cv.gen (Lev.frob K p) f X hX))
      (Cv.gradedEval (f + i) (0 : K) c (Cv.gen (Lev.frob K p) f X hX)) ≤ 4 * val (C.E (C.below Γ₀ δ₀)) := by
    rw [gev_add_eq_gradedFiber_pullback, gev_add_eq_gradedFiber_pullback]
    refine C.d1_gradedFiber_le_of_agree_off repd rep (fun k hk => ?_) _ (by rw [det_nodeMat]; exact one_ne_zero)
    rw [← C.floor_eq hN (pos i) (hτ _) gf hδ₀ hk]
    congr 1
    push_cast; ring
  have kept : C.Kept C.m (C.ungradedFiber (fun k => ⌊(p : ℝ) ^ f * C.a k⌋) (ϱ * p ^ f) (X.jet (nodeMat (0 : K)) _)) :=
    Tiles.kept_ufib_of_stable fun m => stable_jet X (by rw [C.P_mul, Set.inter_self])
      (fun q => stable_iff_mapEnd.2 (hXe _ (C.keeps m) q)) _ _
  have core := C.d1_core (x := fun k => ⌊(p : ℝ) ^ f * C.a k⌋) kept
    (s := Finset.Icc (-(ϱ * p ^ f : ℕ)) (ϱ * p ^ f : ℕ))
    (c' := fun k => (p ^ i' : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + digit (p ^ i') 0 (p ^ f * C.a k))
    (fun k => Finset.mem_Icc.2 (abs_le.1 ((abs_neg _).trans_le (hx k))))
    (fun k l e => by simp only [e, add_le_add_iff_left])
    (C.refines hN (pos i) (pos i') (θ := τ) (θ' := fun _ => 0) (fun _ => zero)
      (fun k => by simpa only [Nat.cast_pow, ← pow_add] using g₁ k) hδ₁)
    (C.refines hN (pos i₀) (pos i) (θ := fun _ => 0) hτ
      (fun k => by simpa only [Nat.cast_pow, ← pow_add] using g₀) hδ₀)
  have steps : (fun n : ℤ => (cell₃ p h f 0 ϱ).z'.step n) =
      fun n => C.E {k | n ≤ (-fun k => ⌊(p : ℝ) ^ f * C.a k⌋) k} := funext fun n => by
    simp only [(repf n).2, add_zero, Pi.neg_apply, ← Int.cast_neg, Int.cast_le]
  rw [← Tiles.gev_eq_iterated_gr p hx f i₀ hX (fun k => digit_mem (pos _) le_rfl _) rep₀,
    ← Tiles.gev_eq_iterated_gr p hx f i' hX (fun k => digit_mem (pos _) le_rfl _) rep',
    ← Tiles.gev_eq_iterated_gr p hx f i hX (fun k => digit_mem (pos _) (hτ _).1 _) repd, ← steps] at core
  have card : ((Finset.Icc (-(ϱ * p ^ f : ℕ) : ℤ) (ϱ * p ^ f : ℕ)).card : ℝ) = 2 * (ϱ * p ^ f : ℕ) + 1 := by
    rw [Int.card_Icc, show ((ϱ * p ^ f : ℕ) : ℤ) + 1 - -(ϱ * p ^ f : ℕ) = (2 * (ϱ * p ^ f) + 1 : ℕ) by push_cast; ring,
      Int.toNat_natCast]
    push_cast; ring
  rw [card] at core
  rw [rep'.grSub, riseAt, riseAt]
  have L : (0 : ℝ) ≤ 2 * (ϱ * p ^ f : ℕ) + 1 := by positivity
  refine (ValLat.d1_triangle _ _ _).trans ((add_le_add core ((C.d1_gr_le _ _ _).trans near)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left b₀ L, mul_le_mul_of_nonneg_left b₁ L]

theorem subbundle_gradedFiber_refine (ϱ f : ℕ) {X : Subbundle₂ M} (hX : X.FinDeg) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ (e c : HarderNarasimhan.Cells M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ u : M.toPP.defEnd, (∀ S, Fil.KeepsSub e.z e.z' S → S.mapEnd u ≤ S) → ∀ q, (X.b q).mapEnd u ≤ X.b q) →
      Fil.Keeps e.z e.z' α → Fil.Keeps e.z e.z' α' → IsMix e c (fun m => cell₃ p h j (τ m) ϱ) → ∀ᶠ j' in atTop,
        ValLat.d1 (Cv.gradedEval j' (0 : K) (cell₃ p h j' 0 ϱ) (Cv.gen (Lev.frob K p) f X hX))
          ((cell₃ p h j' 0 ϱ).grSub Unit (Cv.gradedEval j (0 : K) c (Cv.gen (Lev.frob K p) f X hX))) ≤ η := by
  have bdd : BddAbove (Set.range (riseAt h ϱ f (Cv.gen (Lev.frob K p) f X hX))) :=
    ⟨_, Set.forall_mem_range.2 fun _ => rise_le _ _ _⟩
  obtain ⟨i₀, hi₀⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ i, riseAt h ϱ f (Cv.gen (Lev.frob K p) f X hX) i)
    (show 0 < η / 4 by positivity))
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 8 + 16 * (2 * (ϱ * p ^ f : ℕ) + 1) := ⟨_, rfl⟩
  have hL' : 0 < L := by rw [hL]; positivity
  have hβ : 0 < η / 2 / L := by positivity
  obtain ⟨δ₀, hδ₀, b₀⟩ := exists_below α α' ϱ (finite_grid (pow_pos' p (f + i₀)) 0 _ _) hβ
  obtain ⟨i₁, hi₁⟩ := exists_mesh p hδ₀
  filter_upwards [eventually_ge_atTop (f + i₁)] with j hj e c τ hτ hXe h₁ h₂ hc
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hj)
  have fin : ∀ a b, ((⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, grid (p ^ (f + i)) (τ m)) ∩ Set.Icc a b).Finite := fun a b => by
    rw [Set.iUnion₂_inter]
    exact (Set.finite_Icc _ _).biUnion fun m _ => finite_grid (pow_pos' p _) _ _ _
  obtain ⟨δ₁, hδ₁, b₁⟩ := exists_below α α' ϱ (fin _ _) hβ
  obtain ⟨i₂, hi₂⟩ := exists_mesh p hδ₁
  filter_upwards [eventually_ge_atTop (f + i₂)] with j' hj'
  obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hj')
  obtain ⟨I, _, ⟨C⟩⟩ := exists_chart p h ϱ e h₁ h₂ (Γ := grid (p ^ (f + i')) 0 ∪ (grid (p ^ (f + i₀)) 0 ∪
    ⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, grid (p ^ (f + i)) (τ m))) (by
      rw [Set.union_inter_distrib_right, Set.union_inter_distrib_right]
      exact (finite_grid (pow_pos' p _) _ _ _).union ((finite_grid (pow_pos' p _) _ _ _).union (fin _ _)))
  have s₀ := (Set.subset_union_left (s := grid (p ^ (f + i₀)) 0)).trans (Set.subset_union_right
    (s := grid (p ^ (f + i')) 0) (t := _ ∪ ⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, grid (p ^ (f + i)) (τ m)))
  have s₁ := (Set.subset_union_right (s := grid (p ^ (f + i₀)) 0)).trans (Set.subset_union_right
    (s := grid (p ^ (f + i')) 0) (t := _ ∪ ⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, grid (p ^ (f + i)) (τ m)))
  refine (d1_chart h C h₁ h₂ hτ hc hX hXe subset_rfl
    (fun k => Set.subset_biUnion_of_mem (u := fun m => grid (p ^ (f + i)) (τ m)) (abs_le.1 (C.m_le k)))
    Set.subset_union_left s₀ s₁ (hi₁ i (by omega)) (hi₂ i' (by omega)) (b₀ _ _ _ C s₀) (b₁ _ _ _ C s₁)).trans ?_
  rw [← hL, mul_div_cancel₀ _ hL'.ne']
  linarith [le_ciSup bdd i']
end AbcFoundations.JetTheory.Refine
