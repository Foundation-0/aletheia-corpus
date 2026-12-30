module

public import AbcConjecture.Foundations.JetTheory.Bands.Descent

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N M' N' : FiniteLengthSystem.{0} K}

variable (p) in
structure StarCone (𝒦 : Set (M.F × N.F)) : Prop where
  closed : IsClosed 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦
  fib : ∀ (z : OnePoint (ZMod p) → M.F) (z' : OnePoint (ZMod p) → N.F) s, (∀ v, (z v, z' v) ∈ 𝒦) →
    (hAll z (rat p s), hAll z' (rat p s)) ∈ 𝒦

theorem hAll_mapF (φ : M.toPP.Hom N.toPP) (h : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit A) = FiniteLengthSystem.lg A)
    (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) :
    hAll (fun v => FiniteLengthSystem.mapFiltration₂ φ h (z v)) t = FiniteLengthSystem.mapFiltration₂ φ h (hAll z t) :=
  hInf_hom p _ (fun v => z (Function.invFun (rat p) v)) t φ h

namespace StarCone
variable {𝒦 : Set (M.F × N.F)} (h𝒦 : StarCone p 𝒦)
include h𝒦
theorem comap (φ : M'.toPP.Hom M.toPP) (h : ∀ A : M'.Sub Unit, FiniteLengthSystem.lg (M := M) (φ.app Unit A) = FiniteLengthSystem.lg A)
    (ψ : N'.toPP.Hom N.toPP) (k : ∀ A : N'.Sub Unit, FiniteLengthSystem.lg (M := N) (ψ.app Unit A) = FiniteLengthSystem.lg A) :
    StarCone p {x : M'.F × N'.F | (FiniteLengthSystem.mapFiltration₂ φ h x.1, FiniteLengthSystem.mapFiltration₂ ψ k x.2) ∈ 𝒦} where
  closed := h𝒦.closed.preimage ((isometry_mapFiltration₃ φ h).continuous.prodMap (isometry_mapFiltration₃ ψ k).continuous)
  smul c x hx := by simpa only [Set.mem_ofPred_eq, mapFiltration_smul₃] using h𝒦.smul c _ hx
  box x hx y hy := by simpa only [Set.mem_ofPred_eq, mapFiltration_box₂] using h𝒦.box _ hx _ hy
  fib z z' s hz := by simpa only [Set.mem_ofPred_eq, hAll_mapF] using h𝒦.fib _ _ s hz

theorem indMean_mem {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) (n : ℕ) :
    (indMean x n, indMean y n) ∈ 𝒦 := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    have ht : (1 / (n + 2) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩
    rw [indMean, indMean, geo_eq_box _ _ ht, geo_eq_box _ _ ht]
    exact h𝒦.box (_, _) (h𝒦.smul _ (indMean x n, indMean y n) ih) (_, _) (h𝒦.smul _ (x _, y _) (h (n + 1)))

theorem mem_of_tendsto_half {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) {u : M.F} {v : N.F}
    (hx : Tendsto (indMean x) atTop (𝓝 ((1 / 2 : ℝ≥0) • u)))
    (hy : Tendsto (indMean y) atTop (𝓝 ((1 / 2 : ℝ≥0) • v))) : (u, v) ∈ 𝒦 := by
  have half := h𝒦.closed.mem_of_tendsto (hx.prodMk_nhds hy) (Eventually.of_forall (h𝒦.indMean_mem h))
  simpa [← mul_smul] using h𝒦.smul 2 _ half

variable {a : Act (FinitaryGL p) M} {b : Act (FinitaryGL p) N}
theorem act (g g' : FinitaryGL p) : StarCone p {x : M.F × N.F | (a.fil g x.1, b.fil g' x.2) ∈ 𝒦} :=
  h𝒦.comap _ (a.lg g Unit) _ (b.lg g' Unit)

variable [IsAlgClosed K] (hM : M.mass = 1) (hN : N.mass = 1) {X : Member a} {X' : Member b}
  (B : BandSystem X) (B' : BandSystem X')
include hM hN
theorem legs (g : FinitaryGL p) (hF : ∀ s, (X.F (g.1 (vecAt s)), X'.F (g.1 (vecAt s))) ∈ 𝒦)
    (hH : ∀ s, (X.H (coact g (formAt s)), X'.H (coact g (formAt s))) ∈ 𝒦) (γ s) :
    (a.fil g ((B.prof γ).leg s), b.fil g ((B'.prof γ).leg s)) ∈ 𝒦 := by
  have h := h𝒦.act (a := a) (b := b) g g
  have leg : ∀ s, (X.leg s, X'.leg s) ∈ {x : M.F × N.F | (a.fil g x.1, b.fil g x.2) ∈ 𝒦} := fun s => by
    refine h.smul _ (_, _) (h.box (_, _) ?_ (_, _) ?_)
    · simpa only [Set.mem_ofPred_eq, Member.F_g _ g _ (vecAt_ne_zero s)] using hF s
    · simpa only [Set.mem_ofPred_eq, Member.H_g _ g _ (finForm_formAt s)] using hH s
  exact B.cone₂ hM hN B' _ h.closed h.smul h.box leg
    (fun l s => h.fib _ _ s fun v => h.smul l _ (leg v)) γ s

theorem frame (g : FinitaryGL p) (n : ℕ)
    (hF : ∀ m > n, ∀ s, (X.F ((g * finitarySwap p 1 m).1 (vecAt s)), X'.F ((g * finitarySwap p 1 m).1 (vecAt s))) ∈ 𝒦)
    (hH : ∀ m > n, ∀ s, (X.H (coact (g * finitarySwap p 1 m) (formAt s)), X'.H (coact (g * finitarySwap p 1 m) (formAt s))) ∈ 𝒦)
    (γ) : ((B.prof γ).F (g.1 (e p 0)), (B'.prof γ).F (g.1 (e p 0))) ∈ 𝒦 ∧
      ((B.prof γ).H (coact g (eStar p 0)), (B'.prof γ).H (coact g (eStar p 0))) ∈ 𝒦 := by
  have h := h𝒦.act (a := a) (b := b) g g
  have leg : ∀ s l, (a.fil (finitarySwap p 1 (l + n + 1)) ((B.prof γ).leg s), b.fil (finitarySwap p 1 (l + n + 1))
      ((B'.prof γ).leg s)) ∈ {x : M.F × N.F | (a.fil g x.1, b.fil g x.2) ∈ 𝒦} := fun s l => by
    simpa only [Set.mem_ofPred_eq, ← Act.fil_mul] using
      h𝒦.legs hM hN B B' _ (hF (l + n + 1) (by omega)) (hH (l + n + 1) (by omega)) γ s
  constructor
  · simpa only [Set.mem_ofPred_eq, Member.F_g _ g _ (e_ne_zero 0)] using
      h.mem_of_tendsto_half (leg _) ((B.prof γ).tendsto_legs n).1 ((B'.prof γ).tendsto_legs n).1
  · simpa only [Set.mem_ofPred_eq, Member.H_g _ g _ (finForm_eStar 0)] using
      h.mem_of_tendsto_half (leg _) ((B.prof γ).tendsto_legs n).2 ((B'.prof γ).tendsto_legs n).2
end StarCone

private theorem plane_at (g : FinitaryGL p) {m : ℕ} (hm : 0 < m) (h : g.1 (e p m) = e p m)
    (h' : coact g (eStar p m) = eStar p m) :
    (∀ s : ZMod p, (g * finitarySwap p 1 m).1 (vecAt s) = g.1 (e p 0) + s • e p m) ∧
    (g * finitarySwap p 1 m).1 (vecAt OnePoint.infty) = e p m ∧
    (∀ s : ZMod p, coact (g * finitarySwap p 1 m) (formAt s) = s • coact g (eStar p 0) - eStar p m) ∧
    coact (g * finitarySwap p 1 m) (formAt OnePoint.infty) = coact g (eStar p 0) := by
  have s0 : Equiv.swap 1 m 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have v : ∀ i, (g * finitarySwap p 1 m).1 (e p i) = g.1 (e p (Equiv.swap 1 m i)) := fun i => by
    rw [← finitaryPerm_basis _ (swap_fin 1 m)]; rfl
  have f : ∀ i, coact (g * finitarySwap p 1 m) (eStar p i) = coact g (eStar p (Equiv.swap 1 m i)) := fun i => by
    rw [← coact_finitaryPerm_dualBasis _ (swap_fin 1 m)]; rfl
  refine ⟨fun s => ?_, ?_, fun s => ?_, ?_⟩
  · change (g * finitarySwap p 1 m).1 (e p 0 + s • e p 1) = _
    rw [map_add, _root_.map_smul, v, v, s0, Equiv.swap_apply_left, h]
  · change (g * finitarySwap p 1 m).1 (e p 1) = _
    rw [v, Equiv.swap_apply_left, h]
  · change s • coact (g * finitarySwap p 1 m) (eStar p 0) - coact (g * finitarySwap p 1 m) (eStar p 1) = _
    rw [f, f, s0, Equiv.swap_apply_left, h']
  · change coact (g * finitarySwap p 1 m) (eStar p 0) = _
    rw [f, s0]

theorem StarCone.pair {𝒦 : Set (M.F × N.F)} (h𝒦 : StarCone p 𝒦) {a : Act (FinitaryGL p) M} {b : Act (FinitaryGL p) N}
    [IsAlgClosed K] (hM : M.mass = 1) (hN : N.mass = 1) {X : Member a} {X' : Member b}
    (B : BandSystem X) (B' : BandSystem X') {d : Vec p} {φ : Form p} (hφ : FinForm p φ) (hd : φ d = 1)
    (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦)
    (hH : ∀ᶠ m in atTop, ∀ s : ZMod p, (X.H (s • φ - eStar p m), X'.H (s • φ - eStar p m)) ∈ 𝒦)
    (hH₀ : (X.H φ, X'.H φ) ∈ 𝒦) (γ) :
    ((B.prof γ).F d, (B'.prof γ).F d) ∈ 𝒦 ∧ ((B.prof γ).H φ, (B'.prof γ).H φ) ∈ 𝒦 := by
  obtain ⟨g, hg⟩ := FinitaryGL.exists_frame (n := 1) (fun _ => d) (fun _ => φ) (fun _ => hφ) fun i j => by
    rw [hd, Subsingleton.elim i j, ite_eq_left rfl]
  obtain ⟨rfl, rfl⟩ : g.1 (e p 0) = d ∧ coact g (eStar p 0) = φ := hg 0
  have far : ∀ᶠ m in atTop, g.1 (e p m) = e p m := g.2
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((far.and (FinitaryGL.coact_eStar g)).and (hF.and hH))
  refine h𝒦.frame hM hN B B' g n (fun m hm s => ?_) (fun m hm s => ?_) γ
  all_goals
    obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ := hn m hm.le
    obtain ⟨p₁, p₂, p₃, p₄⟩ := plane_at g (Nat.zero_lt_of_lt hm) h₁ h₂
  · induction s using OnePoint.rec with
    | infty => rwa [p₂]
    | coe s => rw [p₁]; exact h₄ s
  · induction s using OnePoint.rec with
    | infty => rwa [p₄]
    | coe s => rw [p₃]; exact h₅ s

theorem FinForm.exists_coord {φ : Form p} (h : FinForm p φ) : ∃ l, φ (e p l) ≠ 0 := by
  by_contra! h0
  exact h.1 (Finsupp.lhom_ext' fun l => LinearMap.ext_ring (h0 l))

private theorem over_far {i : ℕ} {φ : Form p} (hφ : FinForm p φ) (hi : ∀ l < i, φ (e p l) = 0) :
    ∀ᶠ m in atTop, ∀ s : ZMod p, FinForm p (s • φ - eStar p m) ∧ ∀ l < i, (s • φ - eStar p m) (e p l) = 0 := by
  filter_upwards [hφ.2, eventually_ge_atTop i] with m hm him s
  refine ⟨⟨fun h => ?_, ?_⟩, fun l hl => ?_⟩
  · simpa [hm] using LinearMap.congr_fun h (e p m)
  · filter_upwards [hφ.2, eventually_gt_atTop m] with n hn hmn
    simp [hn, hmn.ne]
  · simp [hi l hl, (hl.trans_le him).ne']

private theorem over_eStar {i l : ℕ} (h : i ≤ l) (c : ZMod p) : ∀ k < i, (c • eStar p l) (e p k) = 0 :=
  fun k hk => by simp [(hk.trans_le h).ne']

private theorem e_apply (l m : ℕ) : e p l m = if m = l then 1 else 0 := eStar_e m l

private theorem far_line {i m : ℕ} (h : i < m) (s : ZMod p) :
    e p i + s • e p m ≠ 0 ∧ ∀ l ∈ (e p i + s • e p m).support, i ≤ l := by
  refine ⟨fun h0 => ?_, fun l hl => ?_⟩
  · simpa [e_apply, h.ne] using DFunLike.congr_fun h0 i
  · by_contra hlt
    have hlt := not_le.1 hlt
    simp [e_apply, hlt.ne, (hlt.trans h).ne] at hl

private theorem far_e {i m : ℕ} (h : i ≤ m) : ∀ l ∈ (e p m).support, i ≤ l := fun l hl => by
  have : l = m := by simpa [e_apply] using hl
  omega

private theorem independent_e {i : ℕ} {d : Vec p} (h₀ : d ≠ 0) (hi : d.support ⊆ Finset.range i) :
    LinearIndependent (ZMod p) ![d, e p i] := by
  have hd : d i = 0 := by
    by_contra h
    simpa using hi (Finsupp.mem_support_iff.2 h)
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  have ht : t = 0 := by simpa [e_apply, hd] using DFunLike.congr_fun h i
  exact ⟨by simpa [ht, h₀] using h, ht⟩

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem Member.flat_add_right {a : Act (FinitaryGL p) M} (X : Member a) {d d' : Vec p}
    (h : LinearIndependent (ZMod p) ![d, d']) : X.F (d + d') ⊞₂ X.F d' = X.F d ⊞₂ X.F d' :=
  (X.line_box_line_eq_of_span_eq h <| Submodule.span_eq_span
    (Set.pair_subset (Submodule.mem_span_pair.2 ⟨1, -1, by simp⟩) (Submodule.mem_span_pair.2 ⟨0, 1, by simp⟩))
    (Set.pair_subset (Submodule.mem_span_pair.2 ⟨1, 1, by simp⟩) (Submodule.mem_span_pair.2 ⟨0, 1, by simp⟩))).symm

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem eq_of_flat {a : Act (FinitaryGL p) M} (X : Member a) {i : ℕ} {d : Vec p} (h₀ : d ≠ 0)
    (hi : d.support ⊆ Finset.range i) : X.F d = X.F (d + e p i) ⊞₂ X.f i ⊞₂ X.h i := by
  have hd : eStar p i d = 0 := by
    by_contra h
    simpa using hi (Finsupp.mem_support_iff.2 h)
  have hne : eStar p i (e p i) ≠ 0 := by simp
  have opp := X.opp' (finForm_eStar i) hne
  rw [X.flat_add_right (independent_e h₀ hi)]
  exact (Par.cancel opp ((opp.keeps_iff _).1 (X.compatible_self.keepsF (finForm_eStar i) hne h₀ (.inl hd)))).symm

namespace StarCone
variable {𝒦 : Set (M.F × N.F)} (h𝒦 : StarCone p 𝒦) {a : Act (FinitaryGL p) M} {b : Act (FinitaryGL p) N}
  [IsAlgClosed K] (hM : M.mass = 1) (hN : N.mass = 1) {X : Member a} {X' : Member b}
  (B : BandSystem X) (B' : BandSystem X') {i : ℕ}
  (hH : ∀ φ, FinForm p φ → (∀ l < i, φ (e p l) = 0) → (X.H φ, X'.H φ) ∈ 𝒦)
include h𝒦 hM hN hH

theorem pair_over {d : Vec p} {φ : Form p} (hφ : FinForm p φ) (hi : ∀ l < i, φ (e p l) = 0) (hd : φ d = 1)
    (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦) (γ) :
    ((B.prof γ).F d, (B'.prof γ).F d) ∈ 𝒦 ∧ ((B.prof γ).H φ, (B'.prof γ).H φ) ∈ 𝒦 :=
  h𝒦.pair hM hN B B' hφ hd hF ((over_far hφ hi).mono fun _ h s => hH _ (h s).1 (h s).2) (hH φ hφ hi) γ

theorem line {d₀ : Vec p} (h₀ : d₀ ≠ 0) (hi : d₀.support ⊆ Finset.range i)
    (hF : ∀ (c : ZMod p) (d : Vec p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) → (X.F (c • d₀ + d), X'.F (c • d₀ + d)) ∈ 𝒦)
    (γ) : ((B.prof γ).F d₀, (B'.prof γ).F d₀) ∈ 𝒦 := by
  have hd : eStar p i d₀ = 0 := by
    by_contra h
    simpa using hi (Finsupp.mem_support_iff.2 h)
  have main : ∀ c : ZMod p, ((B.prof γ).F (c • d₀ + e p i), (B'.prof γ).F (c • d₀ + e p i)) ∈ 𝒦 ∧
      ((B.prof γ).h i, (B'.prof γ).h i) ∈ 𝒦 := fun c => by
    refine h𝒦.pair_over hM hN B B' hH (finForm_eStar i) (by simpa using over_eStar (p := p) (le_refl i) 1)
      (by simp [hd]) ?_ γ
    filter_upwards [eventually_gt_atTop i] with m hm
    refine ⟨by simpa using hF 0 _ (e_ne_zero m) (far_e hm.le), fun s => ?_⟩
    rw [add_assoc]
    exact hF c _ (far_line hm s).1 (far_line hm s).2
  have m₀ := main 0
  have m₁ := main 1
  simp only [_root_.zero_smul, zero_add, one_smul] at m₀ m₁
  rw [eq_of_flat (B.prof γ) h₀ hi, eq_of_flat (B'.prof γ) h₀ hi]
  exact h𝒦.box (_, _) (h𝒦.box (_, _) m₁.1 (_, _) m₀.1) (_, _) m₀.2

theorem all (hF : ∀ d : Vec p, ¬ d.support ⊆ Finset.range i → (X.F d, X'.F d) ∈ 𝒦) (γ) :
    (∀ d, d ≠ 0 → ((B.prof γ).F d, (B'.prof γ).F d) ∈ 𝒦) ∧
      ∀ φ, FinForm p φ → (∀ l < i, φ (e p l) = 0) → ((B.prof γ).H φ, (B'.prof γ).H φ) ∈ 𝒦 := by
  have out : ∀ (d : Vec p) (l : ℕ), i ≤ l → d l ≠ 0 → (X.F d, X'.F d) ∈ 𝒦 := fun d l hl h => hF d fun hs => by
    have := Finset.mem_range.1 (hs (Finsupp.mem_support_iff.2 h))
    omega
  have far : ∀ (d : Vec p) (l : ℕ), i ≤ l → d l ≠ 0 → ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦 := fun d l hl h => by
    filter_upwards [eventually_gt_atTop l] with m hm
    exact ⟨out _ m (by omega) (by simp [e_apply]), fun s => out _ l hl (by simpa [e_apply, hm.ne] using h)⟩
  refine ⟨fun d hd => ?_, fun φ hφ hi => ?_⟩
  · by_cases hi : d.support ⊆ Finset.range i
    · refine h𝒦.line hM hN B B' hH hd hi (fun c v hv hv' => ?_) γ
      obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hv
      have hdl : d l = 0 := by
        by_contra h
        exact (Finset.mem_range.1 (hi (Finsupp.mem_support_iff.2 h))).not_ge (hv' l hl)
      exact out _ l (hv' l hl) (by simpa [hdl] using hl)
    · obtain ⟨l, hl, hil⟩ := Finset.not_subset.1 hi
      have hl := Finsupp.mem_support_iff.1 hl
      have hil : i ≤ l := by simpa using hil
      exact (h𝒦.pair_over hM hN B B' hH ((finForm_eStar l).smul (inv_ne_zero hl)) (over_eStar hil _)
        (inv_mul_cancel₀ hl) (far d l hil hl) γ).1
  · obtain ⟨l, hl⟩ := hφ.exists_coord
    have hil : i ≤ l := not_lt.1 fun h => hl (hi l h)
    exact (h𝒦.pair_over hM hN B B' hH hφ hi (d := (φ (e p l))⁻¹ • e p l) (by simp [hl])
      (far _ l hil (by simp [e_apply, hl])) γ).2
end StarCone

end AbcFoundations.JetTheory
