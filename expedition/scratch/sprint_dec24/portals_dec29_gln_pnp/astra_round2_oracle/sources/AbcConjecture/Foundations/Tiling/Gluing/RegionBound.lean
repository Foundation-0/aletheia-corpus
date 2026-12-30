module

public import AbcConjecture.Foundations.Tiling.Gluing.Parts

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.Gluing
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] (F : Flat) {T : Fam B Z W V X} {y : V → E2}
  (h0 : T ≠ 0) (hy : 0 < Flat.V1 y) {D : CapData B} {ε γ₀ : ℝ} (hD : D.Good ε γ₀)
include h0 hy hD

theorem listBound_power_kronecker (hR : ∀ b, D.vert b ⊆ region y) (N n : ℕ) :
    ListBound F.toPFun ((T.pw N).kr (T.pw n)) y D.node D.pos
      ((N + n) * Phi F T y fun b => convexHull ℝ (D.vert b)) fun b => HalfPerimeter (D.vert b) := by
  have hP : IsBodies (region y) fun b => convexHull ℝ (D.vert b) := fun b =>
    ⟨(vert_nonempty hD b).convexHull, (vert_finite D b).isCompact_convexHull ℝ, convex_convexHull ℝ _,
      convexHull_min (hR b) (convex_convexHull ℝ _)⟩
  obtain ⟨ψ, hψ, hval⟩ := exists_min F h0 hy hP
  have hmem : ∀ a, D.pos a ∈ D.vert (D.node a) := fun a => ⟨a, rfl, rfl⟩
  have h := hψ.listBound F hy (fam_kronecker_ne_zero (fam_power_ne_zero h0 N) (fam_power_ne_zero h0 n)) (inRegion y) D.node
    (fun a => ⟨D.pos a, hR _ (hmem a)⟩) fun a => subset_convexHull ℝ _ (hmem a)
  rw [ψ.mul _ (fam_power_ne_zero h0 N) (fam_power_ne_zero h0 n), ψ.pow, ψ.pow, hval, ← add_mul] at h
  simpa only [firstIntrinsicVolume_convexHull (vert_finite D _).isBounded] using! h

theorem le_Phi_shrunk (hγ : 0 < γ₀) {K : B → Set E2} (hK : IsBodies (region y) K) (hDK : ∀ b, D.vert b ⊆ K b)
    {δ θ κ : ℝ} (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (hκθ : κ * ∑ b, HalfPerimeter (K b) ≤ θ)
    (hθ : ∀ K' : B → Set E2, IsBodies (region y) K' → (∀ b, K' b ⊆ K b) → δ ≤ ∑ b, (HalfPerimeter (K b) - HalfPerimeter (K' b)) →
      Phi F T y K + θ ≤ Phi F T y K') (t : D.J → ℝ) (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) :
    Phi F T y K - κ * δ + κ * ∑ b, (HalfPerimeter (D.vert b) - HalfPerimeter (D.shrunk t b)) ≤
      Phi F T y fun b => convexHull ℝ (D.shrunk t b) := by
  obtain ⟨hX, hXK⟩ := isBodies_hull hK (shrunk_finite D t) (shrunk_nonempty hD hγ t) fun b =>
    (shrunk_subset hD ht b).trans (convexHull_min (hDK b) (hK b).2.2.1)
  have hdef : ∑ b, (HalfPerimeter (D.vert b) - HalfPerimeter (D.shrunk t b)) ≤ ∑ b, (HalfPerimeter (K b) - HalfPerimeter (convexHull ℝ (D.shrunk t b))) :=
    sum_le_sum fun b _ => by
      rw [firstIntrinsicVolume_convexHull (shrunk_finite D t b).isBounded]
      linarith [firstIntrinsicVolume_mono (hDK b) (hK b).2.1.isBounded]
  rcases le_total δ (∑ b, (HalfPerimeter (K b) - HalfPerimeter (convexHull ℝ (D.shrunk t b)))) with hle | hle
  · have hall : ∑ b, (HalfPerimeter (K b) - HalfPerimeter (convexHull ℝ (D.shrunk t b))) ≤ ∑ b, HalfPerimeter (K b) :=
      sum_le_sum fun b _ => sub_le_self _ (firstIntrinsicVolume_nonneg (hX b).2.1.isBounded)
    linarith [hθ _ hX hXK hle, mul_le_mul_of_nonneg_left (hdef.trans hall) hκ, mul_nonneg hκ hδ]
  · linarith [Phi_anti F h0 hy hX hK hXK, mul_le_mul_of_nonneg_left (hdef.trans hle) hκ]

theorem le_of_network [Nonempty V] (hγ : 0 < γ₀) (hR : ∀ b, D.vert b ⊆ region y) {s κ e₀ : ℝ} {q : ℕ}
    (hq : 0 < q) (hκ : 0 ≤ κ) (hκq : Flat.V1 y * Real.log (Fintype.card Z) ≤ κ * q * γ₀)
    (hs : s + (∑ b, HalfPerimeter (D.vert b)) * Real.log (Fintype.card W) ≤
      F.val (at' (T.copied D.node) (Sum.elim y D.pos)))
    (he : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (HalfPerimeter (D.vert b) - HalfPerimeter (D.shrunk t b)) ≤ Phi F T y fun b => convexHull ℝ (D.shrunk t b))
    {ε' : ℝ} (hε' : 0 < ε') :
    s + q * (e₀ - ε') ≤ (q + 1) * (Phi F T y fun b => convexHull ℝ (D.vert b)) +
      (1 + Fintype.card B) * ε * Real.log (Fintype.card Z) := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨r, hr⟩ := exists_nat_gt (max 0 (Fintype.card D.C * (Flat.V1 y * Real.log 2) / η))
  obtain ⟨N, hN, ⟨m, rfl⟩, t, hact, hslack, hval⟩ := exists_active F h0 hy hD hγ hR hκ he hε' (q * r)
    (mul_pos hq (by exact_mod_cast (le_max_left _ _).trans_lt hr))
  obtain ⟨n, hn⟩ : ∃ n, n = r * m := ⟨_, rfl⟩
  have hNn : ((q * r * m : ℕ) : ℝ) = q * n := by rw [hn, mul_assoc, Nat.cast_mul]
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast hn ▸ Nat.le_mul_of_pos_right r (Nat.pos_of_mul_pos_left hN)
  have hn0 : (0 : ℝ) < n := ((le_max_left _ _).trans_lt hr).trans_le hrn
  have hlog : ∀ (L : Type) [Fintype L], Real.log (Fintype.card (Fin n → L)) = n * Real.log (Fintype.card L) :=
    fun L _ => by rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have hnet := network F hD (T.pw (q * r * m)) (T.pw n) (fam_power_ne_zero h0 n) y (V1_actPlace_le hD hR) t hact
    (listBound_power_kronecker F h0 hy hD hR _ n) fun i => le_trans (by
      rw [hlog, hNn]
      have h1 := mul_le_mul_of_nonneg_left hκq hn0.le
      have h2 := mul_le_mul_of_nonneg_left (hD.γ_ge i) (by positivity : 0 ≤ κ * (q * n))
      linarith) (hslack i)
  have hcopy := (mul_le_mul_of_nonneg_left hs hn0.le).trans (mul_val_copied_le_val_pow_copied F T D.node n _)
  have hsteps : Fintype.card D.C * (Flat.V1 y * Real.log 2) ≤ n * η :=
    (div_le_iff₀ hη).1 (((le_max_right _ _).trans hr.le).trans hrn)
  rw [hlog, hlog, hNn] at hnet
  rw [hNn] at hval
  refine le_of_mul_le_mul_left ?_ hn0
  linarith

omit hD in
theorem le_Phi_region [Nonempty V] {s : ℝ}
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → E2), Function.Surjective node →
      s + (∑ b, HalfPerimeter (body node pos b)) * Real.log (Fintype.card W) ≤
        F.val (at' (T.copied node) (Sum.elim y pos))) : s ≤ Phi F T y fun _ => region y := by
  obtain ⟨K, hK, hE, hθ⟩ := exists_minimal_bodies F h0 hy
  have hZ := Real.log_natCast_nonneg (Fintype.card Z)
  suffices main : ∀ ε > 0, s ≤ Phi F T y K + ε * (2 + (1 + Fintype.card B) * Real.log (Fintype.card Z)) by
    refine hE ▸ le_of_forall_pos_le_add fun η hη => ?_
    have hc : 0 < 2 + (1 + Fintype.card B) * Real.log (Fintype.card Z) := by positivity
    exact div_mul_cancel₀ η hc.ne' ▸ main _ (div_pos hη hc)
  intro ε hε
  obtain ⟨γ₀, hγ, hcaps⟩ := exists_caps K (fun b => ⟨(hK b).1, (hK b).2.1, (hK b).2.2.1⟩) hε
  obtain ⟨c, hc, hcγ⟩ : ∃ c > 0, c * γ₀ = Flat.V1 y * (1 + Real.log (Fintype.card Z)) :=
    ⟨_, by positivity, div_mul_cancel₀ _ hγ.ne'⟩
  obtain ⟨θ, hθ0, hθ⟩ := hθ (ε / c) (div_pos hε hc)
  obtain ⟨q, hq⟩ := exists_nat_gt (max 0 (c * (∑ b, HalfPerimeter (K b)) / θ))
  have hq0 : (0 : ℝ) < q := (le_max_left _ _).trans_lt hq
  have hκθ : c / q * ∑ b, HalfPerimeter (K b) ≤ θ := by
    rw [div_mul_eq_mul_div, div_le_iff₀' hq0]
    exact (div_le_iff₀ hθ0).1 ((le_max_right _ _).trans hq.le)
  have hε' : 0 < ε / (2 * q + 1) := by positivity
  obtain ⟨S, hS, hΦS⟩ := exists_polygons F h0 hy hK hε'
  obtain ⟨D, hD, hSD⟩ := hcaps S fun b => (hS b).2
  have hΦ := (Phi_anti F h0 hy
    (isBodies_hull hK (fun b => (S b).finite_toSet) (fun b => (hS b).1) fun b => (hS b).2).1
    (isBodies_hull hK (vert_finite D) (vert_nonempty hD) fun b => (hSD b).2).1
    fun b => convexHull_mono (hSD b).1).trans hΦS
  have hnet := le_of_network F h0 hy hD hγ (fun b => (hSD b).2.trans (hK b).2.2.2) (Nat.cast_pos.1 hq0)
    (div_pos hc hq0).le (by rw [div_mul_cancel₀ c hq0.ne', hcγ]; linarith) (h D.A D.node D.pos hD.onto)
    (le_Phi_shrunk F h0 hy hD hγ hK (fun b => (hSD b).2) (div_pos hε hc).le (div_pos hc hq0).le hκθ hθ) hε'
  have h1 : q * (c / q * (ε / c)) = ε := by field_simp
  have h2 := mul_div_cancel₀ ε (by positivity : (2 * q + 1 : ℝ) ≠ 0)
  linarith [mul_le_mul_of_nonneg_left hΦ (by positivity : (0 : ℝ) ≤ q + 1)]

end AbcFoundations.Tiling.Gluing
