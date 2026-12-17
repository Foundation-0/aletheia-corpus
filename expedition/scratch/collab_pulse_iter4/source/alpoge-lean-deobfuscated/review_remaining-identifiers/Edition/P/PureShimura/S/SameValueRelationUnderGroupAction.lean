/- Reading edition
Establishes symmetry, transitivity and group-action stability of a valuation-closeness
relation between points, plus a conjugation identity for points fixed up to a scalar.
-/

import P.PureShimura.S.SubgroupFrameworkAndOrbitStatements
import P.PureShimura.E.EtaleInvariantRingReduction

set_option autoImplicit false
namespace PureShimura2.keyEstimate
open PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius PureShimura2.Lattice3
variable {T : AuxiliaryBounds} {m : T.termModel} {V : ValuationSubring ℂ} {A A' : Subgroup T.G} {x y z : T.X} {g : T.G}

theorem symm7 (h : m.sameValueAt V A x y) : m.sameValueAt V A y x := ⟨h.2.1, h.1, fun f a => (Valuation.map_sub_swap _ _ _).trans_lt (h.2.2 f a)⟩
theorem trans5 (h : m.sameValueAt V A x y) (k : m.sameValueAt V A y z) : m.sameValueAt V A x z := ⟨h.1, k.2.1, fun f a =>
  sub_add_sub_cancel (T.ev x f) (T.ev y f) _ ▸ Valuation.map_add_lt _ (h.2.2 f a) (k.2.2 f a)⟩
theorem ev_smul_of_invariant {f : T.R} (a : g ∈ A) (b : f ∈ T.fixedPoints A) : T.ev (g • x) f = T.ev x f := by rw [← T.ev_smul_action g f x, b g a]
theorem sameValueAt_smul_left (l : g ∈ m.Γ) (a : g ∈ A) (h : m.sameValueAt V A x y) : m.sameValueAt V A (g • x) y := ⟨h.1.smul l, h.2.1, fun f b => by
  rw [ev_smul_of_invariant a (m.mem_integral_iff.1 b).1]; exact h.2.2 f b⟩
theorem smul10 (i : m.EquivariantBasisChanges V m g) (l : ∀ a ∈ A', g * a * g⁻¹ ∈ A) (h : m.sameValueAt V A' x y) : m.sameValueAt V A (g • x) (g • y) :=
  ⟨(i.2 x).2 h.1, (i.2 y).2 h.2.1, fun f b => by
    rw [← inv_inv g, ← ev_rho, ← ev_rho]
    refine h.2.2 _ (m.mem_integral_iff.2 ⟨fun a c => ?_, (m.mem_integral_iff.1 ((i.1 _).1 ((rho_rho_inv g f).symm ▸ m.mem_integral_iff.2
      ⟨fun a c => (m.mem_integral_iff.1 b).1 a (bot_le (a := A) c), (m.mem_integral_iff.1 b).2⟩))).2⟩)
    rw [← rho_mul_apply, show a * g⁻¹ = g⁻¹ * (g * a * g⁻¹) by group, rho_mul_apply, (m.mem_integral_iff.1 b).1 _ (l a c)]⟩
theorem smul8 (h : m.CoordinatesIn AlgNumbers x) (g : T.G) : m.CoordinatesIn AlgNumbers (g • x) := fun i => by
  rw [← inv_inv g, ← ev_rho]; exact mem_algebraicClosure_iff.2 (termModel.isAlgebraic_ev h _)
theorem conj_pointToModel {s : ℂˣ} (h : s • g • x = x) (η : T.G) : s • g • η • x = (g * η * g⁻¹) • x := by
  conv_rhs => rw [← h, T.stabilizer_proj_eq_of_cond_indep, ← mul_smul, inv_mul_cancel_right, mul_smul]

theorem den (interp : LowerOrPeriodicOrbit) (wd : hKDLeW) : ThetaHeightBoundOfGeneratingSet := by
  intro T m m' V p κ κ' _ _ r r' g1 g2 r1 r2 cp x s δ Φ φ Δ 𝒦 𝒥 hCoordForm hRoots hAck gp hGpAux lv
  have le : m.Γ ≤ Δ := gp.inf.ge.trans inf_le_left
  have le' : m.Γ ≤ 𝒦 := gp.inf.ge.trans inf_le_right
  obtain ⟨hLevel, hGpSecond⟩ := gp.left_combined_of_linear_input
  refine (interp T m m' V p κ κ' r r' g1 g2 r1 r2 x s δ Φ φ Δ hCoordForm hRoots hAck le fun i η a =>
    ⟨((gp.relfinrank_bounds_of_orbit_card i η a).1 0).imp fun _ b => ⟨b.1.1, b.2⟩, (gp.relfinrank_bounds_of_orbit_card i η a).2⟩).resolve_right fun ⟨i, N, n0, h⟩ => ?_
  obtain ⟨η, a, b⟩ := gp.hundred_le_lam i N n0
  choose! c c1 c2 using fun η a => (gp.relfinrank_bounds_of_orbit_card i η a).1 0
  obtain ⟨e, e0, e1⟩ : ∃ e : ℕ → T.G, e 0 = η ∧ ∀ k, e (k + 1) = δ i * (c (e k) * e k) * (δ i)⁻¹ :=
    ⟨fun k => (fun η => δ i * (c η * η) * (δ i)⁻¹)^[k] η, rfl, fun k => Function.iterate_succ_apply' _ k η⟩
  have e2 : ∀ k, e k ∈ Δ ∧ e k * δ i ^ k * η⁻¹ ∈ 𝒦 := fun k => by
    induction k with
    | zero => exact ⟨e0 ▸ a, by simp [e0]⟩
    | succ k ih => exact ⟨e1 k ▸ c2 _ ih.1, by
        rw [e1, show δ i * (c (e k) * e k) * (δ i)⁻¹ * δ i ^ (k + 1) * η⁻¹ = δ i * c (e k) * (e k * δ i ^ k * η⁻¹) by rw [pow_succ']; group]
        exact mul_mem (mul_mem (gp.mem i) (le' (c1 _ ih.1).1)) ih.2⟩
  have h := h e (fun k => c (e k)) fun k => ⟨(e2 k).1, (c1 _ (e2 k).1).1, e1 k⟩
  obtain ⟨a', b'⟩ := e2 N
  rw [e0] at h
  generalize e N = η' at h a' b'
  obtain ⟨j₁, s1⟩ := gp.conj_mem4 _ (inv_mem a') 0
  obtain ⟨j₂, s2⟩ := gp.conj_mem4 _ a j₁
  obtain ⟨M, m0, hMFin⟩ := gp.fin j₂
  obtain ⟨j₃, hJThree⟩ := gp.int _ a _ (inv_mem a') M m0
  obtain ⟨j₄, hJFour⟩ := gp.conj_mem4 _ (inv_mem a') (max j₃ j₂)
  obtain ⟨K, π, w, -, hLattice⟩ := g1.2
  obtain ⟨γ, t1, t2⟩ := hLattice.exists_translate_close_in_subgroup ⟨(lv j₄).1.1, (lv j₄).1.2.1, (lv j₄).1.2.2⟩ (symm7 h)
  have hInter := smul10 (A := m.Γ ⊓ 𝒥 (max j₃ j₂)) (A' := m.Γ ⊓ 𝒥 j₄) (hAck _ (inv_mem a')).1 (fun d q => ⟨gp.inf.le
    ⟨Δ.mul_mem (Δ.mul_mem (inv_mem a') (le q.1)) (inv_mem (inv_mem a')), (hGpSecond _).1 (hJFour d q.2)⟩, hJFour d q.2⟩) t2
  rw [inv_smul_smul, ← mul_smul, ← mul_smul] at hInter
  have hMulMem := Δ.mul_mem (Δ.mul_mem (inv_mem a') (le t1)) a
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = η'⁻¹ * γ * η := ⟨_, rfl⟩
  rw [← hσ] at hInter hMulMem
  obtain ⟨l1, hLOne⟩ := lv (max j₃ j₂)
  obtain ⟨n1, hNOne⟩ := hGpSecond (max j₃ j₂)
  have fr := fun g y (a : g ∈ m.Γ) c => (hLattice.linear_combination_not_torsion (x := y) g1.1 l1.1 l1.2.1 hLOne a c).2
  have u : η * ((δ i ^ N)⁻¹ * σ) * η⁻¹ ∈ 𝒦 := by
    rw [show η * ((δ i ^ N)⁻¹ * σ) * η⁻¹ = (η' * δ i ^ N * η⁻¹)⁻¹ * γ by rw [hσ]; group]
    exact mul_mem (inv_mem b') (le' t1)
  have := hJThree γ t1 σ hσ (fun i => hLevel (le_max_left j₃ j₂) ?_) i N u
  · refine b ?_
    rw [show η * δ i ^ N * η⁻¹ = η * σ * η⁻¹ * (η * ((δ i ^ N)⁻¹ * σ) * η⁻¹)⁻¹ by group]
    exact mul_mem ((hGpSecond _).1 (s2 _ (hLevel (le_max_right j₃ j₂) (fr _ _ (gp.inf.le ⟨hMulMem, this⟩) hInter)))) (inv_mem u)
  have k : ∀ n : ℕ, ∃ τ ∈ Δ, m.sameValueAt V (m.Γ ⊓ 𝒥 (max j₃ j₂)) (τ • x) x ∧ τ * (δ i ^ n * σ * (δ i ^ n)⁻¹)⁻¹ ∈ 𝒥 (max j₃ j₂) := fun n => by
    induction n with
    | zero => exact ⟨σ, hMulMem, hInter, by simp⟩
    | succ n ih =>
      obtain ⟨τ, v1, v2, v3⟩ := ih
      obtain ⟨d, d1, d2⟩ := (gp.relfinrank_bounds_of_orbit_card i τ v1).1 (max j₃ j₂)
      have f := (hCoordForm.fix.2 i).1
      have := wd T m m' V p κ κ' r r' g1 g2 r1 r2 cp _ _ _ _ _ ((d * τ) • x) x (hCoordForm.pf i) (hGpAux i) l1 hLOne
        (fun a q o => ⟨o, hNOne _ (gp.mem i) a q.2⟩) (smul8 hRoots _) hRoots (mul_smul d τ x ▸ sameValueAt_smul_left d1.1 d1 v2)
        (conj_pointToModel f _ ▸ ((hAck _ d2).1.2 x).2 hCoordForm.fix.1) (f.symm ▸ hCoordForm.fix.1)
      rw [conj_pointToModel f, f] at this
      refine ⟨_, d2, this, ?_⟩
      rw [show δ i * (d * τ) * (δ i)⁻¹ * (δ i ^ (n + 1) * σ * (δ i ^ (n + 1))⁻¹)⁻¹ =
        δ i * (d * (τ * (δ i ^ n * σ * (δ i ^ n)⁻¹)⁻¹)) * (δ i)⁻¹ by rw [pow_succ']; group]
      exact hNOne _ (gp.mem i) _ (mul_mem d1.2 v3)
  obtain ⟨τ, v1, v2, v3⟩ := k M
  have := fr (τ * σ⁻¹) (σ • x) (gp.inf.le ⟨Δ.mul_mem v1 (inv_mem hMulMem), by
    rw [show τ * σ⁻¹ = τ * (δ i ^ M * σ * (δ i ^ M)⁻¹)⁻¹ * δ i ^ M * (η'⁻¹ * (γ * (η * (δ i ^ M)⁻¹ * η⁻¹) * γ⁻¹) * η'⁻¹⁻¹) by
      rw [hσ]; group]
    exact 𝒦.mul_mem (𝒦.mul_mem (n1 v3) (pow_mem (gp.mem i) M)) ((hGpSecond 0).1 (s1 _ ((hGpSecond _).2 _ (le' t1) _ (s2 _ (inv_mem (hMFin i))))))⟩)
    (by rw [← mul_smul, inv_mul_cancel_right]; exact trans5 v2 (symm7 hInter))
  rw [show δ i ^ M * σ * (δ i ^ M)⁻¹ * σ⁻¹ = (τ * (δ i ^ M * σ * (δ i ^ M)⁻¹)⁻¹)⁻¹ * (τ * σ⁻¹) by group]
  exact mul_mem (inv_mem v3) this

end PureShimura2.keyEstimate
