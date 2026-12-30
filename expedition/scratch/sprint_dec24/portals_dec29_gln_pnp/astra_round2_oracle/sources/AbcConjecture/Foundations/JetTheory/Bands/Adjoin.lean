module

public import AbcConjecture.Foundations.JetTheory.Bands.FiberComparisons
public import AbcConjecture.Foundations.JetTheory.Bands.UltrapowerLimits
public import AbcConjecture.Foundations.JetTheory.Bands.PureObjects
public import AbcConjecture.Foundations.JetTheory.Bands.HalfToMember
public import AbcConjecture.Foundations.JetTheory.Bands.Plane
import AbcConjecture.Foundations.JetTheory.Bands.FlatFamily.SmallFrames
import AbcConjecture.Foundations.JetTheory.Bands.EquivariantMaps.Basic

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open Member
private theorem sq_add_sq_le {X : Type*} [MetricSpace X] [HCone X] [Hadamard X] {σ u w : X}
    (hu : nrm u ^ 2 ≤ ip σ u) (hw : nrm w ^ 2 ≤ ip σ w) (h : ip u w ≤ 0) : nrm u ^ 2 + nrm w ^ 2 ≤ nrm σ ^ 2 := by
  have h₁ := coneInner_box_superadditive σ u w
  have h₂ := (le_abs_self _).trans (abs_coneInner_le σ (u ⊞₂ w))
  have h₃ := nrm_box_sq u w
  nlinarith [sq_nonneg (nrm σ - nrm (u ⊞₂ w))]
open EquivariantMaps in
theorem exists_fib_small {O₀ O₁ : Obj K (FinitaryGL p)} (j : EquivariantHom O₀.a O₁.a) (hc : Central O₀.a) {ι : Type} [Fintype ι]
    (𝒢 : ι → Member O₀.a) (h : ∀ i k, Compat (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O₂ : Obj K (FinitaryGL p)) (i : EquivariantHom O₁.a O₂.a) (Φ : Fib (((𝒢 i₀).mapH j).mapH i) 0),
      (∀ k, Φ.KeptBy (((𝒢 k).mapH j).mapH i) 0) ∧
      nrm Φ.bl ^ 2 ≤ (((𝒢 i₀).mapH j).mapH i).S ^ 2 / 2 := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : Tendsto ε (hyperfilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Nat.hyperfilter_le_atTop)
  choose Φ Ψ stable kept cut using fun n => exists_fib_cut O₀.one 𝒢 h i₀ (ε := ε n) Nat.one_div_pos_of_nat
  have indep := fun n => Fib.inner_bl_swap_bl_le O₀.one hc (Φ n) (stable n) (Ψ n)
  obtain ⟨T, ⟨E⟩⟩ := exists_stageUltrapower (hyperfilter ℕ) O₁.stage
  have one : ∀ _ : ℕ, O₁.M.mass = 1 := fun _ => O₁.one
  obtain ⟨Φ', ⟨tbl, hbl⟩, ⟨tsig, hsig⟩, hK, -⟩ := Fib.exists_lim E hε fun n => (Φ n).map O₀.one j
  obtain ⟨Ψ', ⟨tbq, hbq⟩, ⟨tsig', hsig'⟩, -⟩ :=
    Fib.exists_lim (E.res (tau p)) hε fun n => (Ψ n).map O₀.one (j.res (tau p))
  refine ⟨T.src, E.i, Φ', fun k => hK _ fun n => (Φ n).map_keptBy O₀.one j (kept n k), ?_⟩
  simp only [Fib.map_planeBarycenter, Fib.map_sig, EquivariantHom.res_fil] at tbl hbl tsig hsig tbq hbq tsig' hsig'
  replace hbq : Ψ'.bl = E.U.lim fun n => j.fil (Ψ n).bl := hbq
  replace hsig' : Ψ'.sig = E.U.lim fun n => j.fil (Ψ n).sig := hsig'
  obtain ⟨w, hw⟩ : ∃ w, w = T.src.a.fil (finitarySwap p 0 1) Ψ'.bl := ⟨_, rfl⟩
  have wlim : w = E.U.lim fun n => j.fil (O₀.a.fil (finitarySwap p 0 1) (Ψ n).bl) := by
    simp only [hw, hbq, E.act_lim _ tbq, j.fil_act]
  have tw : Tight (hyperfilter ℕ) (N := fun _ => O₁.M) fun n => j.fil (O₀.a.fil (finitarySwap p 0 1) (Ψ n).bl) :=
    tbq.of_law fun n => by rw [j.fil_act]; exact FiniteLengthSystem.law_mapFiltration _ _ _
  have nw : nrm w = nrm Ψ'.bl := hw ▸ FlatFamily.act_nrm _ _ _
  have orth : ip Φ'.bl w ≤ 0 := by
    have lim := hε.mul (E.U.tendsto_nrm one tbq)
    rw [zero_mul] at lim
    rw [hbl, wlim]
    refine le_of_tendsto_of_tendsto' (E.U.tendsto_inner_ultralimit one tbl tw) lim fun n => ?_
    simpa only [inner_equivariantHom_fil, hom_nrm] using indep n
  have col : nrm w ^ 2 ≤ ip Φ'.sig w := by
    have lim := (E.U.tendsto_inner_ultralimit one tsig' tbq).sub hε
    have lim' := E.U.tendsto_inner_ultralimit one tsig tw
    rw [sub_zero, ← hsig', ← hbq, Ψ'.inner_sig_bl_eq_norm_sq, ← nw] at lim
    rw [← hsig, ← wlim] at lim'
    refine le_of_tendsto_of_tendsto' lim lim' fun n => ?_
    simpa only [inner_equivariantHom_fil] using cut n
  have sum := sq_add_sq_le Φ'.inner_sig_bl_eq_norm_sq.ge col orth
  have low := Ψ'.le_norm_planeBarycenter_sq T.src.one
  rw [S_mapEquivariant O₁.one, S_mapEquivariant O₀.one, S_dual O₀.one] at low
  rw [Φ'.nrm_sig_sq T.src.one, nw] at sum
  rw [S_mapEquivariant O₁.one, S_mapEquivariant O₀.one] at sum ⊢
  linarith
theorem adjoin (O : Obj K (FinitaryGL p)) {ι : Type} [Fintype ι] (𝒢 : ι → Member O.a) (h : ∀ i k, Compat (𝒢 i) (𝒢 k))
    (i₀ : ι) : ∃ (O' : Obj K (FinitaryGL p)) (d : EDegen O.a O'.a) (𝒢' : ι → Member O'.a) (P : Member O'.a),
      (∀ i, d.Carries (𝒢 i) (𝒢' i)) ∧ (∀ i, Compat (𝒢' i) P) ∧ IsUnstablePart (𝒢' i₀) P := by
  obtain ⟨T, ⟨σ⟩⟩ := exists_shift shE O.stage
  obtain ⟨O₁, O₀, d₁, j, 𝒢₀, hc, h₁⟩ := exists_pure T.src (fun i => (𝒢 i).mapH σ.E.i)
    fun i k => (compat_mapEquivariant_iff _).2 (h i k)
  have h₀ : ∀ i k, Compat (𝒢₀ i) (𝒢₀ k) := fun i k =>
    (compat_mapEquivariant_iff j).1 ((h₁ i).compat (h₁ k) ((compat_mapEquivariant_iff _).2 (h i k))).1
  obtain ⟨O₂, i₂, Φ, hK, hb⟩ := exists_fib_small j hc 𝒢₀ h₀ i₀
  obtain ⟨O₃, c, b', hgr, hb'⟩ := exists_equivariant_grAlong (O₂.res (reidx p shE)) Φ.b Φ.b_fixed
  obtain ⟨Q, -, hfar, hstar, hdist, hG⟩ := Φ.exists_half O₂.one hb c hgr hb'
  obtain ⟨O₄, d₄, P, hP, hG'⟩ := Q.exists_member O₃ hfar
  choose G₃ hG₃ hQ using fun k => hG _ (hK k)
  choose G₄ hG₄ hcomp using fun k => hG' _ (hQ k)
  have car : ∀ k, (σ.E'.i.degen.trans ((d₁.res _).trans ((i₂.degen.res _).trans (c.trans d₄)))).Carries
      (𝒢 k) (G₄ k) := fun k =>
    ((carries_mapEquivariant σ.E'.i (𝒢 k)).congr ⟨rfl, rfl⟩ (σ.eqv (𝒢 k))).trans
      (((h₁ k).res shE).trans (((carries_mapEquivariant i₂ _).res shE).trans ((hG₃ k).trans (hG₄ k))))
  refine ⟨O₄, _, G₄, P, car, hcomp, isP_of_theta_of_dist_le O₄.one (hcomp i₀)
    (x := (((𝒢₀ i₀).mapH j).mapH i₂).S ^ 2) ?_ ?_ ?_⟩
  · have h₂ := S_le_of_carries (O₂.res (reidx p shE)).one ((hG₃ i₀).trans (hG₄ i₀))
    rw [S_res O₂.one] at h₂
    exact pow_le_pow_left₀ dist_nonneg h₂ 2
  · have h₂ := sR_le_degen O₃.one d₄.toDegen fun s => Q.F (vecAt s)
    have h₃ : P.theta = sR (fun s => d₄.toDegen.fil (Q.F (vecAt s))) ^ 2 := by
      simp only [theta, lineStar, sR, fun s => hP _ (vecAt_ne_zero s)]; rfl
    have h₄ : nrm (P.f 0) = nrm (Q.F (e p 0)) := by
      rw [f, hP _ (e_ne_zero 0)]; exact degen_nrm _ _
    rw [h₃, h₄]
    exact hstar.trans (pow_le_pow_left₀ dist_nonneg h₂ 2)
  · rw [← hdist, f, hP _ (e_ne_zero 0), (hG₄ i₀).1, (hG₃ i₀).1, res_f]
    refine pow_le_pow_left₀ dist_nonneg ?_ 2
    have h₂ := (degen_lip d₄.toDegen).dist_le_mul (Q.F (e p 0))
      ((((p : ℝ≥0) + 1) / 2) • c.fil ((((𝒢₀ i₀).mapH j).mapH i₂).f 1))
    rw [degen_smul] at h₂
    simpa [EDegen.fil] using h₂

end AbcFoundations.JetTheory
