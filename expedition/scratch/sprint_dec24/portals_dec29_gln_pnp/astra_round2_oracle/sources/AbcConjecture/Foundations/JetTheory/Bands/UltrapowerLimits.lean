module

public import AbcConjecture.Foundations.JetTheory.Bands.GradedFiberProperties
import AbcConjecture.Foundations.JetTheory.Bands.FlatFamily.SmallFrames
import AbcConjecture.Foundations.JetTheory.Bands.EquivariantMaps.Basic
import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationUltralimit.UniformTails

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {I : Type} {𝒰 : Ultrafilter I}
open Member
def StageUltrapower.res {G G' : Type} [Group G] [Group G'] {S T : Stage K G} (E : StageUltrapower 𝒰 S T) (ρ : G' →* G) :
    StageUltrapower 𝒰 (S.res ρ) (T.res ρ) :=
  { toExt := E.toExt.res ρ, U := E.U, U' := E.U', i_app := E.i_app, i'_app := E.i'_app, gr := E.gr
    act := fun g => E.act (ρ g), act' := fun g => E.act' (ρ g) }
section Ultra
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem Tight.clip {N : I → FiniteLengthSystem.{0} K} (x : ∀ i, (N i).F) (A : ℝ≥0) : Tight 𝒰 fun i => (x i).clip A :=
  FilUltralimit.HasUniformSquareTails.of_within (.of_forall fun i => Fil.within_clip_self (x i) A)
theorem UP.tendsto_nrm {N : I → FiniteLengthSystem.{0} K} {Ω} (U : UP 𝒰 N Ω) (h : ∀ i, (N i).mass = 1) {x} (hx : Tight 𝒰 x) :
    Tendsto (fun i => nrm (x i)) 𝒰 (𝓝 (nrm (U.lim x))) := by
  obtain ⟨V, -, lim⟩ := U.exists_isUltra h
  rw [← lim x hx]
  exact (V.toRkLat Unit).tendsto_nrm hx
namespace StageUltrapower
variable {G : Type} [Group G] {S T : Stage K G} (E : StageUltrapower 𝒰 S T) {x : I → S.src.M.F} (hx : Tight 𝒰 x)
include hx
theorem tendsto_inner_const_ultrapower (y : S.src.M.F) : Tendsto (fun n => ip (x n) y) 𝒰 (𝓝 (ip (E.U.lim x) (E.i.fil y))) :=
  E.i_fil y ▸ E.U.tendsto_inner_ultralimit (fun _ => S.src.one) hx (Tight.const y)
theorem lim_box_const (y : S.src.M.F) :
    Tight 𝒰 (fun n => x n ⊞₂ y) ∧ E.U.lim (fun n => x n ⊞₂ y) = E.U.lim x ⊞₂ E.i.fil y :=
  ⟨hx.box (fun _ => S.src.one) (Tight.const y), E.i_fil y ▸ E.U.lim_box (fun _ => S.src.one) hx (Tight.const y)⟩
theorem tendsto_defect (y y' : S.src.M.F) :
    Tendsto (fun n => defect y y' (x n)) 𝒰 (𝓝 (defect (E.i.fil y) (E.i.fil y') (E.U.lim x))) :=
  ((E.tendsto_inner_const_ultrapower hx y).add (E.tendsto_inner_const_ultrapower hx y')).neg
theorem tendsto_tail (A : ℝ≥0) :
    Tendsto (fun n => dist (x n) ((x n).clip A)) 𝒰 (𝓝 (dist (E.U.lim x) ((E.U.lim x).clip A))) :=
  E.U.lim_clip (fun _ => S.src.one) A hx ▸ E.U.tendsto_dist (fun _ => S.src.one) hx (Tight.clip x A)
end StageUltrapower
end Ultra
variable [IsAlgClosed K]
set_option linter.unusedSectionVars false
theorem tendsto_sR {N : I → FiniteLengthSystem.{0} K} {Ω} (U : UP 𝒰 N Ω) (h : ∀ i, (N i).mass = 1)
    (z : OnePoint (ZMod p) → ∀ i, (N i).F) (hz : ∀ s, Tight 𝒰 (z s)) :
    Tendsto (fun i => sR fun s => z s i) 𝒰 (𝓝 (sR fun s => U.lim (z s))) := by
  obtain ⟨V, -, lim⟩ := U.exists_isUltra h
  have ui : ∀ v ∈ Finset.univ.map (rat (K := K) p), Fil.UniformlySquareIntegrable 𝒰 (z (Function.invFun (rat p) v)) := fun _ _ => hz _
  simp only [← fun s => lim (z s) (hz s), sR, hAll]
  rw [hInf_lim p _ _ V (fun i => (h i).le) _ ui]
  exact (V.toRkLat Unit).tendsto_nrm (uniformIntegrable_strongFiber p _ _ (fun i => (h i).le) _ ui)
variable {S T : Stage K (FinitaryGL p)} (E : StageUltrapower 𝒰 S T) {X : Member S.src.a} {ε : I → ℝ}
open EquivariantMaps
omit [IsAlgClosed K] in
private theorem Fib.law_H {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {X : Member a} {η : ℝ} (Φ : Fib X η) {j} (hj : j ≠ 0) :
    (Φ.H j).law = Φ.H₀.law := by
  obtain ⟨g, rfl⟩ := FlatFamily.exists_move hj
  rw [← Φ.H_g g _ (e_ne_zero 0)]
  exact FiniteLengthSystem.law_mapFiltration _ _ _
omit [IsAlgClosed K] in
private theorem tight_H (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, Fib X (ε n)) {j} (hj : j ≠ 0) :
    Tight 𝒰 fun n => (Φ n).H j := by
  refine Tight.of_law (x := fun n => (Φ n).H₀) (fun δ hδ => ?_) fun n => (Φ n).law_H hj
  obtain ⟨A, hA⟩ := Tight.const (𝒰 := 𝒰) X.lineStar (δ / 2) (half_pos hδ)
  refine ⟨A, ?_⟩
  filter_upwards [hA, hε.eventually (eventually_le_nhds (half_pos hδ))] with n h₁ h₂
  linarith [(Φ n).tail A]
private theorem Fib.exists_lim_H (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, Fib X (ε n)) :
    ∃ Φ' : Fib (X.mapH E.i) 0, ∀ j, Φ'.H j = E.U.lim fun n => (Φ n).H j := by
  have one : ∀ _ : I, S.src.M.mass = 1 := fun _ => S.src.one
  have h₀ := tight_H hε Φ (e_ne_zero 0)
  refine ⟨{
    H j := E.U.lim fun n => (Φ n).H j
    H_g g j hj := by simp only [E.act_lim _ (tight_H hε Φ hj), fun n => (Φ n).H_g g j hj]
    H_smul c j hc := by simp only [fun n => (Φ n).H_smul c j hc]
    tail A := by
      rw [lineStar_mapEquivariant, hom_tail]
      exact le_of_tendsto_of_tendsto' (E.tendsto_tail h₀ A) (hε.const_add _) fun n => (Φ n).tail A
    norm := by
      rw [lineStar_mapEquivariant, hom_nrm]
      exact le_of_tendsto_of_tendsto' ((E.U.tendsto_nrm one h₀).sub_const _).abs hε fun n => (Φ n).norm
    mean := le_of_tendsto_of_tendsto' (E.U.tendsto_mean one h₀).abs hε fun n => (Φ n).mean
    kept i hi := le_of_tendsto_of_tendsto' (E.tendsto_defect h₀ _ _) hε fun n => (Φ n).kept i hi
    ipV := by
      simp only [mapEquivariant_F, hom_nrm]
      exact le_of_tendsto_of_tendsto' (((E.tendsto_inner_const_ultrapower h₀ _).add (E.tendsto_inner_const_ultrapower h₀ _)).sub_const _).abs hε
        fun n => (Φ n).ipV
    plane := ?_ }, fun _ => rfl⟩
  have label := fun s => E.lim_box_const (tight_H hε Φ (vecAt_ne_zero s)) (((p : ℝ≥0) / (p + 1)) • X.h 0)
  have lim := tendsto_sR E.U one _ fun s => (label s).1
  simp only [fun s => (label s).2, hom_smul] at lim
  simp only [theta_mapEquivariant, mapEquivariant_F, hom_nrm]
  exact ge_of_tendsto' ((lim.pow 2).add hε) fun n => (Φ n).plane
theorem Fib.exists_lim (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, Fib X (ε n)) :
    ∃ Φ' : Fib (X.mapH E.i) 0,
      (Tight 𝒰 (fun n => (Φ n).bl) ∧ Φ'.bl = E.U.lim fun n => (Φ n).bl) ∧
      (Tight 𝒰 (fun n => (Φ n).sig) ∧ Φ'.sig = E.U.lim fun n => (Φ n).sig) ∧
      (∀ G, (∀ n, (Φ n).KeptBy G (ε n)) → Φ'.KeptBy (G.mapH E.i) 0) ∧
      (∀ Z, (∀ n, (Φ n).Pos (ε n) Z) → Φ'.Pos 0 (E.i.fil Z)) ∧
      ∀ Y, (∀ n, (Φ n).Var (ε n) Y) → Φ'.Var 0 (Y.mapH E.i) := by
  obtain ⟨Φ', hH⟩ := Fib.exists_lim_H E hε Φ
  have h₀ := tight_H hε Φ (e_ne_zero 0)
  have exch : IsExchangeableSeq fun k => E.U.lim fun n => (Φ n).H (e p k) := by simpa only [hH] using Φ'.exch
  obtain ⟨tb₁, tb₂⟩ := E.U.lim_tailBarycenter (fun _ => S.src.one) (x := fun k n => (Φ n).H (e p k)) h₀ (fun n => (Φ n).exch)
    (fun k n => (Φ n).law_H (e_ne_zero k)) exch
  have hb : Φ'.b = E.U.lim fun n => (Φ n).b := by simpa only [Fib.b, hH] using tb₂.symm
  obtain ⟨bl₁, bl₂⟩ := E.lim_box_const tb₁ ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  obtain ⟨sig₁, sig₂⟩ := E.lim_box_const h₀ ((((p : ℝ≥0) + 1) / 2) • X.V')
  refine ⟨Φ', ⟨bl₁, ?_⟩, ⟨sig₁, ?_⟩, fun G hG i hi => ?_, fun Z hZ hk => ?_, fun Y hY hk => ?_⟩
  · rw [Fib.bl, hb, Member.h, mapEquivariant_H, ← hom_smul]
    exact bl₂.symm
  · rw [Fib.sig, Fib.H₀, hH, opposite_V_mapEquivariant, ← hom_smul]
    exact sig₂.symm
  · rw [Fib.H₀, hH]
    exact le_of_tendsto_of_tendsto' (E.tendsto_defect h₀ _ _) hε fun n => hG n i hi
  · simp only [hH, mapEquivariant_F, inner_equivariantHom_fil, hom_nrm]
    exact le_of_tendsto_of_tendsto' ((hε.mul_const _).const_sub _) (E.tendsto_inner_const_ultrapower h₀ Z)
      fun n => hZ n ((hom_keeps E.i).1 hk)
  · simp only [hH, theta_mapEquivariant, mapEquivariant_F, mapEquivariant_H, ← hom_box, hom_nrm]
    exact ge_of_tendsto' (((((E.tendsto_inner_const_ultrapower h₀ _).const_mul _).const_add _).add_const _).add (hε.mul_const _))
      fun n => hY n ((hom_keeps E.i).1 hk)

end AbcFoundations.JetTheory
