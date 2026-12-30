module

public import AbcConjecture.Foundations.HadamardValuedLattices.GradedLimit.RayDistanceBound
public import AbcConjecture.Foundations.HadamardValuedLattices.UltraproductMaps

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u
open HCone

theorem Fil.Opp.dist_clip_eq_of_opposite {L : Type*} [RkLat L] {x x' : Fil L} (h : Fil.Opp x x') (A : ℝ≥0) :
    dist x' (x'.clip A) = dist x (x.clip A) := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [Fil.dist_clip_sq, Fil.dist_clip_sq, h.law, integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_neg]

section Lattice
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, RkLat (L i)] {N : Type u} [RkLat N]
  {x x' : ∀ i, Fil (L i)}

theorem Fil.UniformlySquareIntegrable.opp (hx : Fil.UniformlySquareIntegrable 𝒰 x) (h : ∀ i, Fil.Opp (x i) (x' i)) : Fil.UniformlySquareIntegrable 𝒰 x' := fun ε hε =>
  (hx ε hε).imp fun A e => e.mono fun i hi => ((h i).dist_clip_eq_of_opposite A).trans_le hi

theorem Fil.UniformlySquareIntegrable.of_tendsto_dist (hx : Fil.UniformlySquareIntegrable 𝒰 x) (h : Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) :
    Fil.UniformlySquareIntegrable 𝒰 x' := .of_near fun _ hε =>
  ⟨x, hx, (h.eventually_le_const hε).mono fun _ hi => (dist_comm _ _).trans_le hi⟩

namespace RkLat.IsUltra
variable (U : RkLat.IsUltra 𝒰 L N)
theorem lim_eq_of_tendsto_dist (hx : Fil.UniformlySquareIntegrable 𝒰 x) (h : Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) :
    U.lim x = U.lim x' :=
  dist_eq_zero.1 (tendsto_nhds_unique (U.tendsto_dist hx (hx.of_tendsto_dist h)) h)

theorem opp_lim (hx : Fil.UniformlySquareIntegrable 𝒰 x) (h : ∀ i, Fil.Opp (x i) (x' i)) : Fil.Opp (U.lim x) (U.lim x') := by
  rw [Fil.Opp, ← (U.lim_box hx (hx.opp h)).2, U.lim_congr (y := fun _ => Fil.const 0) (.of_forall h),
    (U.lim_const 0).2, Fil.zero_def]

theorem keepsSub_lim (hx : Fil.UniformlySquareIntegrable 𝒰 x) (hx' : Fil.UniformlySquareIntegrable 𝒰 x') {S : ∀ i, L i}
    (h : ∀ i, Fil.KeepsSub (x i) (x' i) (S i)) : Fil.KeepsSub (U.lim x) (U.lim x') (U.cls S) := by
  rw [Fil.KeepsSub, ← (U.lim_ind S).2]
  exact tendsto_nhds_unique ((U.tendsto_inner_lim (U.lim_ind S).1 hx).add (U.tendsto_inner_lim (U.lim_ind S).1 hx'))
    (tendsto_const_nhds.congr fun i => Eq.symm (h i))
end RkLat.IsUltra
end Lattice

namespace FiniteLengthSystem
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]

theorem clip_powF {M : FiniteLengthSystem.{u} R} (x : M.F) (A : ℝ≥0) : (powFiltration ι x).clip A = powFiltration ι (x.clip A) := by
  refine Fil.ext (funext fun a => ?_)
  simp only [Fil.step_clip_eq_ite, powFiltration_step, apply_ite (PP.Sub.pow ι), PP.Sub.pow_top, PP.Sub.pow_bot]

theorem pow_iInf {M : FiniteLengthSystem.{u} R} {J : Sort*} (U : J → M.Sub Unit) :
    ((⨅ j, U j).pow ι : M.Sub ι) = ⨅ j, ((U j).pow ι : M.Sub ι) := by
  refine le_antisymm (le_iInf fun j => PP.Sub.pow_mono (iInf_le U j)) ?_
  rw [PP.Sub.pow_eq]
  refine Finset.le_inf fun i _ => ?_
  rw [comap_iInf]
  exact iInf_mono fun j => by rw [PP.Sub.pow_eq]; exact Finset.inf_le (Finset.mem_univ i)

section Pow
variable {I : Type} {𝒰 : Ultrafilter I} {P : I → FiniteLengthSystem.{u} R} {N : FiniteLengthSystem.{u} R} {x : ∀ i, (P i).F}
theorem uniformIntegrable_powF (hx : Fil.UniformlySquareIntegrable 𝒰 x) : Fil.UniformlySquareIntegrable 𝒰 fun i => powFiltration ι (x i) := fun ε hε => by
  have pos : 0 < √(Fintype.card ι : ℝ) + 1 := by positivity
  obtain ⟨A, hA⟩ := hx (ε / (√(Fintype.card ι : ℝ) + 1)) (by positivity)
  refine ⟨A, hA.mono fun i hi => ?_⟩
  rw [clip_powF]
  refine (Fil.dist_mapLip_le _ _ _ _ _ _ _).trans ?_
  rw [le_div_iff₀ pos] at hi
  linarith [dist_nonneg (x := x i) (y := (x i).clip A)]

theorem IsUltra.powerFiltration_lim (U : IsUltra 𝒰 P N) (hx : Fil.UniformlySquareIntegrable 𝒰 x) :
    powFiltration ι (U.lim x) = (U.toRkLat ι).lim fun i => powFiltration ι (x i) := by
  refine Fil.ext (funext fun a => ?_)
  rw [powFiltration_step, RkLat.IsUltra.lim_step _ hx, RkLat.IsUltra.lim_step _ (uniformIntegrable_powF hx)]
  simp only [pow_iInf, IsUltra.toRkLat_cls, powFiltration_step, U.cls_pow]
end Pow

theorem Degen.dist_le_ray {M N : FiniteLengthSystem.{u} R} {d : Degen M N} {V : M.F} {V' : N.F} (opp : Fil.Opp (d.fil V) V')
    (keeps : ∀ x, Fil.Keeps (d.fil V) V' (d.fil x)) (ip_eq : ∀ x, ip (d.fil x) (d.fil V) = ip x V) (x y : M.F)
    (t : ℝ≥0) : dist (d.fil x) (d.fil y) ≤ dist (x ⊞₂ t • V) (y ⊞₂ t • V) := by
  have box : ∀ z, d.fil (z ⊞₂ t • V) = d.fil z ⊞₂ t • d.fil V := fun z => by
    rw [d.fil_box, d.fil_smul]
    rw [d.fil_smul, coneInner_smul_right, coneInner_smul_right, ip_eq]
  rw [← (opp.smul t).dist_box (opp.smul_keeps (keeps x) t) (opp.smul_keeps (keeps y) t), ← box, ← box]
  simpa using d.fil_lip.dist_le_mul _ _

theorem tendsto_ray_iInf {M : FiniteLengthSystem.{u} R} (V x y : M.F) : Tendsto (fun r : ℝ≥0 => dist (r • V ⊞₂ x) (r • V ⊞₂ y))
    atTop (𝓝 (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V))) := by
  simp only [box_comm _ x, box_comm _ y]
  exact tendsto_atTop_ciInf (antitone_dist_ray V x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩

section Limit
variable {M N : FiniteLengthSystem.{u} R} {I : Type} {𝒰 : Ultrafilter I} {C : I → M.FChain} (U : IsUltra 𝒰 (fun i => (C i).gr) N)
  {V : M.F} {v : ∀ i, Fin (C i).n → ℝ}
  (near : Tendsto (fun i => dist ((C i).grFil V) ((C i).levelF (v i))) 𝒰 (𝓝 0))
include near

theorem uniformIntegrable_levelF : Fil.UniformlySquareIntegrable 𝒰 fun i => (C i).levelF (v i) :=
  (IsUltra.uniformIntegrable_degeneration_fil (fun i => (C i).degen) V).of_tendsto_dist near

theorem uniformIntegrable_levelF_neg : Fil.UniformlySquareIntegrable 𝒰 fun i => (C i).levelF fun j => -v i j :=
  (uniformIntegrable_levelF near).opp fun i => (C i).opp_levelF (v i)

theorem IsUltra.degen_fil_eq_lim : (U.degen fun i => (C i).degen).fil V = U.lim fun i => (C i).levelF (v i) :=
  (U.degen_fil _ V).trans ((U.toRkLat Unit).lim_eq_of_tendsto_dist (IsUltra.uniformIntegrable_degeneration_fil _ V) near)

theorem IsUltra.keepsSub_powerFiltration_lim (S : M.Sub ι) : Fil.KeepsSub (powFiltration ι ((U.degen fun i => (C i).degen).fil V))
    (powFiltration ι (U.lim fun i => (C i).levelF fun j => -v i j)) ((U.degen fun i => (C i).degen).gr ι S) := by
  rw [U.degen_fil_eq_lim near, U.powerFiltration_lim (uniformIntegrable_levelF near), U.powerFiltration_lim (uniformIntegrable_levelF_neg near)]
  exact (U.toRkLat ι).keepsSub_lim (uniformIntegrable_powF (uniformIntegrable_levelF near)) (uniformIntegrable_powF (uniformIntegrable_levelF_neg near))
    fun i => (C i).keepsSub_powerFiltration_levelFiltration (v i) S

theorem IsUltra.isGrAlong (hC : ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) :
    IsGrAlong (U.degen fun i => (C i).degen) V (U.lim fun i => (C i).levelF fun j => -v i j) := by
  have ui := IsUltra.uniformIntegrable_degeneration_fil (𝒰 := 𝒰) fun i => (C i).degen
  have opp : Fil.Opp ((U.degen fun i => (C i).degen).fil V) (U.lim fun i => (C i).levelF fun j => -v i j) := by
    rw [U.degen_fil_eq_lim near]
    exact (U.toRkLat Unit).opp_lim (uniformIntegrable_levelF near) fun i => (C i).opp_levelF (v i)
  have keeps : ∀ x, Fil.Keeps ((U.degen fun i => (C i).degen).fil V) (U.lim fun i => (C i).levelF fun j => -v i j)
      ((U.degen fun i => (C i).degen).fil x) := fun x a => by
    rw [U.degen_fil_eq_lim near]
    exact (U.toRkLat Unit).keepsSub_lim (uniformIntegrable_levelF near) (uniformIntegrable_levelF_neg near)
      fun i => (C i).keepsSub_levelF (v i) (x.step a)
  have ip_eq : ∀ x, ip ((U.degen fun i => (C i).degen).fil x) ((U.degen fun i => (C i).degen).fil V) = ip x V :=
    fun x => by
      rw [U.degen_fil, U.degen_fil]
      exact tendsto_nhds_unique ((U.toRkLat Unit).tendsto_inner_lim (ui x) (ui V))
        (tendsto_const_nhds.congr fun i => ((C i).product_grFil_self (hC i) x).symm)
  refine ⟨opp, keeps, ip_eq, fun x y => ?_⟩
  convert tendsto_ray_iInf V x y using 2
  refine le_antisymm (le_ciInf (Degen.dist_le_ray opp keeps ip_eq x y)) ?_
  rw [U.degen_fil, U.degen_fil]
  exact ge_of_tendsto' ((U.toRkLat Unit).tendsto_dist (ui x) (ui y)) fun i => (C i).iInf_ray_le (hC i) x y
end Limit

theorem exists_grAlong_ultra_aux (M : FiniteLengthSystem.{u} R) (V : M.F) {G : Type} [Group G] (a : Act G M)
    (hV : ∀ g, a.fil g V = V) : ∃ (C : ℕ → M.FChain) (𝒰 : Ultrafilter ℕ) (N : FiniteLengthSystem.{u} R)
      (U : IsUltra 𝒰 (fun i => (C i).gr) N) (V' : N.F) (b : Act G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      IsGrAlong (U.degen fun i => (C i).degen) V V' ∧ (U.degen fun i => (C i).degen).DegenerationEquivariant a b ∧
      (∀ g, b.fil g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), Fil.KeepsSub (powFiltration ι ((U.degen fun i => (C i).degen).fil V)) (powFiltration ι V')
        ((U.degen fun i => (C i).degen).gr ι S) := by
  choose C v hC lt using fun i : ℕ => exists_chain_levelF_near V (Nat.one_div_pos_of_nat (α := ℝ) (n := i))
  have le : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have near : Tendsto (fun i => dist ((C i).grFil V) ((C i).levelF (v i))) (hyperfilter ℕ) (𝓝 0) :=
    (squeeze_zero (fun _ => dist_nonneg) (fun i => (lt i).le) tendsto_one_div_add_atTop_nhds_zero_nat).mono_left le
  obtain ⟨N, ⟨U⟩⟩ := exists_ultra (hyperfilter ℕ) (fun i => (C i).gr) M.mass fun i => (C i).degen.mass.le
  have fix : ∀ i g j, (a.hom g).app Unit ((C i).c j) = (C i).c j := fun i g j => by
    rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
    exacts [(a.hom g).app_top, (a.hom g).app_bot, congrArg (·.step t) (hV g)]
  choose b equi lift using fun i => (C i).exists_act a (fix i)
  obtain ⟨β, hβ⟩ := U.exists_act_diag b
  refine ⟨C, hyperfilter ℕ, N, U, _, β, hC, le, U.isGrAlong near hC, U.degeneration_equivariant _ equi hβ, fun g => ?_,
    fun ι _ => U.keepsSub_powerFiltration_lim near⟩
  rw [U.act_lim (fun i => (b i).keepsLg g) (hβ g Unit) (uniformIntegrable_levelF_neg near)]
  exact congrArg U.lim (funext fun i => (C i).fil_levelF (fix i) (lift i) g _)
end FiniteLengthSystem

end AbcFoundations
