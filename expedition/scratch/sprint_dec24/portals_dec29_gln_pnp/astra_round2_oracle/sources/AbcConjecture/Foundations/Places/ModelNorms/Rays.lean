module

public import AbcConjecture.Foundations.Places.ModelNorms.Norms
import AbcConjecture.Foundations.Places.NormalRay.NormalLaw
import AbcConjecture.Foundations.Places.NormalRay.TruncationLimits
import AbcConjecture.Foundations.Places.NormalRay.Geodesic

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [Alphabet N] [DecidableEq N] {Q : LeveledPartitionParty N → Prop} {J f : SysFun N} {Δ : ℕ → SysFun N}

namespace VolumeRealization
variable (R : VolumeRealization Q f)
variable (hQ : IsLeveledPartitionClass Q) (hf : Laws Q f) (hp : PairLaw Q f) {x : LeveledPartitionParty N}

include hQ in
private theorem o_mem : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
include hQ in
private theorem rayAt_mem (hx : Q x) (β t : ℝ) : R.rayAt x β t ∈ R.T.C Unit :=
  (R.T.C Unit).inf_mem (R.o_mem hQ) (R.T.power_mem_aux _ _ (R.mem _ (hQ.scale hx (Real.exp_pos t))))

include hQ hf hp
theorem antitone_rayAt (hx : Q x) (β : ℝ) : Antitone (R.rayAt x β) := fun t _ h =>
  le_inf inf_le_left (R.o_inf_piPow_scale_le hQ hf hp hx (Real.exp_pos t) (Real.exp_le_exp.2 h) β)
private theorem isCInf_ray (hx : Q x) (β : ℝ) : R.T.IsCInf (Set.range (R.rayAt x β)) (R.ray x β) :=
  (Closed.exists_closed_inf_tendsto_rel_window (R.rayAt_mem hQ hx β) (R.antitone_rayAt hQ hf hp hx β)).1
private theorem ray_mem (hx : Q x) (β : ℝ) : R.ray x β ∈ R.T.C Unit := (R.isCInf_ray hQ hf hp hx β).1
private theorem ray_le (hx : Q x) (β t : ℝ) : R.ray x β ≤ R.rayAt x β t := (R.isCInf_ray hQ hf hp hx β).2.1 _ ⟨t, rfl⟩
private theorem near_ray (hx : Q x) (β φ : ℝ) :
    R.T.toPreLen.Near atTop (R.rayAt x β) fun _ => R.T.win φ (R.ray x β) :=
  (Closed.exists_closed_inf_tendsto_rel_window (R.rayAt_mem hQ hx β) (R.antitone_rayAt hQ hf hp hx β)).2 φ
private theorem ell_ray (hx : Q x) (β : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.ell (R.ray x β) φ = φ * normalTail x.norm β := by
  refine tendsto_nhds_unique
    (Closed.tendsto_ell (R.ray_mem hQ hf hp hx β) (R.ray_le hQ hf hp hx β) (R.near_ray hQ hf hp hx β φ))
    (((tendsto_normalExcess_sub x.norm β hφ).comp Real.tendsto_exp_atTop).congr fun t => ?_)
  rw [rayAt, R.ell_o_inf_piPow hQ hf hp (hQ.scale hx (Real.exp_pos t)) _ hφ, (hQ.plus hx).norm_scale (Real.exp_pos t),
    Function.comp_apply]
theorem pure_ray (hx : Q x) (β : ℝ) :
    R.T.Pure (R.ray x β) ∧ R.T.rk (R.ray x β) = normalTail x.norm β := by
  have rk : R.T.rk (R.ray x β) = normalTail x.norm β := (R.ell_ray hQ hf hp hx β zero_le_one).trans (one_mul _)
  have ho : R.ray x β ≤ R.T.o.pow Unit := (R.ray_le hQ hf hp hx β 0).trans (inf_le_left.trans (PP.Sub.pow_unit _).ge)
  exact ⟨(Closed.pure_iff_ell (R.ray_mem hQ hf hp hx β) ho).2 fun φ hφ => rk ▸ R.ell_ray hQ hf hp hx β hφ, rk⟩
theorem antitone_ray (hx : Q x) : Antitone (R.ray x) := fun β β' h => by
  refine (R.isCInf_ray hQ hf hp hx β).2.2 _ (R.ray_mem hQ hf hp hx β') ?_
  rintro _ ⟨t, rfl⟩
  exact (R.ray_le hQ hf hp hx β' t).trans (inf_le_inf_left _ (Closed.uniformizerPow_anti
    (mul_le_mul_of_nonneg_left h (Real.exp_pos t).le) (R.mem _ (hQ.scale hx (Real.exp_pos t)))))
set_option linter.unusedVariables false in
theorem ray_scale (hx : Q x) {ξ : ℝ} (hξ : 0 < ξ) (β : ℝ) : R.ray (x.scale ξ) (ξ * β) = R.ray x β := by
  have e : R.rayAt (x.scale ξ) (ξ * β) = R.rayAt x β ∘ fun t => t + Real.log ξ := by
    funext t
    simp only [rayAt, Function.comp_apply, Real.exp_add, Real.exp_log hξ, LeveledPartitionParty.scale_scale, mul_assoc]
  rw [ray, ray, e, (add_right_surjective _).range_comp]
theorem ray_zero (β : ℝ) : R.ray LeveledPartitionParty.zero β = if β ≤ 0 then R.T.o else ⊥ := by
  obtain ⟨pure, rk⟩ := R.pure_ray hQ hf hp hQ.zero β
  rw [(hQ.plus hQ.zero).norm_eq_zero.2 rfl, normalTail_zero] at rk
  split_ifs with h
  · rw [ite_eq_left h] at rk
    refine (pure.eq_of_le Closed.pure_o.1 pure.2.1 ?_).trans (PP.Sub.pow_unit _)
    rw [Closed.pure_o.2, rk, Fintype.card_unit, Nat.cast_one]
  · rw [ite_eq_right h] at rk
    exact (Closed.pure_bot.1.eq_of_le pure bot_le (rk.trans Closed.pure_bot.2.symm).le).symm
theorem isCSup_ray (hx : Q x) : R.T.IsCSup (Set.range fun β => R.T.pw (-β) (R.ray x β)) (R.U x) := by
  have hC := R.mem x hx
  have rk := fun β => (R.pure_ray hQ hf hp hx β).2
  obtain ⟨n, hn, sup, vol⟩ := Closed.exists_chainJoin (fun β => (R.pure_ray hQ hf hp hx β).1)
    (R.antitone_ray hQ hf hp hx) (by simpa only [rk, Fintype.card_unit, Nat.cast_one] using integrable_normalTail_sub _)
  simp only [rk, Fintype.card_unit, Nat.cast_one, integral_normalTail_sub] at vol
  obtain ⟨-, -, vol'⟩ := R.exists_pt' hQ hf (fun I x x' ϑ a b c => (hp I x x' ϑ a b c).le) hx
  have le : n ≤ R.U x := sup.2.2 _ hC <| by
    rintro _ ⟨β, rfl⟩
    have h : R.ray x β ≤ R.T.pw β (R.U x) := by
      simpa only [Real.exp_zero, one_mul, LeveledPartitionParty.scale_one] using (R.ray_le hQ hf hp hx β 0).trans inf_le_right
    have := (Closed.uniformizerPow_le_uniformizerPow_iff (-β) (R.ray_mem hQ hf hp hx β) (R.T.power_mem_aux _ _ hC)).2 h
    rwa [← Closed.uniformizerPow_add _ _ hC, neg_add_cancel, Closed.uniformizerPow_zero hC] at this
  exact Closed.eq_of_vol_le hn (R.U_mem hx) le (vol'.trans vol.symm).le ▸ sup
theorem act_ray (a : R.T.Act (GG N)) (ha : ∀ (g : GG N) x, Q x → a.app g (R.U x) = R.U (x.move g.1))
    (g : GG N) (hx : Q x) (β : ℝ) : a.app g (R.ray x β) = R.ray (x.move g.1) β := by
  have e : ∀ t, a.app g (R.rayAt x β t) = R.rayAt (x.move g.1) β t := fun t => by
    have hs := hQ.scale hx (Real.exp_pos t)
    have ho := a.o g Unit
    rw [PP.Sub.pow_unit] at ho
    rw [rayAt, a.inf g (R.o_mem hQ) (R.T.power_mem_aux _ _ (R.mem _ hs)), ho, a.pw g _ _ (R.mem _ hs), ha g _ hs,
      LeveledPartitionParty.move_scale, rayAt]
  have := a.isCInf g (Set.forall_mem_range.2 (R.rayAt_mem hQ hx β)) (R.isCInf_ray hQ hf hp hx β)
  rw [← Set.range_comp, show a.app g ∘ R.rayAt x β = _ from funext e] at this
  exact this.unique (R.isCInf_ray hQ hf hp (hQ.move hx g.2) β)
private theorem tendsto_ell_span {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {y : κ → LeveledPartitionParty N}
    (hy : ∀ i, Q (y i)) (b : κ → ℝ) (φ : ℝ) :
    Tendsto (fun t => R.T.ell (PP.Sub.span v fun i => R.rayAt (y i) (b i) t) φ) atTop
      (𝓝 (R.T.ell (PP.Sub.span v fun i => R.ray (y i) (b i)) φ)) :=
  Closed.tendsto_ell (Closed.span_mem_C v fun i => R.ray_mem hQ hf hp (hy i) _)
    (fun t => Finset.sup_mono_fun fun i _ => PP.Sub.col_mono _ (R.ray_le hQ hf hp (hy i) _ t))
    (Closed.near_span v fun i => R.near_ray hQ hf hp (hy i) _ φ)
set_option linter.unusedVariables false in
theorem ell_span_congr {κ₀ : Type} (x x' : κ₀ → LeveledPartitionParty N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = LeveledPartitionParty.zero ∧ x' a = LeveledPartitionParty.zero) (c : ℝ) (hc : 0 < c)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → κ₀) (ξ β : κ → ℝ),
      (∀ i, 0 < ξ i) → HasUnits v → f ⟨v, fun i => (x' (a i)).scale (ξ i), fun i => c * β i⟩ =
        c * f ⟨v, fun i => (x (a i)).scale (ξ i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → κ₀) (b : κ → ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.ell (PP.Sub.span v fun i => R.ray (x' (a i)) (c * b i)) (c * φ) =
      c * R.T.ell (PP.Sub.span v fun i => R.ray (x (a i)) (b i)) φ := by
  obtain ⟨a₀, h₀, h₀'⟩ := z
  refine tendsto_nhds_unique (R.tendsto_ell_span hQ hf hp v (fun i => hx' (a i)) _ _)
    (((R.tendsto_ell_span hQ hf hp v (fun i => hx (a i)) _ _).const_mul c).congr fun t => ?_)
  let y (x : κ₀ → LeveledPartitionParty N) (p : κ₀ × Set.Ioi (0 : ℝ)) : LeveledPartitionParty N := (x p.1).scale p.2
  let U (p : (κ₀ × Set.Ioi (0 : ℝ)) × ℝ) := R.T.pw p.2 (R.U (y x p.1))
  let U' (p : (κ₀ × Set.Ioi (0 : ℝ)) × ℝ) := R.T.pw (c * p.2) (R.U (y x' p.1))
  have hy : ∀ p, Q (y x p) := fun p => hQ.scale (hx _) p.2.2
  have hy' : ∀ p, Q (y x' p) := fun p => hQ.scale (hx' _) p.2.2
  let p₀ : κ₀ × Set.Ioi (0 : ℝ) := (a₀, ⟨1, one_pos⟩)
  have z : y x p₀ = LeveledPartitionParty.zero ∧ y x' p₀ = LeveledPartitionParty.zero := by simp only [y, p₀, LeveledPartitionParty.scale_one, h₀, h₀', and_self]
  have ho := R.o_mem hQ
  obtain ⟨B, hB⟩ := FormalExpr.exists_pow.{0} (R := ℤ) (p₀, φ) ρ
  obtain ⟨E, hE⟩ := FormalExpr.exists_span_sup.{0} v (fun i => (FormalExpr.gen (p₀, 0)).infComap 1
    (.gen ((a i, ⟨Real.exp t, Real.exp_pos t⟩), Real.exp t * b i))) B
  have key := (FormalExpr.vol_congr R.T.toNormSys R.T.toNormSys U U' (fun p => Closed.uniformizerPow_mem_L _ (R.U_mem (hy _)))
    (fun p => Closed.uniformizerPow_mem_L _ (R.U_mem (hy' _))) ⟨c, hc.le⟩
    (fun v α hv => R.vol_span_congr hQ (y x) (y x') hy hy' ⟨p₀, z⟩ c
      (fun v a β hv => e v (fun i => (a i).1) (fun i => (a i).2) β (fun i => (a i).2.2) hv) hc v hv
      (fun i => (α i).1) fun i => (α i).2) E B).2
  simp only [hE, hB, FormalExpr.eval, PreLen.rel_sup_left, U, U', z.1, z.2, R.U_zero, mul_zero, Closed.uniformizerPow_zero ho,
    PP.Sub.comap_one, ← Closed.uniformizerPow_pow _ ho, mul_left_comm c] at key
  simp only [Closed.ell, rayAt]
  rw [key, ENNReal.toReal_mul]
  rfl
end VolumeRealization

end AbcFoundations
