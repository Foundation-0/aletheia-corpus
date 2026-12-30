module

public import AbcConjecture.Foundations.Places.RunBound.TelescopingIntegrals
public import AbcConjecture.Foundations.Places.LocalData.Defs

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace RunBound
open PP PP.Sub

section Closed
variable {T : Closed} {ρ : Type} [Fintype ρ]

theorem col_mem_C (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) : U.col v ∈ T.C ρ := T.map_mem'' _ U h

theorem o_mem_C : T.o ∈ T.C Unit := by
  have h : T.o.pow Unit ∈ T.C Unit := Closed.o_mem_C
  rwa [pow_unit] at h

theorem piPow_col (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) :
    T.pw t (U.col v) = (T.pw t U).col v := Closed.uniformizerPow_map t _ h

theorem rel_window_eq_rel_piPow {P P' V : T.Sub ρ} (hP : T.Pure P) (hP' : T.Pure P') (hV : V ∈ T.C ρ) (hVo : V ≤ T.o.pow ρ)
    {φ ϑ : ℝ} (hφ : 0 ≤ φ) (hϑ : 0 ≤ ϑ) : T.rel P' (T.win ϑ (P ⊔ V)) =
      T.rel (T.pw φ P') (P ⊔ (T.pw φ V ⊔ T.pw (φ + ϑ) (T.o.pow ρ))) := by
  have ho : T.o.pow ρ ∈ T.C ρ := Closed.o_mem_C
  have hϑo := T.power_mem_aux ϑ _ ho
  have hPV : P ⊔ V ∈ T.C ρ := (T.C ρ).sup_mem hP.1 hV
  have hX : T.pw φ V ⊔ T.pw (φ + ϑ) (T.o.pow ρ) ≤ T.pw φ (T.o.pow ρ) :=
    sup_le ((Closed.uniformizerPow_le_uniformizerPow_iff φ hV ho).2 hVo) (Closed.uniformizerPow_anti (by linarith) ho)
  have e : (P ⊔ (T.pw φ V ⊔ T.pw (φ + ϑ) (T.o.pow ρ))) ⊓ T.pw φ (T.o.pow ρ) = T.pw φ (T.win ϑ (P ⊔ V)) := by
    rw [sup_comm P, sup_inf_assoc_of_le _ hX, hP.2.2 φ hφ, Closed.win, Closed.uniformizerPow_sup φ hPV hϑo,
      Closed.uniformizerPow_sup φ hP.1 hV, Closed.uniformizerPow_add φ ϑ ho]
    ac_rfl
  have hle : T.pw φ P' ≤ T.pw φ (T.o.pow ρ) := (Closed.uniformizerPow_le_uniformizerPow_iff φ hP'.1 ho).2 hP'.2.1
  have hwin : T.win ϑ (P ⊔ V) ∈ T.C ρ := (T.C ρ).sup_mem hPV hϑo
  rw [← Closed.rel_uniformizerPow_eq_rel φ hP'.1 hwin, ← e]
  refine T.toPreLen.rel_congr ?_
  rw [inf_comm _ (T.pw φ (T.o.pow ρ)), ← inf_assoc, inf_eq_left.2 hle]

def low {n : ℕ} (P : T.Sub ρ) (V : Fin n → T.Sub ρ) (ϑ : ℝ) : T.Sub ρ :=
  (P ⊔ Finset.univ.sup fun i : Fin n => T.pw (ϑ * ((i : ℕ) + 1)) (V i)) ⊔ T.pw (ϑ * (n + 1)) (T.o.pow ρ)

theorem sum_rel_window_le {n : ℕ} {P : ℕ → T.Sub ρ} {V : Fin n → T.Sub ρ} (hP : ∀ k, T.Pure (P k))
    (mono : ∀ i k, i ≤ k → k ≤ n → P i ≤ P k) (hV : ∀ i, V i ∈ T.C ρ) (hVP : ∀ i : Fin n, V i ≤ P (i + 1))
    {ϑ : ℝ} (hϑ : 0 ≤ ϑ) {B : T.Sub ρ} (hB : ∀ k ≤ n, T.pw (ϑ * k) (P k) ≤ B) :
    ∑ i : Fin n, T.rel (P (i + 1)) (T.win ϑ (P i ⊔ V i)) ≤ T.rel B (low (P 0) V ϑ) := by
  have ho : T.o.pow ρ ∈ T.C ρ := Closed.o_mem_C
  have hVo : ∀ i, V i ≤ T.o.pow ρ := fun i => (hVP i).trans (hP _).2.1
  set N := low (P 0) V ϑ with hN
  let A : ℕ → T.Sub ρ := fun k => N ⊔ (Finset.range (k + 1)).sup fun i => T.pw (ϑ * i) (P i)
  have hA : Monotone A := fun k k' h =>
    sup_le_sup_left (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))) N
  have up : ∀ i : Fin n, A i ≤ P i ⊔ (T.pw (ϑ * ((i : ℕ) + 1)) (V i) ⊔
      T.pw (ϑ * ((i : ℕ) + 1) + ϑ) (T.o.pow ρ)) := fun i => by
    have far : ∀ m : ℕ, (i : ℕ) < m → T.pw (ϑ * (m + 1)) (T.o.pow ρ) ≤ T.pw (ϑ * ((i : ℕ) + 1) + ϑ) (T.o.pow ρ) :=
      fun m hm => Closed.uniformizerPow_anti (by
        have : ((i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hm
        nlinarith) ho
    refine sup_le (sup_le (sup_le (le_sup_of_le_left (mono 0 i i.1.zero_le i.2.le)) (Finset.sup_le fun k _ => ?_))
      (le_sup_of_le_right (le_sup_of_le_right (far n i.2)))) (Finset.sup_le fun k hk => le_sup_of_le_left ?_)
    · rcases lt_trichotomy k i with h | rfl | h
      · exact le_sup_of_le_left ((T.powUniformizerLe _ (by positivity) _ (hV k)).trans ((hVP k).trans (mono _ _ h i.2.le)))
      · exact le_sup_of_le_right le_sup_left
      · exact le_sup_of_le_right (le_sup_of_le_right (((Closed.uniformizerPow_le_uniformizerPow_iff _ (hV k) ho).2 (hVo k)).trans (far k h)))
    · exact (T.powUniformizerLe _ (by positivity) _ (hP k).1).trans
        (mono k i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) i.2.le)
  have term : ∀ i : Fin n, T.rel (P (i + 1)) (T.win ϑ (P i ⊔ V i)) ≤ T.rel (A (i + 1)) (A i) := fun i => by
    rw [rel_window_eq_rel_piPow (hP i) (hP (i + 1)) (hV i) (hVo i) (φ := ϑ * ((i : ℕ) + 1)) (by positivity) hϑ]
    refine (T.toPreLen.rel_anti_right _ (up i)).trans (T.toPreLen.rel_mono_left (le_sup_of_le_right ?_) _)
    have h := Finset.le_sup (f := fun k : ℕ => T.pw (ϑ * k) (P k)) (Finset.self_mem_range_succ (i + 1))
    simpa only [Nat.cast_add, Nat.cast_one] using h
  calc _ ≤ ∑ i : Fin n, T.rel (A (i + 1)) (A i) := Finset.sum_le_sum fun i _ => term i
    _ = T.rel (A n) (A 0) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => T.rel (A (i + 1)) (A i)), sum_rel_chain T.toPreLen hA]
    _ ≤ T.rel (N ⊔ B) N := (T.toPreLen.rel_anti_right _ le_sup_left).trans <| T.toPreLen.rel_mono_left
      (sup_le_sup_left (Finset.sup_le fun k hk => hB k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) N) N
    _ = _ := T.toPreLen.rel_sup_left' B N

theorem bar_col_le {M : FiniteLengthSystem.{0} ℚ} (b : Bars M T) (v : ρ → ℤ) (U : M.Sub Unit) :
    (b.bar U).col v ≤ b.bar (U.col fun j => (v j : ℚ)) := b.map (Matrix.of fun j _ => v j) U
end Closed

variable {Z : Full} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local ℓ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]

theorem J_eq_joinDegree {s : Sys Name ρ κ} (hs : s.Valid LeveledPartitionParty.Plus) : Z.J s = jd s.v (fun i => Z.F (s.x i)) s.β :=
  (Z.rep.deg s hs).symm.trans (joinDeg_eq Z.F s)

include hℓ in
theorem exists_join {s : Sys Name ρ κ} (hs : s.Valid LeveledPartitionParty.Plus) : ∃ B : D.R.T.Sub ρ,
    (∀ a, D.R.T.pw (-a) (D.bars.bar (stepSpanAtHeight s.v (fun i => Z.F (s.x i)) s.β a)) ≤ B) ∧
    D.R.T.rel B (span s.v fun i => D.R.T.pw (-s.β i) (D.R.U (s.x i))) = ENNReal.ofReal (Z.J s - Z.Δ ℓ s) := by
  have hv : HasUnits s.v := hs.2
  have hrk : (fun a => D.R.T.rk (D.bars.bar (stepSpanAtHeight s.v (fun i => Z.F (s.x i)) s.β a)) -
      if a < 0 then (Fintype.card ρ : ℝ) else 0) = joinDegreeIntegrand s.v (fun i => Z.F (s.x i)) s.β :=
    funext fun a => by rw [joinDegreeIntegrand_eq, (D.bars.pure _).2]
  obtain ⟨B, hBL, hB, hvol⟩ := Closed.exists_chainJoin
    (A := fun a => D.bars.bar (stepSpanAtHeight s.v (fun i => Z.F (s.x i)) s.β a)) (fun a => (D.bars.pure _).1)
    (fun _ _ h => D.bars.bar.monotone (antitone_stepSpanAtHeight s.v (fun i => Z.F (s.x i)) s.β h))
    (by rw [hrk]; exact integrable_joinDegreeIntegrand Z.rep.mass hv _ _)
  have hup := fun a => hB.2.1 _ ⟨a, rfl⟩
  have hUL : ∀ i, D.R.U (s.x i) ∈ D.R.T.L Unit := fun i => D.R.U_mem (hs.1 i)
  have hn := D.R.T.toNormSys.span_mem (onto_of_hasUnits hv) fun i => Closed.uniformizerPow_mem_L (-s.β i) (hUL i)
  have hle : (span s.v fun i => D.R.T.pw (-s.β i) (D.R.U (s.x i))) ≤ B := span_le fun i => by
    have hU := D.R.T.L_le _ (hUL i)
    have hsup := D.R.isCSup_ray isLeveledPartitionPartyClass_plus (Z.model.under_prime hℓ).laws (Z.pairLaw hℓ D.R) (hs.1 i)
    have hB' := D.R.T.power_mem_aux (s.β i) _ hB.1
    have h₁ : D.R.U (s.x i) ≤ D.R.U (s.x i) ⊓ (D.R.T.pw (s.β i) B).comap (Matrix.of fun j _ => s.v j i) := by
      refine hsup.2.2 _ (D.R.T.inf_comap _ _ hU _ hB') ?_
      rintro _ ⟨a, rfl⟩
      refine le_inf (hsup.2.1 _ ⟨a, rfl⟩) (map_le_iff.1 ?_)
      have hb := (D.bars.pure ((Z.F (s.x i)).step a)).1.1
      have hS := (D.bars.pure (stepSpanAtHeight s.v (fun i => Z.F (s.x i)) s.β (a + s.β i))).1.1
      have h₂ : (D.bars.bar ((Z.F (s.x i)).step a)).col (fun j => s.v j i) ≤
          D.bars.bar (stepSpanAtHeight s.v (fun i => Z.F (s.x i)) s.β (a + s.β i)) := by
        refine (bar_col_le D.bars _ _).trans (D.bars.bar.monotone ?_)
        simpa only [add_sub_cancel_right] using column_step_le_slab s.v (fun i => Z.F (s.x i)) s.β (a + s.β i) i
      calc col (fun j => s.v j i) (D.R.T.pw (-a) (D.R.ray (s.x i) a))
          = D.R.T.pw (-a) ((D.bars.bar ((Z.F (s.x i)).step a)).col fun j => s.v j i) := by
            rw [piPow_col _ _ hb, D.bar_step _ _ (hs.1 i)]
        _ ≤ D.R.T.pw (-a) (D.bars.bar (stepSpanAtHeight s.v (fun i => Z.F (s.x i)) s.β (a + s.β i))) :=
            (Closed.uniformizerPow_le_uniformizerPow_iff _ (col_mem_C _ hb) hS).2 h₂
        _ = D.R.T.pw (s.β i) (D.R.T.pw (-(a + s.β i)) _) := by
            rw [← Closed.uniformizerPow_add _ _ hS]
            congr 1
            ring
        _ ≤ _ := (Closed.uniformizerPow_le_uniformizerPow_iff _ (D.R.T.power_mem_aux _ _ hS) hB.1).2 (hup _)
    have h₃ : (D.R.U (s.x i)).col (fun j => s.v j i) ≤ D.R.T.pw (s.β i) B := map_le_iff.2 (h₁.trans inf_le_right)
    rw [← piPow_col _ _ hU]
    refine ((Closed.uniformizerPow_le_uniformizerPow_iff _ (col_mem_C _ hU) hB').2 h₃).trans_eq ?_
    rw [← Closed.uniformizerPow_add _ _ hB.1, neg_add_cancel, Closed.uniformizerPow_zero hB.1]
  refine ⟨B, hup, ?_⟩
  have hidx := Closed.idx_eq_vol hBL hn
  rw [Closed.idx, D.R.T.rel_of_le hle, ENNReal.toReal_zero, sub_zero, D.R.value s hs, hvol, hrk, ← jd,
    ← J_eq_joinDegree hs] at hidx
  have hfin := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨(D.R.T.fin B hBL).1, (D.R.T.fin _ hn).2⟩) (D.R.T.toPreLen.rel_triangle _ _ _)
  rw [← hidx, ENNReal.ofReal_toReal hfin]

end RunBound
end AbcFoundations
