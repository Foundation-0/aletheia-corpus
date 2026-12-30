import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.IntegerPointStatement
import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.ContactStep
import AbcConjecture.Foundations.Places.FiberBounds.PointEvaluation.Forms

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveB
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace TorsionLower
open PP PP.Sub Closed HarderNarasimhan AbcFoundations.PointEval

variable (A : Host) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem bar_bot : A.B.bar ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (PlaceTorsion.eq_of_pure PlaceTorsion.pure_bot (A.B.bar_pure ℓ ⊥).1 bot_le
    (by rw [(A.B.bar_pure ℓ ⊥).2, PlaceTorsion.rk_bot, FiniteLengthSystem.length_bot₂])).symm

theorem bar_map_split [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1)
    (S : A.M.Sub ι) : A.B.bar ℓ (S.map (intCastMatrix₂ A.F t)) = (A.B.bar ℓ S).map t := by
  refine le_antisymm ?_ (ContactStep.bar_map A ℓ t S)
  have mul : ∀ {μ ν ρ : Type} [Fintype ν] (a : Matrix μ ν ℤ) (b : Matrix ν ρ ℤ),
      intCastMatrix₂ A.F (a * b) = intCastMatrix₂ A.F a * intCastMatrix₂ A.F b := fun _ _ => Matrix.map_mul (f := Int.castRingHom A.F)
  have h' : intCastMatrix₂ A.F s * intCastMatrix₂ A.F t = 1 := by
    rw [← mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - intCastMatrix₂ A.F t * intCastMatrix₂ A.F s = intCastMatrix₂ A.F (1 - t * s) := by
    rw [← mul,
      ← show intCastMatrix₂ A.F (1 : Matrix κ κ ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one]
    exact (Matrix.map_sub _ Int.cast_sub _ _).symm
  rw [map_split h', map_split h, A.B.bar_comap, e, ← top_inf_eq (PP.Sub.comap _ ⊥), A.B.bar_comap, bar_bot]
  exact inf_le_inf_right _ inf_le_right

theorem uniformizerPow_bar_step_le {z : A.M.F} (hz : A.Fin' z) (q : ℕ) (R j : ℝ) :
    (A.pl ℓ).T.pw (j * q) (A.B.bar ℓ (z.step (R - j))) ≤
      (A.pl ℓ).T.pw (R * q) ((A.pl ℓ).joinMap ((q : ℝ≥0) • z)).pt.1 := by
  have step : z.step (R - j) ≤ ((q : ℝ≥0) • z).step ((R - j) * q) := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [Fil.zero_step]
    · rw [Fil.smul_step (Nat.cast_ne_zero.2 hq), NNReal.coe_natCast, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hq)]
  have mem : ∀ S : A.M.Sub Unit, A.B.bar ℓ S ∈ (A.pl ℓ).T.C Unit := fun S => (A.B.bar_pure ℓ S).1.1
  have lub := ((A.pl ℓ).nuTilde_isLUB _ (hz.smul q).1).1 ⟨(R - j) * q, rfl⟩
  rw [show j * q = R * q + -((R - j) * q) by ring, uniformizerPow_add _ _ (mem _),
    uniformizerPow_le_uniformizerPow_iff _ ((A.pl ℓ).T.power_mem_aux _ _ (mem _)) ((A.pl ℓ).T.L_le _ ((A.pl ℓ).joinMap _).pt.2)]
  refine le_trans ((uniformizerPow_le_uniformizerPow_iff _ (mem _) (mem _)).2 ((A.B.bar ℓ).mono step)) ?_
  rwa [A.B.bar_unit]

theorem map_bar_directSum_le {z : A.M.F} (hz : A.Fin' z) {u : ℤ} (hu : u ≠ 0) (u' : ℤ) (R : ℝ) (e : ℕ) :
    (A.B.bar ℓ (directSumSub fun j : Fin e => z.step (R - j))).map (evRow (u, u') e) ≤
      (A.pl ℓ).T.pw (R * padicValInt ℓ u) ((A.pl ℓ).joinMap ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rintro _ ⟨x, hx, rfl⟩
  refine act_mem (i := ()) fun j => mul_smul_mem (a := u ^ (j : ℕ)) (uniformizerPow_bar_step_le A ℓ hz _ R j ?_) _
  rw [ContactStep.bar_directSum_eq_iInf_comap] at hx
  have coord : (fun _ : Unit => x j) ∈ (A.B.bar ℓ (z.step (R - j))).1 :=
    mem_comap_selectionMatrix.1 (mem_finset_inf.1 hx j (Finset.mem_univ j))
  have val : ((j : ℕ) : ℝ) * padicValInt ℓ u = padicValInt ℓ (u ^ (j : ℕ)) := by
    rw [padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]
  rw [val, ← A.B.ell ℓ _ (A.B.bar_pure ℓ _).1.1 _ (pow_ne_zero _ hu)]
  exact smul_mem_map coord _

variable {A} {k : ℕ} (E : A.B.IntegerNodeData₂ k) {p : ℤ × ℤ}

theorem nodeValue_ne_zero (hp : E.Off ((p.1 : A.F), (p.2 : A.F))) (v : Fin k) : nodeValue E v p ≠ 0 := fun h =>
  hp.2 v (by
    have cast : ((nodeValue E v p : ℤ) : A.F) = E.lin v ((p.1 : A.F), (p.2 : A.F)) := by
      simp [nodeValue, HarderNarasimhan.Data.lin, E.cast, intCastMatrix₂]
    rw [← cast, h, Int.cast_zero])

theorem map_bar_Gam_le (hp : E.Off ((p.1 : A.F), (p.2 : A.F))) (v : Fin k) (e : ℕ) :
    (A.B.bar ℓ (E.Gam e)).map (evRow p e) ≤ (A.pl ℓ).T.pw (E.R v * padicValInt ℓ (nodeValue E v p))
      ((A.pl ℓ).joinMap ((padicValInt ℓ (nodeValue E v p) : ℝ≥0) • E.z v)).pt.1 := by
  classical
  have le : E.Gam e ≤
      (directSumSub fun j : Fin e => (E.z v).step (E.R v - j)).map (intCastMatrix₂ A.F (formMat (E.gz v) e)) := by
    rw [show intCastMatrix₂ A.F (formMat (E.gz v) e) = formMat (intCastMatrix₂ A.F (E.gz v)) e from
      formMat_map (Int.castRingHom A.F) _ e, ← E.cast]
    exact iInf_le _ v
  refine (map_mono _ ((A.B.bar ℓ).mono le)).trans ?_
  rw [bar_map_split A ℓ (formMat_split (E.one v) e), map_map, evRow_mul_formMat]
  exact map_bar_directSum_le A ℓ (E.fin v) (nodeValue_ne_zero E hp v) _ _ e

variable (A)

theorem le_tauAt {t : Matrix Unit ι ℤ} {S : A.M.Sub ι} (hS : A.B.toLeveledPartitionPartyModel.Word S) {n : A.X ℓ} {ϑ : ℝ}
    (h : (A.B.bar ℓ S).map t ≤ (A.pl ℓ).T.pw ϑ n.pt.1) :
    ϑ * FiniteLengthSystem.lg (S.map (intCastMatrix₂ A.F t)) - A.B.bAt ℓ (S.map (intCastMatrix₂ A.F t)) n ≤ (A.B.tauAtE ℓ t S).toReal := by
  obtain ⟨pure, rk⟩ := A.B.bar_pure ℓ (S.map (intCastMatrix₂ A.F t))
  have low := idx_le_bSub (φ := 0) pure (uniformizerPow_mem_L ϑ n.pt.2) (h.trans_eq (PP.Sub.pow_unit _).symm)
    (by rw [neg_zero, uniformizerPow_zero pure.1]; exact ContactStep.bar_map A ℓ t S)
    (ContactStep.tauAtE_ne_top A ℓ (A.dg.summable t S hS))
  have shift := bSub_uniformizerPow pure n.pt.2 (-ϑ)
  rw [neg_neg, rk] at shift
  rw [shift, idx, (A.pl ℓ).T.rel_of_le (ContactStep.bar_map A ℓ t S), ENNReal.toReal_zero] at low
  rw [ArithOver.bAt, ArithOver.tauAtE]
  linarith

end TorsionLower

open PP PP.Sub Closed TorsionLower in
theorem torsionLower : TorsionLower := by
  intro A k E ℓ p v e hp
  refine le_tauAt A ℓ (ContactStep.word_Gam E e) ((map_bar_Gam_le ℓ E hp v e).trans_eq ?_)
  rw [Place.nu_pt, ← uniformizerPow_add _ _ ((A.pl ℓ).T.L_le _ ((A.pl ℓ).joinMap _).pt.2), Fil.mean_smul, NNReal.coe_natCast]
  congr 1
  ring

end AbcNumberFields.DegreeFree.Laws.CurveB
