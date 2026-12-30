import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.ContactStatement

open scoped NNReal ENNReal BigOperators
open Polynomial
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveB
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace ContactStep
open PP PP.Sub Closed HarderNarasimhan Contact

variable (A : Host) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem bar_map (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.B.bar ℓ S).map t ≤ A.B.bar ℓ (S.map (intCastMatrix₂ A.F t)) := by
  have h := A.B.bar_op ℓ (intCastMatrix₂ (𝓞 A.F) t) S
  rwa [A.B.op_int, show toField (intCastMatrix₂ (𝓞 A.F) t) = intCastMatrix₂ A.F t by ext k i; simp [toField, intCastMatrix₂]] at h

theorem bar_top : A.B.bar ℓ (⊤ : A.M.Sub ι) = (A.pl ℓ).T.o.pow ι :=
  PlaceTorsion.eq_of_pure (A.B.bar_pure ℓ ⊤).1 PlaceTorsion.pure_o (A.B.bar_pure ℓ ⊤).1.2.1 (by
    rw [(A.B.bar_pure ℓ ⊤).2, PlaceTorsion.rk_o, FiniteLengthSystem.length_top_eq, A.mass, mul_one])

theorem bar_finset_inf {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.B.bar ℓ (s.inf fun j => (S j).comap (intCastMatrix₂ A.F (t j))) =
      (A.pl ℓ).T.o.pow ι ⊓ s.inf fun j => (A.B.bar ℓ (S j)).comap (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bar_top A ℓ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.B.bar_comap, ih, inf_assoc, inf_comm (s.inf _)]

open Classical in
theorem bar_directSum_eq_iInf_comap (U : ι → A.M.Sub Unit) : A.B.bar ℓ (HarderNarasimhan.directSumSub U) =
    Finset.univ.inf fun j => (A.B.bar ℓ (U j)).comap fun (_ : Unit) i => if i = j then 1 else 0 := by
  have h := bar_finset_inf A ℓ Finset.univ (fun j : ι => selectionMatrix₂ ℤ fun _ : Unit => j) U
  simp only [show ∀ j : ι, intCastMatrix₂ A.F (selectionMatrix₂ ℤ fun _ : Unit => j) = selectionMatrix₂ A.F fun _ : Unit => j from
    fun j => selectionMatrix_map₂ (Int.castRingHom A.F) _] at h
  rw [show HarderNarasimhan.directSumSub U = Finset.univ.inf fun j => (U j).comap (selectionMatrix₂ A.F fun _ : Unit => j) from
    (Finset.inf_univ_eq_iInf _).symm, h]
  refine inf_eq_right.2 fun x hx => mem_pow.2 fun j => ?_
  have := (A.B.bar_pure ℓ (U j)).1.2.1 (mem_comap_selectionMatrix.1 (mem_finset_inf.1 hx j (Finset.mem_univ j)))
  rwa [pow_unit] at this

theorem tauAtE_ne_top {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.extendedTorsion t S ≠ ∞) : A.B.tauAtE ℓ t S ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem cast_ev (u : ℤ) (e : ℕ) : intCastMatrix₂ A.F (ev u e) = evRow ((u : A.F), 1) e := by
  ext k i
  simp [evRow]

theorem cast_shift (n : ℕ) : intCastMatrix₂ A.F (shift n) = mulBy X n n := by
  ext r i
  simp [mulBy_X_apply]

theorem cast_trunc (n e : ℕ) : intCastMatrix₂ A.F (trunc ℤ n e) = trunc A.F n e := by
  ext r i
  simp [trunc]

variable {A ℓ} {u : ℤ} (hu : u ≠ 0) {e n : ℕ}
include hu

theorem rel_ev_le (Γ : A.M.Sub (Fin e))
    (hlg : FiniteLengthSystem.lg (Γ.map (intCastMatrix₂ A.F (ev u e))) = FiniteLengthSystem.lg (Γ.map (intCastMatrix₂ A.F (ev 0 e)))) (n : ℕ) :
    (A.pl ℓ).T.rel (A.B.bar ℓ (Γ.map (intCastMatrix₂ A.F (ev u e)))) ((A.B.bar ℓ Γ).map (ev u e) ⊔
      (A.pl ℓ).T.pw (n * padicValInt ℓ u) (A.B.bar ℓ (Γ.map (intCastMatrix₂ A.F (ev u e))))) ≤
      n * A.B.tauAtE ℓ (ev 0 e) Γ := by
  have hΓ := (A.B.bar_pure ℓ Γ).1
  refine (rel_sup_uniformizerPow_mul_le (A.B.bar_pure ℓ _).1.1 ((A.pl ℓ).T.map_mem'' _ _ hΓ.1) (Nat.cast_nonneg _) n).trans
    (mul_le_mul_right ?_ _)
  rw [rel_sup_uniformizerPow_congr (A.B.bar_pure ℓ _).1 (A.B.bar_pure ℓ (Γ.map (intCastMatrix₂ A.F (ev 0 e)))).1
    (by rw [(A.B.bar_pure ℓ _).2, (A.B.bar_pure ℓ _).2, hlg]) (bar_map A ℓ _ Γ) (bar_map A ℓ _ Γ)
    (Nat.cast_nonneg _)
    (le_antisymm (sup_le (map_le_of_dvd (A.B.ell ℓ) hu (dvd_ev_sub_ev u) hΓ.2.1) le_sup_right)
      (sup_le (map_le_of_dvd (A.B.ell ℓ) hu (fun k i => dvd_sub_comm.1 (dvd_ev_sub_ev u k i)) hΓ.2.1)
        le_sup_right))]
  exact (A.pl ℓ).T.rel_anti_right _ le_sup_left

theorem map_ev_le {Γ : A.M.Sub (Fin e)} {H : A.M.Sub (Fin n)} (hJ : Γ.map (intCastMatrix₂ A.F (trunc ℤ n e)) ≤ H) :
    (A.B.bar ℓ Γ).map (ev u e) ≤ (A.B.bar ℓ H).map (ev u n) ⊔
      (A.pl ℓ).T.pw (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) := by
  rw [← padicValInt_pow]
  refine (map_le_of_dvd (A.B.ell ℓ) (pow_ne_zero n hu) (dvd_ev_sub_trunc u n)
    (A.B.bar_pure ℓ Γ).1.2.1).trans (sup_le_sup_right ?_ _)
  rw [← Sub.map_map]
  exact map_mono _ ((bar_map A ℓ _ Γ).trans ((A.B.bar ℓ).mono hJ))

variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.pl ℓ).T.Sub Unit}
  (h𝔫 : ∀ i : ℕ, (A.pl ℓ).T.pw (i * padicValInt ℓ u) (A.B.bar ℓ (U i)) ≤ 𝔫)
include mono top h𝔫

theorem rel_jet_le {H : A.M.Sub (Fin n)} (hN : H.map (intCastMatrix₂ A.F (shift n)) ≤ H) :
    (A.pl ℓ).T.rel ((A.B.bar ℓ H).map (ev u n)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * FiniteLengthSystem.lg (M := A.M) (H ⊓ directSumSub fun j : Fin n => U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u * FiniteLengthSystem.lg H) := by
  set F : ℕ → A.M.Sub (Fin n) := fun i => H ⊓ directSumSub fun j : Fin n => U (j + i) with hF
  have last : F n = H := by
    have : (fun j : Fin n => U (j + n)) = fun _ => ⊤ :=
      funext fun j => top_unique (top ▸ mono (Nat.le_add_left n j))
    simp only [hF, this, directSumSub_top, inf_top_eq]
  have low : (A.pl ℓ).T.pw (padicValInt ℓ (u ^ n)) ((A.pl ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [padicValInt_pow, ← bar_top A ℓ, ← top]
    exact h𝔫 n
  have h := rel_le_of_chain (H := fun i => A.B.bar ℓ (F i)) (Z := 𝔫.comap (ev u n)) (q := padicValInt ℓ u)
    (fun i => (A.B.bar_pure ℓ _).1)
    (fun i => (A.B.bar ℓ).mono (inf_le_inf_left H (directSumSub_mono fun j => mono (by omega)))) ?_ (Nat.cast_nonneg _)
    (fun i => ?_) n
  · rwa [(A.B.bar_pure ℓ _).2, (A.B.bar_pure ℓ _).2, last, ← PreLen.rel_map_left] at h
  · refine ((A.B.bar ℓ).mono inf_le_right).trans (map_le_iff.1 ?_)
    rw [bar_directSum_eq_iInf_comap]
    refine map_row_le _ _ fun j => ?_
    rw [ev_apply, A.B.ell ℓ _ (A.B.bar_pure ℓ _).1.1 _ (pow_ne_zero _ hu), padicValInt_pow]
    exact h𝔫 j
  · have pure := (A.B.bar_pure ℓ (F (i + 1))).1
    rw [← A.B.ell ℓ _ pure.1 u hu, ← add_sub_cancel (shift n) (u • 1)]
    refine (map_add_le _ _ _).trans (sup_le_sup ((bar_map A ℓ _ _).trans ((A.B.bar ℓ).mono ?_)) (map_le_iff.1 ?_))
    · refine (map_inf_le _ _ _).trans (inf_le_inf hN ?_)
      rw [cast_shift]
      exact map_mulBy_X_directSum_le U n i
    · rw [Sub.map_map]
      refine (map_le_of_dvd (A.B.ell ℓ) (pow_ne_zero n hu) (dvd_ev_mul_sub u) pure.2.1).trans ?_
      rwa [map_zero_matrix, bot_sup_eq]

theorem rel_fibre_le {Γ : A.M.Sub (Fin e)}
    (hlg : FiniteLengthSystem.lg (Γ.map (intCastMatrix₂ A.F (ev u e))) = FiniteLengthSystem.lg (Γ.map (intCastMatrix₂ A.F (ev 0 e))))
    {H : A.M.Sub (Fin n)} (hJ : Γ.map (intCastMatrix₂ A.F (trunc ℤ n e)) ≤ H) (hN : H.map (intCastMatrix₂ A.F (shift n)) ≤ H) :
    (A.pl ℓ).T.rel (A.B.bar ℓ (Γ.map (intCastMatrix₂ A.F (ev u e)))) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * FiniteLengthSystem.lg (M := A.M) (H ⊓ directSumSub fun j : Fin n => U j)) ≤
      n * A.B.tauAtE ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * FiniteLengthSystem.lg H) := by
  have low : (A.pl ℓ).T.pw (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [← bar_top A ℓ, ← top]
    exact h𝔫 n
  have pure := (A.B.bar_pure ℓ (Γ.map (intCastMatrix₂ A.F (ev u e)))).1
  have mid : (A.B.bar ℓ Γ).map (ev u e) ⊔
      (A.pl ℓ).T.pw (n * padicValInt ℓ u) (A.B.bar ℓ (Γ.map (intCastMatrix₂ A.F (ev u e)))) ≤
      (A.pl ℓ).T.pw (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) ⊔ (A.B.bar ℓ H).map (ev u n) :=
    sup_le ((map_ev_le hu hJ).trans_eq (sup_comm _ _))
      (((uniformizerPow_le_uniformizerPow_iff _ pure.1 o_mem_C).2 pure.2.1).trans le_sup_left)
  have h₂ := (A.pl ℓ).T.rel_mono_left mid 𝔫
  rw [PreLen.rel_sup_of_le _ low] at h₂
  refine (add_le_add (((A.pl ℓ).T.rel_triangle _ _ 𝔫).trans
    (add_le_add (rel_ev_le hu Γ hlg n) h₂)) le_rfl).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (rel_jet_le hu mono top h𝔫 hN)

omit hu mono top h𝔫

variable {k : ℕ} (E : A.B.IntegerNodeData₂ k)

theorem word_Gam (e : ℕ) : A.B.toLeveledPartitionPartyModel.Word (E.Gam e) :=
  (E.word_hFam (fun v => (E.fin v).2) e e).2

theorem trunc_Gam_le (e n : ℕ) : (E.Gam e).map (intCastMatrix₂ A.F (trunc ℤ n e)) ≤ (E.labelWordSubbundle e).jet 1 n := by
  refine le_iSup_of_le e ?_
  rw [formMat_one, comap_one, cast_trunc]
  exact map_mono _ (E.Gam_le_hFam le_rfl)

theorem length_map_ev_gamma_eq_rho {u : ℤ} (h : E.Off ((u : A.F), 1)) (e : ℕ) :
    FiniteLengthSystem.lg ((E.Gam e).map (intCastMatrix₂ A.F (ev u e))) = E.rho e := by
  rw [cast_ev]
  exact E.length_eval_sections h e

end ContactStep

open ContactStep Contact HarderNarasimhan in
theorem contactStep : ContactStep := by
  intro A k E ℓ u z R h₀ hu hoff fin hz e
  have det : (1 : Matrix (Fin 2) (Fin 2) A.F).det ≠ 0 := by simp
  have key := ContactStep.rel_fibre_le (ℓ := ℓ) hu (n := 2 * R) (U := fun i => z.step (R - i))
    (fun i j h => z.anti (sub_le_sub_left (Nat.cast_le.2 h) _))
    (by rw [← hz.2.1]; congr 1; push_cast; ring)
    (𝔫 := (A.pl ℓ).T.pw (R * (padicValInt ℓ u : ℝ≥0)) ((A.pl ℓ).joinMap ((padicValInt ℓ u : ℝ≥0) • z)).pt.1)
    (fun i => by rw [A.B.bar_unit]; exact piPow_bar_step_le (A.pl ℓ) fin.1 (padicValInt ℓ u) R i)
    (Γ := E.Gam e) (by rw [ContactStep.length_map_ev_gamma_eq_rho E hoff, ContactStep.length_map_ev_gamma_eq_rho E (by exact_mod_cast h₀)])
    (ContactStep.trunc_Gam_le E e _)
    (by rw [ContactStep.cast_shift]; exact (E.labelWordSubbundle e).jet_mul det _ _)
  have finτ := ContactStep.tauAtE_ne_top A ℓ (A.dg.summable (ev 0 e) _ (ContactStep.word_Gam E e))
  have pos : ∀ {n : ℕ} (S : A.M.Sub (Fin n)), 0 ≤ padicValInt ℓ u * FiniteLengthSystem.lg S := fun S =>
    mul_nonneg (Nat.cast_nonneg _) (FiniteLengthSystem.length_nonneg₃ S)
  have finR := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * R)) finτ,
    ENNReal.ofReal_ne_top (r := padicValInt ℓ u * FiniteLengthSystem.lg ((E.labelWordSubbundle e).jet 1 (2 * R)))⟩
  have key' := ENNReal.toReal_mono finR key
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top finR (le_self_add.trans key)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.add_ne_top.1 finR).1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (pos _),
    ENNReal.toReal_ofReal (pos _), ENNReal.toReal_mul, ENNReal.toReal_natCast, Subbundle₂.length_jet _ det,
    E.labelWordSubbundle_rk] at key'
  have low := le_bSub_nu (A.pl ℓ) (A.B.bar_pure ℓ ((E.Gam e).map (intCastMatrix₂ A.F (ev u e)))).1 z (padicValInt ℓ u) R
  rw [(A.B.bar_pure ℓ _).2, ContactStep.length_map_ev_gamma_eq_rho E hoff] at low
  rw [Subbundle₂.conInt, filtrationLattice, E.labelWordSubbundle_rk, ArithOver.bAt]
  push_cast at key' low
  linarith

end AbcNumberFields.DegreeFree.Laws.CurveB
