module

public import AbcConjecture.Foundations.Places.ClosedSubobjects
public import AbcConjecture.Foundations.HadamardValuedLattices.Subquotients.KroneckerProduct
public import AbcConjecture.Foundations.HadamardValuedLattices.Subsystems.ClosedClasses
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthPower

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open PP PP.Sub

namespace ResidueLift
variable {T : Closed} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev low (T : Closed) (ι : Type) [Fintype ι] : T.Sub ι := T.pw 1 (T.o.pow ι)

theorem low_mem : low T ι ∈ T.C ι := T.power_mem_aux 1 _ Closed.o_mem_C
theorem low_le : low T ι ≤ T.o.pow ι := T.powUniformizerLe 1 zero_le_one _ Closed.o_mem_C
theorem o_mem : T.o ∈ T.C Unit := pow_unit T.o ▸ Closed.o_mem_C
theorem low_eq_pow : low T ι = (T.pw 1 T.o).pow ι := Closed.uniformizerPow_pow 1 o_mem
theorem low_map_le (t : Matrix κ ι ℤ) : (low T ι).map t ≤ low T κ := by
  rw [low_eq_pow, low_eq_pow]
  exact map_pow_le t _
theorem low_sum : low T (ι ⊕ κ) = (low T ι).oplus (low T κ) := by
  rw [low_eq_pow, low_eq_pow, low_eq_pow, pow_sum]
theorem rel_low_ne_top {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.rel S (low T ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (Closed.uniformizerPow_mem_L 1 (T.o_mem ι))).2 (T.rel_mono_left ho _)
theorem map_le_o (t : Matrix κ ι ℤ) {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : S.map t ≤ T.o.pow κ :=
  (map_mono t ho).trans (map_pow_le t _)
theorem oplus_le_o {S : T.Sub ι} {B : T.Sub κ} (ho : S ≤ T.o.pow ι) (ho' : B ≤ T.o.pow κ) :
    S.oplus B ≤ T.o.pow (ι ⊕ κ) := (oplus_mono ho ho').trans (pow_sum _).ge
theorem window_one_mem {S : T.Sub ι} (hS : S ∈ T.C ι) : T.win 1 S ∈ T.C ι := (T.C ι).sup_mem hS low_mem
theorem window_one_le₂ {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.win 1 S ≤ T.o.pow ι := sup_le ho low_le
theorem window_one_eq_of_low_le {S : T.Sub ι} (h : low T ι ≤ S) : T.win 1 S = S := sup_eq_left.2 h

structure Lift (T : Closed) (R : Type) [CommRing R] where
  M : FiniteLengthSystem.{0} R
  above : ∀ {ι : Type} [Fintype ι], M.Sub ι ↪o T.Sub ι
  range : ∀ {ι} [Fintype ι] (S : T.Sub ι), (∃ X, above X = S) ↔ S ∈ T.C ι ∧ low T ι ≤ S ∧ S ≤ T.o.pow ι
  lg : ∀ {ι} [Fintype ι] (X : M.Sub ι), FiniteLengthSystem.lg X = T.rk (above X)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub ι),
    above (X.map (intCastMatrix₂ R t)) = (above X).map t ⊔ low T κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub κ),
    above (X.comap (intCastMatrix₂ R t)) = (above X).comap t ⊓ T.o.pow ι

namespace Lift
variable {R : Type} [CommRing R] (l : Lift T R)

theorem mem (X : l.M.Sub ι) : l.above X ∈ T.C ι := ((l.range _).1 ⟨X, rfl⟩).1
theorem low_le (X : l.M.Sub ι) : low T ι ≤ l.above X := ((l.range _).1 ⟨X, rfl⟩).2.1
theorem le_o (X : l.M.Sub ι) : l.above X ≤ T.o.pow ι := ((l.range _).1 ⟨X, rfl⟩).2.2
theorem above_top : l.above (⊤ : l.M.Sub ι) = T.o.pow ι := by
  obtain ⟨X, hX⟩ := (l.range (T.o.pow ι)).2 ⟨Closed.o_mem_C, ResidueLift.low_le, le_rfl⟩
  exact le_antisymm (l.le_o ⊤) (hX ▸ l.above.monotone le_top)
theorem above_bot : l.above (⊥ : l.M.Sub ι) = low T ι := by
  obtain ⟨X, hX⟩ := (l.range (low T ι)).2 ⟨low_mem, le_rfl, ResidueLift.low_le⟩
  exact le_antisymm (hX ▸ l.above.monotone bot_le) (l.low_le ⊥)
theorem above_sup (X Y : l.M.Sub ι) : l.above (X ⊔ Y) = l.above X ⊔ l.above Y := by
  obtain ⟨Z, hZ⟩ := (l.range (l.above X ⊔ l.above Y)).2
    ⟨(T.C ι).sup_mem (l.mem X) (l.mem Y), le_sup_of_le_left (l.low_le X), sup_le (l.le_o X) (l.le_o Y)⟩
  refine le_antisymm (hZ ▸ l.above.monotone (sup_le ?_ ?_))
    (sup_le (l.above.monotone le_sup_left) (l.above.monotone le_sup_right))
  exacts [l.above.le_iff_le.1 (hZ ▸ le_sup_left), l.above.le_iff_le.1 (hZ ▸ le_sup_right)]
theorem above_inf (X Y : l.M.Sub ι) : l.above (X ⊓ Y) = l.above X ⊓ l.above Y := by
  obtain ⟨Z, hZ⟩ := (l.range (l.above X ⊓ l.above Y)).2
    ⟨(T.C ι).inf_mem (l.mem X) (l.mem Y), le_inf (l.low_le X) (l.low_le Y), inf_le_of_left_le (l.le_o X)⟩
  refine le_antisymm (le_inf (l.above.monotone inf_le_left) (l.above.monotone inf_le_right))
    (hZ ▸ l.above.monotone (le_inf ?_ ?_))
  exacts [l.above.le_iff_le.1 (hZ ▸ inf_le_left), l.above.le_iff_le.1 (hZ ▸ inf_le_right)]
theorem above_oplus (X : l.M.Sub ι) (Y : l.M.Sub κ) :
    l.above (X.oplus Y : l.M.Sub (ι ⊕ κ)) = (l.above X).oplus (l.above Y) := by
  have cast : ∀ {α β : Type} (f : α → β), sel R f = intCastMatrix₂ R (sel ℤ f) := fun f =>
    (selectionMatrix_map₄ (Int.castRingHom R) f).symm
  rw [oplus_eq, above_inf, cast, cast, l.comap, l.comap, ← inf_inf_distrib_right, ← oplus_eq,
    inf_eq_left.2 (oplus_le_o (l.le_o X) (l.le_o Y))]
theorem mass : l.M.mass = 1 := by
  rw [FiniteLengthSystem.mass, l.lg, above_top, Closed.pure_o.2, Fintype.card_unit, Nat.cast_one]

def rebase (l : Lift T ℤ) {N : FiniteLengthSystem.{0} R} (B : FiniteLengthSystem.Rebase l.M N) : Lift T R where
  M := N
  above := (B.app _).symm.toOrderEmbedding.trans l.above
  range S := (B.app _).symm.surjective.exists.symm.trans (l.range S)
  lg X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    simpa [B.length_app] using l.lg A
  map t X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    change l.above ((B.app _).symm (Sub.map (t.map (algebraMap ℤ R)) _)) = (l.above ((B.app _).symm _)).map t ⊔ _
    rw [← B.app_map, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
    exact l.map t A
  comap t X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    change l.above ((B.app _).symm (Sub.comap (t.map (algebraMap ℤ R)) _)) = (l.above ((B.app _).symm _)).comap t ⊓ _
    rw [← B.app_comap, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
    exact l.comap t A
end Lift

theorem piPow_one_o_le : T.pw 1 T.o ≤ T.o := T.powUniformizerLe 1 zero_le_one _ o_mem
theorem rel_o_ne_top : T.rel T.o (T.pw 1 T.o) ≠ ∞ := by
  simpa only [low, pow_unit] using rel_low_ne_top (le_refl (T.o.pow Unit))

abbrev full (T : Closed) : FiniteLengthSystem.{0} ℤ := T.toLen.sq T.o (T.pw 1 T.o) piPow_one_o_le rel_o_ne_top

def cover : (full T).Sub ι ↪o T.Sub ι :=
  OrderEmbedding.ofMapLEIff (fun X => (TateTwistSubquotients.up ι).symm (Len.lift X)) fun _ _ =>
    (TateTwistSubquotients.up ι).symm.le_iff_le.trans Len.lift_le

theorem up_cover (X : (full T).Sub ι) : TateTwistSubquotients.up ι (cover X) = Len.lift X := (TateTwistSubquotients.up ι).apply_symm_apply _
theorem cover_inf (X Y : (full T).Sub ι) : cover (X ⊓ Y) = cover X ⊓ cover Y :=
  (congrArg (TateTwistSubquotients.up ι).symm (Len.lift_inf X Y)).trans ((TateTwistSubquotients.up ι).symm.map_inf _ _)
theorem cover_sup (X Y : (full T).Sub ι) : cover (X ⊔ Y) = cover X ⊔ cover Y :=
  (congrArg (TateTwistSubquotients.up ι).symm (Len.lift_sup X Y)).trans ((TateTwistSubquotients.up ι).symm.map_sup _ _)
theorem cover_bot : cover (⊥ : (full T).Sub ι) = low T ι :=
  (TateTwistSubquotients.up ι).symm_apply_eq.2 <| Len.lift_bot.trans <| by rw [low_eq_pow, TateTwistSubquotients.up_pow]
theorem cover_top : cover (⊤ : (full T).Sub ι) = T.o.pow ι :=
  (TateTwistSubquotients.up ι).symm_apply_eq.2 <| Len.lift_top.trans <| by rw [TateTwistSubquotients.up_pow]
theorem cover_map (t : Matrix κ ι ℤ) (X : (full T).Sub ι) :
    cover (X.map t : (full T).Sub κ) = (cover X).map t ⊔ low T κ :=
  (TateTwistSubquotients.up κ).symm_apply_eq.2 <| (Len.lift_map t X).trans <| by
    rw [OrderIso.map_sup, TateTwistSubquotients.up_map, low_eq_pow, TateTwistSubquotients.up_pow, up_cover]
theorem cover_comap (t : Matrix κ ι ℤ) (X : (full T).Sub κ) :
    cover (X.comap t : (full T).Sub ι) = (cover X).comap t ⊓ T.o.pow ι :=
  (TateTwistSubquotients.up ι).symm_apply_eq.2 <| (Len.lift_comap t X).trans <| by
    rw [OrderIso.map_inf, TateTwistSubquotients.up_comap, TateTwistSubquotients.up_pow, up_cover]
theorem rel_cover (X Y : (full T).Sub ι) : T.rel (cover X) (cover Y) = (full T).rel X Y := by
  rw [← TateTwistSubquotients.rel_up T.toPreLen, up_cover, up_cover]
  rfl
theorem exists_cover {S : T.Sub ι} (h : low T ι ≤ S) (ho : S ≤ T.o.pow ι) : ∃ X : (full T).Sub ι, cover X = S :=
  ⟨Len.res piPow_one_o_le rel_o_ne_top (TateTwistSubquotients.up ι S), (TateTwistSubquotients.up ι).symm_apply_eq.2 <| (TateTwistSubquotients.sqLift_sqRes_up piPow_one_o_le S).trans <|
    by rw [inf_eq_left.2 ho, ← low_eq_pow, sup_eq_left.2 h]⟩

private theorem mem_of_eq {S S' : T.Sub ι} (e : S = S') (h : S' ∈ T.C ι) : S ∈ T.C ι := e ▸ h

theorem opClosed : OpClosed (M := (full T).toPP) fun ι _ => {X | cover X ∈ T.C ι} where
  bot _ _ := mem_of_eq cover_bot low_mem
  inf {ι} _ X Y hX hY := mem_of_eq (cover_inf X Y) ((T.C ι).inf_mem hX hY)
  sup {ι} _ X Y hX hY := mem_of_eq (cover_sup X Y) ((T.C ι).sup_mem hX hY)
  map {_ κ} _ _ t X hX := mem_of_eq (cover_map t X) ((T.C κ).sup_mem (T.map_mem'' t _ hX) low_mem)
  comap t X hX :=
    mem_of_eq ((cover_comap t X).trans (inf_comm _ _)) (T.inf_comap t _ Closed.o_mem_C _ hX)

theorem cl_subset (ι : Type) [Fintype ι] :
    ValLat.cl (L := (full T).Sub ι) {X | cover X ∈ T.C ι} ⊆ {X | cover X ∈ T.C ι} := by
  intro X hX
  choose Y hY d using fun n : ℕ => hX (1 / (n + 1)) Nat.one_div_pos_of_nat
  refine T.L_le ι (T.closed (fun n => cover (Y n)) _ (fun n => ?_) ?_)
  · have h := T.window_mem 1 _ (hY n)
    rwa [sup_eq_left.2 (cover_bot.ge.trans (cover.monotone bot_le))] at h
  · have lim := ENNReal.tendsto_ofReal (squeeze_zero (fun n => ValLat.d1_nonneg X (Y n)) (fun n => (d n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [ENNReal.ofReal_zero] at lim
    refine lim.congr fun n => ?_
    rw [rel_cover, rel_cover, FiniteLengthSystem.rel_eq_ofReal, FiniteLengthSystem.rel_eq_ofReal, ValLat.d1_comm, ValLat.d1_eq,
      ENNReal.ofReal_add (ValLat.rel_nonneg ..) (ValLat.rel_nonneg ..)]

theorem exists_lift (T : Closed) : Nonempty (Lift T ℤ) := by
  refine ⟨FiniteLengthSystem.of _ (FiniteLengthSystem.isFLen_sys opClosed cl_subset), fun {ι} _ => OrderEmbedding.ofMapLEIff
    (fun X => cover (opClosed.incl.app ι X)) fun _ _ => cover.le_iff_le, fun {ι} _ S => ⟨?_, fun ⟨hS, h, ho⟩ => ?_⟩,
    fun X => ?_, fun t X => cover_map t (opClosed.incl.app _ X), fun t X => cover_comap t (opClosed.incl.app _ X)⟩
  · rintro ⟨X, rfl⟩
    exact ⟨opClosed.range_incl.le ⟨X, rfl⟩, cover_bot.ge.trans (cover.monotone bot_le),
      (cover.monotone le_top).trans cover_top.le⟩
  · obtain ⟨X, rfl⟩ := exists_cover h ho
    obtain ⟨Y, rfl⟩ := opClosed.range_incl.ge (show X ∈ {X | cover X ∈ T.C ι} from hS)
    exact ⟨Y, rfl⟩
  · rw [Closed.rk, ← low, ← cover_bot]
    exact congrArg ENNReal.toReal (rel_cover _ _).symm

theorem Lift.above_smul (l : Lift T ℤ) (q : ℤ) : l.above (Sub.map (Matrix.of fun _ _ : Unit => q) ⊤) =
    (T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ)) ⊔ low T Unit := by
  have e : (Matrix.of fun _ _ : Unit => q) = q • (1 : Matrix Unit Unit ℤ) := by ext; simp
  rw [e, ← l.above_top]
  exact l.map _ ⊤

theorem exists_lift_rat (h : T.AtZero) : Nonempty (Lift T ℚ) := by
  obtain ⟨l⟩ := exists_lift T
  obtain ⟨N, ⟨B⟩⟩ := FiniteLengthSystem.exists_rebase_rat l.M fun q hq => by
    have onto : Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : l.M.Sub Unit) = ⊤ := l.above.injective <| by
      rw [l.above_smul, h _ Closed.o_mem_C q hq, l.above_top, sup_eq_left.2 low_le]
    have e := FiniteLengthSystem.length_eq_map_add_ker (Matrix.of fun _ _ : Unit => q) (⊤ : l.M.Sub Unit)
    rw [onto, top_inf_eq, left_eq_add] at e
    exact (FiniteLengthSystem.eq_of_le_of_length_le₂ bot_le (e.trans FiniteLengthSystem.length_bot₂.symm).le).symm
  exact ⟨l.rebase B⟩

theorem exists_lift_zmod (P : ℕ) [hP : Fact P.Prime] (h : T.AtPrime P) : Nonempty (Lift T (ZMod P)) := by
  obtain ⟨l⟩ := exists_lift T
  obtain ⟨N, ⟨B⟩⟩ := FiniteLengthSystem.exists_rebase_zmod l.M P <| l.above.injective <| by
    rw [l.above_smul, h _ Closed.o_mem_C P (Int.natCast_ne_zero.2 hP.out.ne_zero), padicValInt_self, Nat.cast_one,
      l.above_bot, sup_idem]
  exact ⟨l.rebase B⟩
end ResidueLift

end AbcFoundations
