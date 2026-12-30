module

public import AbcConjecture.Foundations.Places.ModelTags.SpansAndVolumes
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.ApproximateInclusion

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace AbcFoundations

namespace PP.Sub
variable {R : Type} [CommRing R] {M : PP.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

open Classical in
def smul (q : R) (S : M.Sub ι) : M.Sub ι := S.map (q • 1)

theorem smul_eq [DecidableEq ι] (q : R) (S : M.Sub ι) : S.smul q = S.map (q • (1 : Matrix ι ι R)) := by
  unfold smul
  congr!
theorem mem_smul {q : R} {S : M.Sub ι} {y} : y ∈ (S.smul q).1 ↔ ∃ x ∈ S.1, q • x = y := by
  simp only [smul, mem_map, act_smul, act_one]
theorem smul_le (q : R) (S : M.Sub ι) : S.smul q ≤ S := fun _ hy =>
  let ⟨_, hx, e⟩ := mem_smul.1 hy
  e ▸ S.1.smul_mem q hx
theorem smul_sup (q : R) (S S' : M.Sub ι) : (S ⊔ S').smul q = S.smul q ⊔ S'.smul q := map_sup _ S S'
theorem smul_one (S : M.Sub ι) : S.smul 1 = S := by classical rw [smul_eq, one_smul, map_one]
theorem smul_mul (p q : R) (S : M.Sub ι) : S.smul (p * q) = (S.smul q).smul p := by
  classical simp only [smul_eq, map_map, Matrix.smul_mul, Matrix.one_mul, smul_smul]
theorem smul_map (q : R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).smul q = (S.smul q).map t := by
  classical simp only [smul_eq, map_map, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
theorem smul_oplus (q : R) (S : M.Sub ι) (B : M.Sub κ) : (S.oplus B).smul q = (S.smul q).oplus (B.smul q) := by
  classical
  rw [smul_eq, smul_eq, smul_eq, ← map_fromBlocks, ← fromBlocks_one, fromBlocks_smul, smul_zero, smul_zero]
theorem smul_pow (q : R) (U : M.Sub Unit) : (U.pow ι).smul q = (U.smul q).pow ι := by
  refine ext_mem fun y => ?_
  simp only [mem_smul, mem_pow]
  refine ⟨fun ⟨x, hx, e⟩ i => ⟨_, hx i, e ▸ rfl⟩, fun h => ?_⟩
  choose x hx e using h
  exact ⟨fun i => x i (), hx, funext fun i => congrFun (e i) ()⟩
theorem smul_inf_comap [DecidableEq κ] {q : R} (t : Matrix κ ι R) {S : M.Sub ι} {B : M.Sub κ}
    (h : (S.map t ⊔ B) ⊓ comap (q • (1 : Matrix κ κ R)) ⊥ = ⊥) :
    (S ⊓ B.comap t).smul q = S.smul q ⊓ (B.smul q).comap t := by
  refine ext_mem fun y => ?_
  simp only [mem_smul, mem_inf, mem_comap]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, _, hx', (map_smul _ _ _).symm⟩
  · rintro ⟨⟨x, hx, rfl⟩, b, hb, e⟩
    have : act M.W t x - b ∈ (⊥ : M.Sub κ).1 := h ▸ mem_inf.2
      ⟨Submodule.sub_mem_sup ⟨x, hx, rfl⟩ hb, mem_comap.2 (mem_bot.2 (by
        rw [act_smul, act_one, smul_sub, e, map_smul, sub_self]))⟩
    exact ⟨x, ⟨hx, sub_eq_zero.1 (mem_bot.1 this) ▸ hb⟩, rfl⟩
theorem le_smul_sup_smul {p q : R} (h : IsCoprime p q) (S : M.Sub ι) : S ≤ S.smul p ⊔ S.smul q := by
  obtain ⟨a, b, e⟩ := h
  refine fun x hx => mem_sup.2
    ⟨_, mem_smul.2 ⟨_, S.1.smul_mem a hx, rfl⟩, _, mem_smul.2 ⟨_, S.1.smul_mem b hx, rfl⟩, ?_⟩
  rw [smul_smul, smul_smul, ← add_smul, mul_comm p, mul_comm q, e, one_smul]
end PP.Sub

namespace Closed
open PP.Sub
variable {T : Closed} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι} {q : ℤ} {t : ℝ}

theorem smul_mem_C (q : ℤ) (hS : S ∈ T.C ι) : S.smul q ∈ T.C ι := T.map_mem'' _ S hS
theorem piPow_smul (t : ℝ) (q : ℤ) (hS : S ∈ T.C ι) : T.pw t (S.smul q) = (T.pw t S).smul q := uniformizerPow_map t _ hS

variable (T q t) in
structure Shifts (S : T.Sub ι) : Prop where
  mem : S ∈ T.C ι
  eq : S.smul q = T.pw t S

namespace Shifts
theorem pw (h : T.Shifts q t S) (s : ℝ) : T.Shifts q t (T.pw s S) :=
  ⟨T.power_mem_aux s S h.mem, by rw [← piPow_smul s q h.mem, h.eq, ← uniformizerPow_add _ _ h.mem, ← uniformizerPow_add _ _ h.mem, add_comm]⟩
theorem sup (h : T.Shifts q t S) (h' : T.Shifts q t S') : T.Shifts q t (S ⊔ S') :=
  ⟨(T.C ι).sup_mem h.mem h'.mem, by rw [smul_sup, h.eq, h'.eq, uniformizerPow_sup t h.mem h'.mem]⟩
theorem map (h : T.Shifts q t S) (g : Matrix κ ι ℤ) : T.Shifts q t (S.map g) :=
  ⟨T.map_mem'' g S h.mem, by rw [smul_map, h.eq, uniformizerPow_map t g h.mem]⟩
theorem oplus (h : T.Shifts q t S) {B : T.Sub κ} (h' : T.Shifts q t B) : T.Shifts q t (S.oplus B) :=
  ⟨T.oplus_mem'' S h.mem B h'.mem, by rw [smul_oplus, h.eq, h'.eq, piPow_oplus t h.mem h'.mem]⟩
theorem pow {U : T.Sub Unit} (h : T.Shifts q t U) (ι : Type) [Fintype ι] : T.Shifts q t (U.pow ι) :=
  ⟨pow_mem h.mem, by rw [PP.Sub.smul_pow, h.eq, uniformizerPow_pow t h.mem]⟩

variable (ho : T.Shifts q t T.o)
include ho
theorem inf_ker [DecidableEq ι] (h : T.Shifts q t S) : S ⊓ comap (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  refine le_bot_iff.1 (le_of_le_window (T.inf_comap _ S h.mem ⊥ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => ?_)
  have hB := (ho.pow ι).pw φ
  have hS := h.sup hB
  have e := T.rel_eq_map_add_ker (q • (1 : Matrix ι ι ℤ)) (le_sup_right : T.pw φ (T.o.pow ι) ≤ S ⊔ _)
  rw [← smul_eq, ← smul_eq, hB.eq, hS.eq, rel_uniformizerPow_eq_rel t hS.mem hB.mem] at e
  have fin := rel_L_ne_top (window_mem_finiteVolume φ h.mem) (uniformizerPow_mem_L φ (T.o_mem ι))
  have e₀ := (ENNReal.add_right_inj fin).1 ((add_zero _).trans e)
  exact (inf_le_inf_right _ le_sup_left).trans ((T.strict e₀.symm).trans le_sup_right)
theorem inf_comap (h : T.Shifts q t S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (h' : T.Shifts q t B) :
    T.Shifts q t (S ⊓ B.comap g) := by
  classical
  exact ⟨T.inf_comap g S h.mem B h'.mem, by
    rw [smul_inf_comap g (ho.inf_ker ((h.map g).sup h')), h.eq, h'.eq, piPow_inf_comap t g h.mem h'.mem]⟩
theorem eval {A : Type} {U : A → T.Sub Unit} (hU : ∀ a, T.Shifts q t (U a)) (e : FormalExpr ℤ A ι) :
    T.Shifts q t (e.eval U) := by
  induction e with
  | gen a => exact hU a
  | oplus _ _ ih ih' => exact ih.oplus ih'
  | map g _ _ ih => exact ih.map g
  | infComap g _ _ ih ih' => exact ho.inf_comap ih g ih'
theorem of_mem_L {A : Type} {U : A → T.Sub Unit} (gen : T.toNormSys.Gen U) (hU : ∀ a, T.Shifts q t (U a))
    (hS : S ∈ T.L ι) : T.Shifts q t S := by
  have hC := T.L_le ι hS
  refine ⟨hC, le_antisymm ?_ ?_⟩
  all_goals
    refine T.le_of_forall_rel_le fun ε hε => ?_
    obtain ⟨e, he⟩ := gen.2 ι S hS ε hε
    have hE := ho.eval hU e
    refine (T.rel_triangle _ ((e.eval U).smul q) _).trans (le_trans (add_le_add ?_ ?_) he.le)
  · exact T.rel_map_le _ _ _
  · rw [hE.eq, rel_uniformizerPow_eq_rel t hE.mem hC]
  · rw [hE.eq, rel_uniformizerPow_eq_rel t hC hE.mem]
  · exact T.rel_map_le _ _ _
theorem of_mem_C {A : Type} {U : A → T.Sub Unit} (gen : T.toNormSys.Gen U) (hU : ∀ a, T.Shifts q t (U a))
    (hS : S ∈ T.C ι) : T.Shifts q t S := by
  have hw : ∀ φ, (T.win φ S).smul q = T.pw t (T.win φ S) := fun φ => (ho.of_mem_L gen hU (window_mem_finiteVolume φ hS)).eq
  have hq := smul_mem_C q hS
  have ht := T.power_mem_aux t S hS
  refine ⟨hS, le_antisymm (le_of_le_window hq ht fun φ => ?_) (le_of_le_window ht hq fun φ => ?_)⟩
  · rw [win, T.power_sup_power t φ S hS, ← win, ← hw]
    exact map_mono _ (le_window₂ _ S)
  · refine ((uniformizerPow_le_uniformizerPow_iff t hS (window_mem_closed φ hS)).2 (le_window₂ φ S)).trans ?_
    rw [← hw, win, smul_sup]
    exact sup_le_sup_left (smul_le _ _) _
end Shifts

theorem tendsto_rel_piPow (hS : S ∈ T.C ι) (φ : ℝ) :
    Tendsto (fun k : ℕ => T.rel (T.pw k S) (T.pw φ (T.o.pow ι))) atTop (𝓝 0) := by
  have h := (T.tails _ (window_mem_finiteVolume 0 hS)).comp
    (tendsto_atTop_add_const_right _ (-φ) (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun k => ?_
  refine le_trans ?_ le_self_add
  rw [show φ = k + -(k + -φ) by ring, uniformizerPow_add _ _ o_mem_C, rel_uniformizerPow_eq_rel _ hS (T.power_mem_aux _ _ o_mem_C)]
  simpa using T.rel_mono_left (le_window₂ 0 S) _

section Prime
variable {ℓ : ℕ} (h : ∀ {ι : Type} [Fintype ι], ∀ S ∈ T.C ι, S.smul (ℓ : ℤ) = T.pw 1 S)
include h
theorem smul_pow_eq (hS : S ∈ T.C ι) (k : ℕ) : S.smul ((ℓ : ℤ) ^ k) = T.pw k S := by
  induction k with
  | zero => rw [pow_zero, PP.Sub.smul_one, Nat.cast_zero, uniformizerPow_zero hS]
  | succ k ih => rw [pow_succ', PP.Sub.smul_mul, ih, h _ (T.power_mem_aux _ S hS), ← uniformizerPow_add _ _ hS, Nat.cast_succ, add_comm]
theorem smul_eq_of_coprime (hq : IsCoprime q ℓ) (hS : S ∈ T.C ι) : S.smul q = S := by
  refine le_antisymm (smul_le q S) (le_of_le_window hS (smul_mem_C q hS) fun φ => T.strict (le_zero_iff.1 ?_))
  refine ge_of_tendsto' (tendsto_rel_piPow hS φ) fun k => ?_
  have e := le_smul_sup_smul (hq.pow_right (n := k)) S
  rw [smul_pow_eq h hS] at e
  refine (T.rel_mono_left e _).trans ((T.rel_sup_sup_le _ _ _ _).trans ?_)
  rw [T.rel_self, zero_add]
theorem atPrime_of_smul (hℓ : ℓ.Prime) : T.AtPrime ℓ := fun {ι} _ _ S hS q hq => by
  have := Fact.mk hℓ
  obtain ⟨q', e⟩ := padicValInt_dvd (p := ℓ) q
  have hq' : IsCoprime q' ℓ := ((Nat.prime_iff_prime_int.1 hℓ).coprime_iff_not_dvd.2 fun ⟨c, hc⟩ => by
    have : (ℓ : ℤ) ^ (padicValInt ℓ q + 1) ∣ q := ⟨c, by rw [pow_succ, mul_assoc, ← hc, ← e]⟩
    simpa [hq] using (padicValInt_dvd_iff _ q).1 this).symm
  rw [← smul_eq, ← smul_pow_eq h hS]
  nth_rw 1 [e]
  rw [PP.Sub.smul_mul, smul_eq_of_coprime h hq' hS]
end Prime
end Closed

end AbcFoundations
