module

public import AbcConjecture.Foundations.Places.Real.Tags
public import AbcConjecture.Foundations.Places.Places
import AbcConjecture.Foundations.Places.Real.Place.Purity
import AbcConjecture.Foundations.Places.Real.Place.SumsAndMeets
import AbcConjecture.Foundations.Preliminaries.Filtrations.Finite

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace RealTag
open Arith
variable {A : Arith} {σ : RScale} {d : Degree A} (R : (sys d σ).Real)

theorem pure_sub (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.Word (S J)) :
    R.C.Pure (R.U (sub S h)) ∧ Tendsto (fun J => FiniteLengthSystem.lg (S J)) σ.𝒰 (𝓝 (R.C.rk (R.U (sub S h)))) :=
  ⟨pure_U_sub R h, rk_sub R h ▸ tendsto_length_ultralimit S⟩
theorem U_sub_le {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.Word (S J)) (h' : ∀ J, A.Word (S' J))
    (e : Tendsto (fun J => ValLat.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) : R.U (sub S h) ≤ R.U (sub S' h') :=
  (U_sub_eq_inf R h h' e).ge.trans (R.mono (sub_le_sub _ _ fun _ => inf_le_right))
theorem exists_sup {l : RealTag A σ} (h : l.IsBoundedBelowTag) (l' : RealTag A σ) :
    ∃ l'' : RealTag A σ, l''.IsBoundedBelowTag ∧ R.U l'' = R.U l ⊔ R.U l' :=
  ⟨plus l l', h.mono (le_plus_left l l'), U_plus R l l'⟩
theorem exists_inf {l l' : RealTag A σ} (h : l.IsBoundedBelowTag) (h' : l'.IsBoundedBelowTag) :
    ∃ l'' : RealTag A σ, l''.IsBoundedBelowTag ∧ R.U l'' = R.U l ⊓ R.U l' :=
  ⟨meet l l', h.meet h', U_meet R h h'⟩
theorem IsBoundedBelowTag.sh {l : RealTag A σ} (h : l.IsBoundedBelowTag) (ϑ : ℝ) : (sh ϑ l).IsBoundedBelowTag := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ - ϑ, (sh_mono_left o (by linarith)).trans ((sh_add (-φ) ϑ o).2.trans (sh_mono ϑ hφ))⟩
theorem IsBoundedBelowTag.mv {l : RealTag A σ} (h : l.IsBoundedBelowTag) (g : ℕ → GG Name) : (mv g l).IsBoundedBelowTag := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, mv_o (A := A) (σ := σ) g ▸ mv_mono g hφ⟩

def points : Set R.C.X := {x | ∃ l : RealTag A σ, l.IsBoundedBelowTag ∧ x.pt.1 = R.U l}
private theorem stable : R.C.Stable {n | ∃ l : RealTag A σ, l.IsBoundedBelowTag ∧ n = R.U l} where
  mem := by rintro _ ⟨l, h, rfl⟩; exact (h.U R).1
  bdd := by rintro _ ⟨l, h, rfl⟩; exact (h.U R).2.1
  sup := by rintro _ ⟨l, h, rfl⟩ _ ⟨l', -, rfl⟩; exact (exists_sup R h l').imp fun _ e => ⟨e.1, e.2.symm⟩
  inf := by rintro _ ⟨l, h, rfl⟩ _ ⟨l', h', rfl⟩; exact (exists_inf R h h').imp fun _ e => ⟨e.1, e.2.symm⟩
  pw := by rintro _ ⟨l, h, rfl⟩ ϑ; exact ⟨_, h.sh (-ϑ), (neg_neg ϑ ▸ R.U_sh (-ϑ) l :).symm⟩
  ne := ⟨_, o, floored_o, rfl⟩
theorem cconv_closure_points : IsClosedConvexNonempty (closure (points R)) := (stable R).cconv_closure
theorem mem_closure_vol {x : R.C.X} (hx : x ∈ closure (points R)) (h0 : R.C.toNormSys.vol x.pt.1 = 0) :
    x ∈ closure {x' ∈ points R | R.C.toNormSys.vol x'.pt.1 = 0} :=
  (stable R).mem_closure_vol hx h0

variable {𝔏 : Type} [RkLat 𝔏] (𝔘 : RkLat.IsUltra σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
include 𝔘 in
theorem mass_ultra : mass 𝔏 = 1 := by
  rw [mass, ← 𝔘.cls_top]
  exact tendsto_nhds_unique (𝔘.tendsto_val ⊤) (tendsto_const_nhds.congr fun _ => A.mass.symm)
theorem exists_word_rep (S : 𝔏) : ∃ S' : ℕ → A.M.Sub Unit, (∀ J, A.Word (S' J)) ∧ 𝔘.cls S' = S := by
  obtain ⟨S₀, rfl⟩ := 𝔘.surj S
  choose S' word near using fun J : ℕ => A.dense Unit (S₀ J) (1 / ((J : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine ⟨S', word, (ValLat.eq_of_d1 (tendsto_nhds_unique (𝔘.tendsto_d1 S₀ S') ?_)).symm⟩
  exact squeeze_zero (fun _ => ValLat.d1_nonneg _ _) (fun J => (near J).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left σ.le)
theorem exists_bar : ∃ bar : 𝔏 →o R.C.Sub Unit, (∀ S, R.C.Pure (bar S)) ∧ (∀ S, R.C.rk (bar S) = val S) ∧
    ∀ S (h : ∀ J, A.Word (S J)), bar (𝔘.cls S) = R.U (sub S h) := by
  choose rep word cls using exists_word_rep 𝔘
  refine ⟨⟨fun S => R.U (sub (rep S) (word S)), fun S S' le => ?_⟩, fun S => (pure_sub R _ _).1, fun S => ?_,
    fun S h => le_antisymm ?_ ?_⟩
  · exact U_sub_le R _ _ (𝔘.cls_le_cls.1 (by rwa [cls, cls]))
  · exact (tendsto_nhds_unique (pure_sub R _ (word S)).2 (𝔘.tendsto_val (rep S))).trans (congrArg val (cls S))
  · exact U_sub_le R _ _ (𝔘.cls_le_cls.1 (cls _).le)
  · exact U_sub_le R _ _ (𝔘.cls_le_cls.1 (cls _).ge)
def place₀ : Place 𝔏 := Place.ofBar R.C (mass_ultra 𝔘) (exists_bar R 𝔘).choose (exists_bar R 𝔘).choose_spec.1
  (exists_bar R 𝔘).choose_spec.2.1
private theorem exists_piPow_bar_eq (β : ℝ) (S : 𝔏) : ∃ l, R.C.pw (-β) ((place₀ R 𝔘).bar S) = R.U l := by
  obtain ⟨S, h, rfl⟩ := exists_word_rep 𝔘 S
  exact ⟨sh β (sub S h), (congrArg (R.C.pw (-β)) ((exists_bar R 𝔘).choose_spec.2.2 S h)).trans (R.U_sh β _).symm⟩
private theorem nuTilde_mem_of_finite {y : Fil 𝔏} (hy : (Set.range y.step).Finite) {r : ℝ} (hr : y.Within r) :
    (place₀ R 𝔘).joinMap y ∈ closure (points R) := by
  have lub := (place₀ R 𝔘).nuTilde_isLUB y hy
  have low : R.U (sh (-r) o) ≤ ((place₀ R 𝔘).joinMap y).pt.1 := by
    refine le_of_eq_of_le ?_ (lub.1 ⟨-r, rfl⟩)
    simp only [hr.low _ le_rfl, Place.bar_top]
    exact (R.U_sh (-r) o).trans (congrArg _ R.U_o)
  refine (stable R).mem_closure (φ := r) (lub.2 ?_) ⟨_, ⟨_, floored_o.sh _, rfl⟩, low⟩ fun b hb => lub.2 ?_
  · rintro _ ⟨β, rfl⟩
    rcases le_or_gt β r with h | h
    · have pure := (place₀ R 𝔘).pure (y.step β)
      exact ((Closed.uniformizerPow_le_uniformizerPow_iff _ pure.1 Closed.o_mem_C_unit).2 (pure.2.1.trans_eq (Closed.pow_unit _))).trans
        (Closed.uniformizerPow_anti (neg_le_neg h) Closed.o_mem_C_unit)
    · simp only [hr.high _ h, Place.bar_bot, Closed.uniformizerPow_bot]
      exact bot_le
  · rintro _ ⟨β, rfl⟩
    obtain ⟨l, e⟩ := exists_piPow_bar_eq R 𝔘 β (y.step β)
    obtain ⟨l', h', e'⟩ := exists_sup R (floored_o.sh (-r)) l
    exact (e.le.trans (le_sup_right.trans e'.ge)).trans
      (hb _ ⟨l', h', rfl⟩ (e'.le.trans (sup_le low (e.ge.trans (lub.1 ⟨β, rfl⟩)))))
theorem nuTilde_mem_closure (y : Fil 𝔏) : (place₀ R 𝔘).joinMap y ∈ closure (points R) := by
  have dense : y ∈ closure {y : Fil 𝔏 | (place₀ R 𝔘).joinMap y ∈ closure (points R)} :=
    Metric.mem_closure_iff.2 fun ε hε =>
      let ⟨y', _, fin, hr, near⟩ := y.exists_finite_near hε
      ⟨y', nuTilde_mem_of_finite R 𝔘 fin hr, near⟩
  exact (isClosed_closure.preimage (place₀ R 𝔘).nuTilde_continuous).closure_subset dense
def place : Place 𝔏 :=
  { place₀ R 𝔘 with
    B := closure (points R), cconv := cconv_closure_points R, nuTilde_mem := nuTilde_mem_closure R 𝔘 }
theorem place_bar (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.Word (S J)) : (place R 𝔘).bar (𝔘.cls S) = R.U (sub S h) :=
  (exists_bar R 𝔘).choose_spec.2.2 S h

private theorem exists_mvLat (g : ℕ → GG Name) : ∃ γ₀ : 𝔏 →o 𝔏,
    (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧ (∀ S, val (γ₀ S) = val S) ∧
      γ₀ ⊤ = ⊤ ∧ ∀ S S', γ₀ (S ⊓ S') = γ₀ S ⊓ γ₀ S' := by
  have lg : ∀ J (S : A.M.Sub Unit), val ((A.act.hom (g J)).app Unit S : A.M.Sub Unit) = val S :=
    fun J => A.act_length (g J) Unit
  obtain ⟨γ₀, cls, -⟩ := 𝔘.exists_map 𝔘 (fun J S => (A.act.hom (g J)).app Unit S) 1
    (.of_forall fun J => ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by rw [lg, lg, one_mul]⟩)
  refine ⟨γ₀, cls, fun S => ?_, ?_, fun S S' => ?_⟩
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    simp only [cls, 𝔘.val_cls, lg]
  · rw [← 𝔘.cls_top, cls]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).app_top)
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    obtain ⟨S', rfl⟩ := 𝔘.surj S'
    rw [← InfHomClass.map_inf, cls, cls, cls, ← InfHomClass.map_inf]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).app_inf _ _)

theorem exists_mvFil (a : R.C.Act (ℕ → GG Name)) (ha : ∀ g l, a.app g (R.U l) = R.U (mv g l)) (g : ℕ → GG Name) :
    ∃ (γ₀ : 𝔏 → 𝔏) (γ : Fil 𝔏 → Fil 𝔏), (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧
      (∀ y β, (γ y).step β = γ₀ (y.step β)) ∧ Isometry γ ∧
      ∀ y n, (place R 𝔘).nu (γ y) = a.mvX g ((place R 𝔘).nu y) ∧
        (place R 𝔘).b (γ y) (a.mvX g n) = (place R 𝔘).b y n := by
  obtain ⟨γ₀, cls, hv, ht, hi⟩ := exists_mvLat 𝔘 g
  have iso : Isometry (Fil.mapVal γ₀ hv ht) := .of_dist_eq (Fil.dist_mapVal γ₀ hv ht hi)
  have bar : ∀ S, (place R 𝔘).bar (γ₀ S) = a.app g ((place R 𝔘).bar S) := fun S => by
    obtain ⟨S, h, rfl⟩ := exists_word_rep 𝔘 S
    rw [cls, place_bar R 𝔘 S h, place_bar R 𝔘 _ fun J => word_act _ (h J), ha, mv_sub]
  refine ⟨γ₀, Fil.mapVal γ₀ hv ht, cls, fun _ _ => rfl, iso, (place R 𝔘).equivariant _ (a.isometry_mvX g) _
    iso.continuous (Fil.mapVal_smul γ₀ hv ht) (fun y => ?_) fun y hy => ?_⟩
  · rw [Fil.ctr, Fil.ctr, Fil.mean_mapVal]
    rfl
  · have lub := (place R 𝔘).nuTilde_isLUB (Fil.mapVal γ₀ hv ht y)
      ((hy.image γ₀).subset (Set.range_subset_iff.2 fun β => ⟨_, ⟨β, rfl⟩, rfl⟩))
    simp only [Fil.mapVal_step, bar] at lub
    refine Chain.ext (Subtype.ext (a.eq_app_of_isLUB g (fun β => R.C.power_mem_aux _ _ ((place R 𝔘).pure _).1)
      (R.C.L_le _ ((place R 𝔘).joinMap y).pt.2) (R.C.L_le _ ((place R 𝔘).joinMap _).pt.2) ((place R 𝔘).nuTilde_isLUB y hy) ?_))
    simp only [a.pw g _ _ ((place R 𝔘).pure _).1]
    exact lub
theorem move_mem_closure_points (a : R.C.Act (ℕ → GG Name)) (ha : ∀ g l, a.app g (R.U l) = R.U (mv g l)) (g : ℕ → GG Name)
    {x : R.C.X} (hx : x ∈ closure (points R)) : a.mvX g x ∈ closure (points R) :=
  map_mem_closure (a.isometry_mvX g).continuous hx fun _ ⟨l, h, e⟩ =>
    ⟨mv g l, h.mv g, (congrArg (a.app g) e).trans (ha g l)⟩

end RealTag
end AbcFoundations
