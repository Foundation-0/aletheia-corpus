module

public import AbcConjecture.Foundations.Places.Folner.Defs
import AbcConjecture.Foundations.Places.WordLimit.Laws
import AbcConjecture.Foundations.Places.WordLimit.JointLaw
import AbcConjecture.Foundations.Places.WordLimit.Words
import AbcConjecture.Foundations.Preliminaries.Probability.Quadrant

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

private theorem dist_box_two_smul {X : Type*} [MetricSpace X] [HCone X] [Hadamard X] (x y : X) :
    dist (x ⊞₂ y) ((2 : ℝ≥0) • x) = dist x y := by
  rw [box, HCone.dist_smul, dist_comm, mid, dist_geo_left x y ⟨by norm_num, by norm_num⟩]
  push_cast
  ring

namespace PModel
variable (P : PModel) (W : ℕ → CopyWord) (𝒰 : Ultrafilter ℕ)
theorem exists_wordLim : ∃ J Δ, P.IsWordLim W 𝒰 J Δ :=
  ⟨_, fun ℓ _ _ s => ulim 𝒰 fun i => P.Δ ℓ (s.mapLeveledPartitionParty (W i).ap), fun s hs =>
    ⟨(P.wordLim_ultralimit P.model.under 𝒰 W).tendsto s hs,
      fun _ hℓ => (P.wordLim_ultralimit (P.model.under_prime hℓ) 𝒰 W).tendsto s hs⟩⟩
theorem jointLaw_apply_word (W : CopyWord) {x x' : LeveledPartitionParty Name} (hx : x.Plus) (hx' : x'.Plus) :
    Fil.law2 (P.F (W.ap x)) (P.F (W.ap x')) = W.law (Fil.law2 (P.F x) (P.F x')) := by
  obtain ⟨I, hI⟩ := hx
  obtain ⟨I', hI'⟩ := hx'
  rw [W.ap_eq_sum_univ, W.ap_eq_sum_univ, CopyWord.law]
  exact P.jointLaw_sum₂ (I := I ∪ I') (hI.mono_set Finset.subset_union_left) (hI'.mono_set Finset.subset_union_right)
    (c := fun c : W.s => c.1) Subtype.val_injective (w := fun c : W.s => W.w c) (fun c => W.pos c c.2) Finset.univ

variable {W} in
private theorem exists_normal (hW : CopyWord.Fine W) {x x' : LeveledPartitionParty Name} (hx : x.Plus) (hx' : x'.Plus) :
    ∃ p q r : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + r ^ 2 ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂Fil.law2 (P.F ((W i).ap x)) (P.F ((W i).ap x'))) atTop
          (𝓝 (∫ z, f z ∂normalPair p q r)) := by
  have h2 : MemLp id 2 (Fil.law2 (P.F x) (P.F x')) := memLp_prod_iff.2 ⟨Fil.memLp_fst _ _, Fil.memLp_snd _ _⟩
  have h0 : ∫ z, z ∂Fil.law2 (P.F x) (P.F x') = 0 := by
    rw [← Prod.mk_zero_zero, ← (P.rep.mean_eq isLeveledPartitionPartyClass_plus P.model hx).1]
    nth_rw 2 [(P.rep.mean_eq isLeveledPartitionPartyClass_plus P.model hx).1]
    rw [← (P.rep.mean_eq isLeveledPartitionPartyClass_plus P.model hx').1, Fil.mean_eq_fst _ (P.F x'), Fil.mean_eq_snd (P.F x),
      ← integral_pair (Fil.integrable_fst _ _) (Fil.integrable_snd _ _)]
  obtain ⟨p, q, r, hp, hq, hr, lim⟩ := hW.lindeberg _ h2 h0
  refine ⟨p, q, r, ?_, fun f C hf bound => ?_⟩
  · have sq₁ := (Fil.memLp_fst (P.F x) (P.F x')).integrable_sq
    have sq₂ := (Fil.memLp_snd (P.F x) (P.F x')).integrable_sq
    have mixed := (Fil.integrable_fst_mul_snd (P.F x) (P.F x')).const_mul 2
    have expand : ∀ z : ℝ × ℝ, (z.1 - z.2) ^ 2 = z.1 ^ 2 - 2 * (z.1 * z.2) + z.2 ^ 2 := fun z => by ring
    have left : Integrable (fun z : ℝ × ℝ => z.1 ^ 2 - 2 * (z.1 * z.2)) _ := sq₁.sub mixed
    rw [Fil.dist_sq]
    simp only [expand]
    rw [integral_add left sq₂, integral_sub sq₁ mixed, integral_const_mul, ← hp, ← hq, ← hr]
    ring
  · simpa only [P.jointLaw_apply_word _ hx hx', integral_normalPair p q r hf] using lim f C hf bound

variable {P W 𝒰} {J : SysFun Name} {Δ : ℕ → SysFun Name} (hl : P.IsWordLim W 𝒰 J Δ)
  (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hW : CopyWord.Fine W)
include hl h𝒰 hW

private theorem IsWordLim.pair {x x' : LeveledPartitionParty Name} (hx : x.Plus) (hx' : x'.Plus) (ϑ : ℝ) :
    J (Sys.pair x x' ϑ) = ϑ + normalExcess (dist (P.F x) (P.F x')) ϑ := by
  obtain ⟨p, q, r, hd, lim⟩ := P.exists_normal hW hx hx'
  have bound : ∀ z : ℝ × ℝ, |max (z.1 - z.2 - ϑ) 0| ≤ (2 + |ϑ|) * (1 + ‖z‖) := fun z => by
    have h₁ := (le_abs_self z.1).trans (norm_fst_le z)
    have h₂ := (neg_le_abs z.2).trans (norm_snd_le z)
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    nlinarith [neg_le_abs ϑ, abs_nonneg ϑ, norm_nonneg z]
  have excess := ((lim _ _ (by fun_prop) bound).mono_left h𝒰).const_add ϑ
  rw [integral_excess_normalPair hd] at excess
  have valid : (Sys.pair x x' ϑ).Valid LeveledPartitionParty.Plus :=
    ⟨fun b => by cases b; exacts [hx, hx'], fun _ => ⟨true, fun _ => rfl⟩⟩
  refine tendsto_nhds_unique ((hl _ valid).1.congr fun i => ?_) excess
  rw [(W i).ap_pair]
  exact P.rep.pair_eq isLeveledPartitionPartyClass_plus P.model ((W i).plus_ap hx) ((W i).plus_ap hx') ϑ

theorem IsWordLim.isModel : IsModel LeveledPartitionParty.Plus J Δ :=
  have lim : WordLim 𝒰 W P.J J := ⟨fun s hs => (hl s hs).1⟩
  { laws := lim.laws P.model.laws
    towers := lim.towers P.model.towers fun ℓ hℓ => ⟨fun s hs => (hl s hs).2 ℓ hℓ⟩
    unit := fun _ k q hq hs hs' => lim.eq hs' hs fun i =>
      P.model.unit _ k q hq ((W i).valid_ap hs) ((W i).valid_ap hs')
    scale := fun s _ hξ hs => lim.scale P.model s hξ hs
    convex := fun s hs => lim.convex P.model s hs
    pair := fun _ _ _ ϑ hx hx' hc => by
      rw [← P.rep.dist_chain isLeveledPartitionPartyClass_plus P.model hx hx' hc]
      exact hl.pair h𝒰 hW hx hx' ϑ }
variable {M : FiniteLengthSystem.{0} ℚ} {F : LeveledPartitionParty Name → M.F} (r : Rep LeveledPartitionParty.Plus J M F)
include r

private theorem IsWordLim.tendsto_word {ι : Type} [Fintype ι] (w : FW ℚ ({x : LeveledPartitionParty Name // x.Plus} × ℝ) ι) :
    Tendsto (fun i => FiniteLengthSystem.lg (M := P.M) (w.eval (leveledPartitionPartyStepAtom LeveledPartitionParty.Plus fun x => P.F ((W i).ap x)))) 𝒰
      (𝓝 (FiniteLengthSystem.lg (M := M) (w.eval (leveledPartitionPartyStepAtom LeveledPartitionParty.Plus F)))) := by
  refine r.tendsto_word isLeveledPartitionPartyClass_plus (hl.isModel h𝒰 hW) _ LeveledPartitionParty.Plus (fun _ h => h) isLeveledPartitionPartyClass_plus.zero
    (fun _ => P.M) (fun _ => P.rep.mass) _ (fun i => by rw [(W i).ap_zero, P.rep.zero]) (fun s hs => ?_) w
  refine (hl s hs).1.congr fun i => ?_
  rw [← P.rep.deg _ ((W i).valid_ap hs), joinDeg_eq, joinDeg_eq]
  rfl

private theorem IsWordLim.jointLaw_eq_normalPair {x x' : LeveledPartitionParty Name} (hx : x.Plus) (hx' : x'.Plus) :
    ∃ p q s : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + s ^ 2 ∧ Fil.law2 (F x) (F x') = normalPair p q s := by
  obtain ⟨p, q, s, hd, lim⟩ := P.exists_normal hW hx hx'
  refine ⟨p, q, s, hd, measure_eq_of_tendsto_quadrant (l := 𝒰)
    (fun i => Fil.law2 (P.F ((W i).ap x)) (P.F ((W i).ap x'))) (fun a b => ?_) fun f hf bound => ?_⟩
  · simp only [Fil.jointLaw_Ici_prod_Ici]
    have word := hl.tendsto_word h𝒰 hW r ((FW.gen (⟨x, hx⟩, a)).inf (.gen (⟨x', hx'⟩, b)))
    simp only [FW.eval, leveledPartitionPartyStepAtom] at word
    exact word
  · have grow : ∀ z : ℝ × ℝ, |f z| ≤ 1 * (1 + ‖z‖) := fun z => by linarith [bound z, norm_nonneg z]
    exact (lim f 1 hf grow).mono_left h𝒰

theorem IsWordLim.dist_eq {x x' : LeveledPartitionParty Name} (hx : x.Plus) (hx' : x'.Plus) :
    dist (F x) (F x') = dist (P.F x) (P.F x') := by
  obtain ⟨p, q, s, hd, law⟩ := hl.jointLaw_eq_normalPair h𝒰 hW r hx hx'
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, hd, Fil.dist_sq, law, integral_sub_sq_normalPair]
theorem IsWordLim.normal (x x' : LeveledPartitionParty Name) (hx : x.Plus) (hx' : x'.Plus) : ∃ p q r, ∀ a b,
    FiniteLengthSystem.lg (M := M) ((F x).step a ⊓ (F x').step b) = normalCorner p q r a b := by
  obtain ⟨p, q, s, -, law⟩ := hl.jointLaw_eq_normalPair h𝒰 hW r hx hx'
  exact ⟨p, q, s, fun a b => by rw [← normalPair_quadrant, ← law, Fil.jointLaw_Ici_prod_Ici]; rfl⟩
theorem IsWordLim.prod : ProductLaw LeveledPartitionParty.Plus F := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, on⟩ := exists_formalWord_of_word hS
  obtain ⟨w', rfl, on'⟩ := exists_formalWord_of_word hT
  obtain ⟨v, hv⟩ := w.exists_tens w'
  have step : ∀ i {A : Finset Name} (x : LeveledPartitionParty Name) (a : ℝ), x.Plus → x.IsOn A →
      (P.F ((W i).ap x)).step a ∈ stepsOn LeveledPartitionParty.Plus P.F ((W i).names A) :=
    fun i _ x a hx hA => ⟨_, a, (W i).plus_ap hx, (W i).isOn_ap hA, rfl⟩
  have lim := hl.tendsto_word h𝒰 hW r v
  rw [hv M.toPP] at lim
  refine tendsto_nhds_unique (lim.congr fun i => ?_)
    ((hl.tendsto_word h𝒰 hW r w).mul (hl.tendsto_word h𝒰 hW r w'))
  rw [hv P.M.toPP]
  exact P.prod _ _ ((W i).disjoint_names_of_disjoint₂ hd) _ _ (on _ _ _ (step i)) (on' _ _ _ (step i))

private theorem IsWordLim.eq_box {y x x' : LeveledPartitionParty Name} (hy : y.Plus) (hx : x.Plus) (hx' : x'.Plus)
    (h : P.F y = P.F x ⊞₂ P.F x') : F y = F x ⊞₂ F x' := by
  have double : ∀ {z : LeveledPartitionParty Name}, z.Plus → dist (F y) ((2 : ℝ≥0) • F z) = dist (P.F y) ((2 : ℝ≥0) • P.F z) :=
    fun hz => by
      rw [← r.F_scale isLeveledPartitionPartyClass_plus (hl.isModel h𝒰 hW) hz two_ne_zero,
        ← P.rep.F_scale isLeveledPartitionPartyClass_plus P.model hz two_ne_zero]
      exact hl.dist_eq h𝒰 hW r hy (isLeveledPartitionPartyClass_plus.scale hz (by norm_num))
  refine eq_box_of_dist ?_ ?_
  · rw [double hx, h, dist_box_two_smul, hl.dist_eq h𝒰 hW r hx hx']
  · rw [double hx', h, box_comm, dist_box_two_smul, hl.dist_eq h𝒰 hW r hx hx', dist_comm]

theorem IsWordLim.add (I I' : Finset Name) (x x' : LeveledPartitionParty Name) (hx : x.IsOn I) (hx' : x'.IsOn I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' :=
  hl.eq_box h𝒰 hW r ⟨_, hx.add hx' hd⟩ ⟨I, hx⟩ ⟨I', hx'⟩ (P.add I I' x x' hx hx' hd)
theorem IsWordLim.lift (ϱ : ℝ≥0) (I : Finset Name) (x : LeveledPartitionParty Name) (hx : x.IsOn I) :
    F (x.lift ϱ I) = (ϱ • F (LeveledPartitionParty.F (fine I))) ⊞₂ F x := by
  rcases eq_or_ne ϱ 0 with rfl | ne
  · rw [NNReal.coe_zero, hx.lift_zero, HCone.zero_smul, zero_box]
  have top : (LeveledPartitionParty.F (fine I)).Plus := ⟨I, LeveledPartitionParty.isOn_F le_rfl⟩
  rw [← r.F_scale isLeveledPartitionPartyClass_plus (hl.isModel h𝒰 hW) top ne]
  refine hl.eq_box h𝒰 hW r ⟨I, hx.lift ϱ.2⟩ (isLeveledPartitionPartyClass_plus.scale top (by positivity)) ⟨I, hx⟩ ?_
  rw [P.rep.F_scale isLeveledPartitionPartyClass_plus P.model top ne, P.lift ϱ I x hx]
theorem IsWordLim.lift_dist (ϱ : ℝ≥0) (I : Finset Name) (x x' : LeveledPartitionParty Name) (hx : x.IsOn I) (hx' : x'.IsOn I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') :=
  (hl.dist_eq h𝒰 hW r ⟨I, hx.lift ϱ.2⟩ ⟨I, hx'.lift ϱ.2⟩).trans
    ((P.lift_dist ϱ I x x' hx hx').trans (hl.dist_eq h𝒰 hW r ⟨I, hx⟩ ⟨I, hx'⟩).symm)
end PModel

end AbcFoundations
