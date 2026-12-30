import GaussianModel.FormsAsCovers.FibrePowers.Shtuka.Factor
import GaussianModel.FormsAsCovers.FibrePowers.Comparison.Main
import GaussianModel.FormsAsCovers.FibrePowers.Cover.Factor

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Grand.Lower Filter Topology Finset FarHeightComposite
open Grand.Variety (late)

structure Factor.Legs (𝓕 : Factor) (M : Fin 2 → Sys 𝓕.F) : Prop where
  size (i) : ∃ s, 𝓕.H.Size (M i) s
  heights : ∃ h ∈ 𝓕.H, ∃ h' ∈ 𝓕.H, 𝓕.φ.Leg h (M 0) ∧ 𝓕.φ.Leg h' (M 1) ∧ Count.Sizes.Size {h'} (M 0) 0

namespace Factor.Legs
variable {𝓕 : Factor} {M : Fin 2 → Sys 𝓕.F} (h : 𝓕.Legs M)
include h

theorem size_le : ∀ᶠ C : ℕ in atTop, ∀ t ≥ (0 : ℝ), ∀ (s : Fin 2 → ℝ) (p : Fin 2 → ℕ), (∀ i, 0 < s i ∧ p i * s i = t) → 𝓕.H.Size (∏ i, 𝓕.φ.flow (s i) (M i) ^ p i) (C * t) := by
  choose b size using h.size
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (b 0 + b 1)] with C big t z s p e
  have x i := ((size i).flow 𝓕.stable.scales (e i).1).pow (p i)
  rw [Fin.prod_univ_two]
  exact ((x 0).mul (x 1)).mono (by simp only [← mul_assoc, (e _).2]; linear_combination t * big)

theorem gains : ∀ᶠ C : ℕ in atTop, ∀ t ≥ (1 : ℝ), ∃ (s : Fin 2 → ℝ) (p : Fin 2 → ℕ), (∀ i, 0 < s i ∧ p i * s i = t) ∧ 𝓕.H.Gains 2 C (∏ i, 𝓕.φ.flow (s i) (M i) ^ p i) t := by
  obtain ⟨a, m, b, m', l, l', zero⟩ := h.heights
  obtain ⟨⟨C, g⟩, C', g'⟩ := And.intro (l.gains 𝓕.stable.rich) (l'.gains 𝓕.stable.rich)
  obtain ⟨D, mul⟩ := Sizes.Gains.mul (k := 𝓕.k) 1 1 (C + C')
  filter_upwards [eventually_ge_atTop D] with D' big t t1
  obtain ⟨⟨s, s0, p, e, g⟩, s', s0', p', e', g'⟩ := And.intro (g t t1) (g' t t1)
  refine ⟨![s, s'], ![p, p'], Fin.forall_fin_two.2 ⟨⟨s0, e⟩, s0', e'⟩, ?_⟩
  rw [Fin.prod_univ_two]
  exact (mul 𝓕.H _ _ _ _ t 𝓕.stable.rich (singleton_subset_iff.2 m) (singleton_subset_iff.2 m') (g.mono subset_rfl le_self_add) (g'.mono subset_rfl le_add_self)
    ((((zero.flow (by simpa using l'.scales) s0).pow p).le (by positivity)).trans (by rw [mul_zero, mul_zero]; positivity))).mono subset_rfl big

end Factor.Legs

namespace Compositum
variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {φ : Powers.Flow k} {J : Type} [Fintype J] {𝓕 : J → Factor} {𝓚 : Compositum 𝓕 φ} {N : Fin 2 → Sys Ω}

variable (𝓚) in
omit [Fintype J] in
theorem sysMap_flow (j) {t : ℝ} (p : 0 < t) (X) : sysMap (𝓚.emb j) ((𝓕 j).φ.flow t X) = φ.flow t (sysMap (𝓚.emb j) X) := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  simp [𝓚.flow j p]

variable (h : ∀ j, ∃ M, (𝓕 j).Legs M ∧ ∀ i, sysMap (𝓚.emb j) (M i) = N i)
include h

theorem exists_shared : ∃ C : ℕ, ∀ t ≥ (1 : ℝ), ∃ E : J → ∀ j, Sys (𝓕 j).F, ∀ j, (𝓕 j).H.Gains 2 C (E j j) t ∧ ((∀ i, (N i).Over k k) → (sysMap (𝓚.emb j) (E j j)).Over k k) ∧
    ∀ l, (𝓕 l).H.Size (E j l) (C * t) ∧ sysMap (𝓚.emb l) (E j l) = sysMap (𝓚.emb j) (E j j) := by
  choose M legs same using h
  refine (eventually_all.2 fun j => (legs j).size_le.and (legs j).gains).exists.imp fun C h t t1 => ?_
  choose s p e g using fun j => (h j).2 t t1
  have eq j l : sysMap (𝓚.emb l) (∏ i, (𝓕 l).φ.flow (s j i) (M l i) ^ p j i) = ∏ i, φ.flow (s j i) (N i) ^ p j i := by
    simp only [map_prod, map_pow, 𝓚.sysMap_flow l (e j _).1, same]
  refine ⟨fun j l => ∏ i, (𝓕 l).φ.flow (s j i) (M l i) ^ p j i, fun j => ⟨g j, fun c => eq j j ▸ .prod fun i _ => .pow ?_ _,
    fun l => ⟨(h l).1 t (by positivity) _ _ (e j), (eq j l).trans (eq j j).symm⟩⟩⟩
  rw [← (N i).sys_source, Flow.flow_sys, Sys.over_sys, Emb.excess_hom_eq]
  exact ⟨φ.emb_mem (e j i).1 (c i).source, φ.emb_mem (e j i).1 (c i).kernel, (c i).pos⟩

theorem hasBase [DecidableEq J] (i : J) {d : ℕ} (sum : ∑ j ∈ univ.erase i, ((𝓕 j).d - 2 : ℝ) ≤ d) : 𝓚.HasBase i d := by
  obtain ⟨C, shared⟩ := exists_shared h
  refine ⟨fun _ => 2, Fintype.card J * C + C, sum, (eventually_ge_atTop 1).mono fun t t1 => ?_⟩
  obtain ⟨E, h⟩ := shared t t1
  refine ⟨fun j => E j j, ∏ j, E j i, fun j => ⟨((h j).2.2 j).1.mono (by gcongr; omega), (h j).1.mono subset_rfl le_add_self⟩,
    (Sizes.Size.prod fun j _ => ((h j).2.2 i).1).mono ?_, fun M m Λ l => by simp [𝓚.prod_apply, ((h _).2.2 i).2]⟩
  rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]; gcongr ?_ * _; exact mod_cast le_self_add

variable [Complete Ω] [Nonempty J] {R : ∀ j, (𝓕 j).Ruler} (𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R))

theorem dim_le_fibre (c : ∀ i, (N i).Over k k) : 𝓢.D ≤ ∑ j, ((𝓕 j).d - 2 : ℝ) := by
  obtain ⟨C, shared⟩ := exists_shared h
  have cov {X : Sys Ω} (x : X.Over k k) : Sys.Covers k 0 1 X := fun M m Λ l => by simp [mul_comm X, Sys.hull_mul_const 𝓢.rich m.source x l]
  refine dim_le 𝓢 (Classical.arbitrary J) (fun _ => 2) C ((eventually_ge_atTop 1).mono fun t t1 => ?_)
  obtain ⟨E, h⟩ := shared t t1
  exact ⟨fun j => E j j, 1, fun j => ⟨((h j).2.2 j).1, (h j).1⟩, Sizes.Size.one.mono (by positivity),
    by rw [map_one, 𝓚.prod_apply]; exact cov (.prod fun j _ => (h j).2.1 c), cov ((h _).2.1 c)⟩

theorem dim_le_total : 𝓢.D ≤ 2 + ∑ j, ((𝓕 j).d - 2 : ℝ) := by
  classical
  obtain ⟨⟨C, shared⟩, ⟨i⟩⟩ := And.intro (exists_shared h) ‹Nonempty J›
  have cov {X Y : Sys Ω} (e : X = Y) : Sys.Covers k 0 X Y := fun M m Λ l => by simp [e]
  refine (dim_le 𝓢 i (fun j => if j = i then 0 else 2) (#(univ.erase i) * C + C) ((eventually_ge_atTop 1).mono fun t t1 => ?_)).trans_eq ?_
  · obtain ⟨E, h⟩ := shared t t1
    refine ⟨fun j => if j = i then 1 else E j j, ∏ j ∈ univ.erase i, E j i, fun j => ?_, (Sizes.Size.prod fun j _ => ((h j).2.2 i).1).mono ?_, cov ?_, cov (by simp)⟩
    · dsimp only; split
      · exact ⟨Sizes.Size.one.mono (by positivity), .of_lt (𝓕 j).stable.rich .one (by positivity) (by simp)⟩
      · exact ⟨((h j).2.2 j).1.mono (by gcongr; omega), (h j).1.mono subset_rfl le_add_self⟩
    · rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]; gcongr ?_ * _; exact mod_cast le_self_add
    · rw [𝓚.prod_apply, ← prod_erase univ (a := i) (by simp), map_prod]
      exact prod_congr rfl fun j m => by simp only [ne_of_mem_erase m, ite_false, ((h j).2.2 i).2]
  · rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i), ← add_assoc]
    exact congrArg₂ _ (by simp) (sum_congr rfl fun j m => by simp [ne_of_mem_erase m])

end Compositum

theorem Factor.legs_of_neutral {𝓕 : Factor} {A : Fin 2 → 𝓕.F.Sub Unit} {a b} (m : a ∈ 𝓕.H) (m' : b ∈ 𝓕.H) (bdl : ∀ h ∈ 𝓕.H, ∀ i, Bdl (h.emb (A i)))
    (x : ¬Neutral (a.emb (A 0))) (y : ¬Neutral (b.emb (A 1))) (z : Neutral (b.emb (A 0))) : 𝓕.Legs (sys ⊤ <| A ·) := by
  have o : ∀ i, (sys ⊤ (A i)).Over 𝓕.k ⊤ := Fin.forall_fin_two.2
    ⟨over_top.2 fun e => x (a.neutral (e ▸ Class.top _)), over_top.2 fun e => y (b.neutral (e ▸ Class.top _))⟩
  have leg {h} i (m : h ∈ 𝓕.H) (x : ¬Neutral (h.emb (A i))) : 𝓕.φ.Leg h (sys ⊤ (A i)) :=
    ⟨𝓕.stable.scales h m, ⟨_, .of_ht (o i) (by simpa using bdl h m i)⟩, fun s => x s.ht_eq_zero⟩
  exact ⟨fun i => ⟨_, .of_ht (o i) (bdl · · i)⟩, a, m, b, m', leg 0 m x, leg 1 m' y, (Sizes.Size.of_ht (o 0) (by simpa using z.1)).mono (by simp [z.2])⟩

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

def _root_.Grand.Setting.SeesLegs (𝓖 : Setting L n) : Prop := ∃ H μ, Growth.IsSmall H ∧ second H ∈ 𝓖.sights ∧ first μ H ∈ 𝓖.sights

theorem _root_.Grand.Setting.SeesLegs.legs {𝓖 : Setting L n} {Z : L.Sub Unit} (h : 𝓖.SeesLegs) (z : legField L n Z) (b : Bdl Z) (not : ¬Neutral Z) :
    𝓖.factor.Legs (sys ⊤ <| ![Sht.leg₂ L n Z, Sht.leg₁ L n Z] ·) := by
  obtain ⟨H, μ, small, m, m'⟩ := h
  have pos : ¬Neutral (H.emb (Sht.leg₂ L _ Z)) := fun h => not ⟨b, (Degrees.ht_nonneg b).antisymm'
    (by simpa using (hasSize_zero.1 ((H.hasSize_leg₂ z small.excess_eq).1 (hasSize_zero.2 ⟨h.1, h.2.le⟩))).2)⟩
  have mem := (forall_heights (S := 𝓖.sights)).1 fun _ m => m
  exact Factor.legs_of_neutral (𝓕 := 𝓖.factor) (mem _ m) (mem _ m') (forall_heights.2 fun s _ => Fin.forall_fin_two.2 (bounded_emb_legs s z b).symm) pos
    (show ¬Neutral ((first μ H).emb (Sht.leg₁ L n Z)) by simpa [μ.map_leg₁ z])
    (show Neutral ((first μ H).emb (Sht.leg₂ L n Z)) by simpa [μ.map_leg₂ z] using H.neutral_leg₁ z)

open Cover in
theorem CoverField.Moderate.legs {F : CoverField L} (𝓜 : F.Moderate) (𝓣 : F.Two) {Z : F.lin.Sub Unit} (b : Bdl (F.incl Z)) (not : ¬Neutral (F.incl Z)) :
    (𝓜.sqFactor 𝓣).Legs (sys ⊤ <| ![F.leg₂ Z, F.leg₁ Z] ·) := by
  have mem := F.forall_sqSizes.1 fun _ m => m
  have x : Bdl (F.sight (F.leg₁ Z)) := F.sight_leg₁ Z ▸ ((to_stay _).ht_le_of_tendsto (.of_forall fun _ => ⟨b, le_rfl⟩) tendsto_const_nhds).1
  have y : ¬Neutral (F.sight (F.leg₁ Z)) := fun h => not ⟨b, by
    rw [sight_leg₁] at h; exact ((WeakExt.Keeps.le_ht (φ := (stay L).weak) (keeps_stay L) h.1).2.trans h.2.le).antisymm (Degrees.ht_nonneg b)⟩
  have z : Neutral (F.sight (F.leg₂ Z)) := F.sight_leg₂ Z ▸ F.neutral_frozen Z
  exact Factor.legs_of_neutral (𝓕 := 𝓜.sqFactor 𝓣) mem.2 mem.1 (F.forall_sqSizes.2 ⟨Fin.forall_fin_two.2 ⟨z.1, x⟩, Fin.forall_fin_two.2
    ⟨show Bdl (F.sight (F.swap (F.leg₂ Z))) by rwa [swap_leg₂], show Bdl (F.sight (F.swap (F.leg₁ Z))) by rw [swap_leg₁]; exact z.1⟩⟩)
    (show ¬Neutral (F.sight (F.swap (F.leg₂ Z))) by rwa [swap_leg₂]) y z

end FormsAsCovers.Powers
