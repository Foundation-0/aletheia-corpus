module

public import AbcConjecture.Foundations.HadamardValuedLattices.RelativeLength.StrictForm

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.RelLength
universe u
open PP

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

section Ultra
variable {I : Type} (𝒰 : Ultrafilter I)

def ulim (a : I → ℝ≥0∞) : ℝ≥0∞ := (𝒰.map a).lim

theorem tendsto_ennreal_ultralimit (a : I → ℝ≥0∞) : Tendsto a 𝒰 (𝓝 (ulim 𝒰 a)) := (𝒰.map a).le_nhds_lim

theorem ennreal_ultralimit_const (c : ℝ≥0∞) : ulim 𝒰 (fun _ => c) = c :=
  tendsto_nhds_unique (tendsto_ennreal_ultralimit 𝒰 _) tendsto_const_nhds

theorem ennreal_ultralimit_add (a b : I → ℝ≥0∞) : ulim 𝒰 (fun i => a i + b i) = ulim 𝒰 a + ulim 𝒰 b :=
  tendsto_nhds_unique (tendsto_ennreal_ultralimit 𝒰 _) ((tendsto_ennreal_ultralimit 𝒰 a).add (tendsto_ennreal_ultralimit 𝒰 b))

variable (M : I → PreLen.{u} R)

def piRel {ι : Type} [Fintype ι] (X Y : (PP.pi fun i => (M i).toPP).Sub ι) : ℝ≥0∞ :=
  ulim 𝒰 fun i => (M i).rel (piComp X i) (piComp Y i)

theorem piRel_piSub (S T : ∀ i, (M i).toPP.Sub ι) :
    piRel 𝒰 M (piSub S) (piSub T) = ulim 𝒰 fun i => (M i).rel (S i) (T i) := by
  rw [piRel, piComp_piSub, piComp_piSub]

theorem isPreLen_pi : IsPreLen (PP.pi fun i => (M i).toPP) (piRel 𝒰 M) where
  rel_of_le {_ _ X Y} h := by
    obtain ⟨S, rfl⟩ := piSub_bijective.2 X
    obtain ⟨T, rfl⟩ := piSub_bijective.2 Y
    simp only [piRel_piSub, fun i => (M i).rel_of_le (piSub_le.1 h i), ennreal_ultralimit_const]
  rel_inf X Y := by
    obtain ⟨S, rfl⟩ := piSub_bijective.2 X
    obtain ⟨T, rfl⟩ := piSub_bijective.2 Y
    simp only [← piSub_inf, piRel_piSub, Pi.inf_apply, PreLen.rel_inf]
  rel_add {_ _ X Y Z} h h' := by
    obtain ⟨S, rfl⟩ := piSub_bijective.2 X
    obtain ⟨T, rfl⟩ := piSub_bijective.2 Y
    obtain ⟨U, rfl⟩ := piSub_bijective.2 Z
    simp only [piRel_piSub, fun i => (M i).rel_add (piSub_le.1 h i) (piSub_le.1 h' i), ennreal_ultralimit_add]
  rel_map t X Y := by
    obtain ⟨S, rfl⟩ := piSub_bijective.2 X
    obtain ⟨T, rfl⟩ := piSub_bijective.2 Y
    simp only [← piSub_map, ← piSub_comap, ← piSub_sup, piRel_piSub, Pi.sup_apply, PreLen.rel_map]

def preUltra : PreLen.{u} R := .of _ (piRel 𝒰 M) (isPreLen_pi 𝒰 M)
end Ultra

section Closure
variable {M : PP.{u} R} {Q : PreLen.{u} R} (φ : M.Hom Q.toPP)

theorem isPreLen_comap : IsPreLen M fun {ι} _ A B => Q.rel (φ.app ι A) (φ.app ι B) where
  rel_of_le h := Q.rel_of_le (φ.mono h)
  rel_inf A B := by rw [φ.app_inf, Q.rel_inf]
  rel_add h h' := Q.rel_add (φ.mono h) (φ.mono h')
  rel_map t A B := by rw [φ.app_sup, φ.app_map, φ.app_comap, Q.rel_map]

def IsLim (X : Q.toPP.Sub ι) : Prop := ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 X)

def limClass (ι : Type) : Set (Submodule R (ι → Q.W)) := {X | ∃ h : X ∈ Q.D ι, ∀ [Fintype ι], IsLim φ ⟨X, h⟩}

variable {φ} in
omit [Fintype ι] in
theorem mem_limClass [i : Fintype ι] {X : Q.toPP.Sub ι} : X.1 ∈ limClass φ ι ↔ IsLim φ X :=
  ⟨fun h => h.2, fun h => ⟨X.2, fun {j} => by cases Subsingleton.elim i j; exact h⟩⟩

theorem isLim_app (A : M.Sub ι) : IsLim φ (φ.app ι A) := ⟨fun _ => A, tendsto_const_nhds⟩

theorem isDefinableSystem_limClass : IsPositivePrimitiveSystem R Q.W (limClass φ) where
  bot_mem ι _ := (mem_limClass (X := ⊥)).2 (by simpa using isLim_app φ (⊥ : M.Sub ι))
  inf_mem := fun ⟨hX, h⟩ ⟨hY, h'⟩ => by
    obtain ⟨⟨A, hA⟩, B, hB⟩ := And.intro h h'
    exact (mem_limClass (X := ⟨_, hX⟩ ⊓ ⟨_, hY⟩)).2 ⟨fun n => A n ⊓ B n, by simpa using tendsto_inf hA hB⟩
  sup_mem := fun ⟨hX, h⟩ ⟨hY, h'⟩ => by
    obtain ⟨⟨A, hA⟩, B, hB⟩ := And.intro h h'
    exact (mem_limClass (X := ⟨_, hX⟩ ⊔ ⟨_, hY⟩)).2 ⟨fun n => A n ⊔ B n, by simpa using tendsto_sup hA hB⟩
  map_mem t _ := fun ⟨hX, h⟩ => by
    obtain ⟨A, hA⟩ := h
    exact (mem_limClass (X := Sub.map t ⟨_, hX⟩)).2
      ⟨fun n => (A n).map t, by simpa only [φ.app_map] using tendsto_map t hA⟩
  comap_mem t _ := fun ⟨hX, h⟩ => by
    obtain ⟨A, hA⟩ := h
    exact (mem_limClass (X := Sub.comap t ⟨_, hX⟩)).2
      ⟨fun n => (A n).comap t, by simpa only [φ.app_comap] using tendsto_comap t hA⟩

def imageClosureSystem : PP.{u} R := .of Q.W (limClass φ) (isDefinableSystem_limClass φ)

def limIncl : (imageClosureSystem φ).Hom Q.toPP where
  app _ _ :=
    { toFun X := ⟨X.1, X.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  app_map _ _ := rfl
  app_comap _ _ := rfl

def toLim : M.Hom (imageClosureSystem φ) where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, mem_limClass.2 (isLim_app φ A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.app_sup A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.app_inf A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.app_top (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.app_bot (ι := ι)) :) }
  app_map t A := Subtype.ext (congrArg Subtype.val (φ.app_map t A) :)
  app_comap t A := Subtype.ext (congrArg Subtype.val (φ.app_comap t A) :)

def limLen : PreLen.{u} R := .of (imageClosureSystem φ) _ (isPreLen_comap (limIncl φ))

theorem exists_near (X : (limLen φ).toPP.Sub ι) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ A, edist (φ.app ι A) ((limIncl φ).app ι X) < ε := by
  obtain ⟨A, hA⟩ := (mem_limClass (X := (limIncl φ).app ι X)).1 X.2
  exact ((EMetric.tendsto_nhds.1 hA ε hε).exists).elim fun n hn => ⟨A n, hn⟩

theorem cauchySeq_of_near {α : Type*} [UniformSpace α] {a b : ℕ → α} (hb : CauchySeq b)
    (h : Tendsto (fun n => (a n, b n)) atTop (uniformity α)) : CauchySeq a := by
  rw [cauchySeq_iff_tendsto, ← prod_atTop_atTop_eq] at hb ⊢
  exact ((h.comp tendsto_fst).uniformity_trans hb).uniformity_trans (h.comp tendsto_snd).uniformity_symm

theorem complete_limLen (h : ∀ ι [Fintype ι] (A : ℕ → M.Sub ι), CauchySeq (fun n => φ.app ι (A n)) →
    ∃ Y, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 Y)) : (limLen φ).Complete :=
  complete_of_lim fun ι _ X hX => by
    choose A hA using fun n : ℕ => exists_near φ (X n) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
    have near : Tendsto (fun n => (φ.app ι (A n), (limIncl φ).app ι (X n))) atTop (uniformity _) :=
      uniformity_basis_edist.tendsto_right_iff.2 fun ε hε =>
        (ENNReal.tendsto_inv_nat_nhds_zero.eventually_lt_const hε).mono fun n hn => (hA n).trans hn
    have hX' : CauchySeq fun n => (limIncl φ).app ι (X n) := cauchySeq_iff.2 (cauchySeq_iff.1 hX :)
    obtain ⟨Y, hY⟩ := h ι A (cauchySeq_of_near hX' near)
    exact ⟨⟨Y.1, mem_limClass.2 ⟨A, hY⟩⟩, tendsto_iff.2 (tendsto_iff.1 (hY.congr_uniformity near) :)⟩
end Closure

def diag (𝒰 : Ultrafilter ℕ) (M : PreLen.{u} R) : M.toPP.Hom (preUltra 𝒰 fun _ => M).toPP :=
  Hom.toPi fun _ => Hom.id M.toPP

theorem rel_diag (𝒰 : Ultrafilter ℕ) (M : PreLen.{u} R) (A B : M.toPP.Sub ι) :
    (preUltra 𝒰 fun _ => M).rel ((diag 𝒰 M).app ι A) ((diag 𝒰 M).app ι B) = M.rel A B :=
  (piRel_piSub 𝒰 (fun _ => M) _ _).trans (ennreal_ultralimit_const 𝒰 _)

theorem tendsto_diag_app {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {M : PreLen.{u} R}
    {A : ℕ → M.toPP.Sub ι} (hA : CauchySeq A) :
    Tendsto (β := (preUltra 𝒰 fun _ => M).toPP.Sub ι) (fun n => (diag 𝒰 M).app ι (A n)) atTop
      (𝓝 (piSub A)) := by
  refine tendsto_iff.2 (ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_)
  obtain ⟨k, hk⟩ := EMetric.cauchySeq_iff.1 hA ε hε
  refine (eventually_ge_atTop k).mono fun n hn => ?_
  refine ((congrArg₂ (· + ·) (piRel_piSub 𝒰 (fun _ => M) _ _) (piRel_piSub 𝒰 (fun _ => M) _ _)).trans
    (ennreal_ultralimit_add 𝒰 _ _).symm).trans_le (le_of_tendsto (tendsto_ennreal_ultralimit 𝒰 _) ?_)
  exact ((eventually_ge_atTop k).mono fun m hm => (hk n hn m hm).le).filter_mono h𝒰

theorem exists_completion (M : PreLen.{u} R) : ∃ (N : Len.{u} R) (φ : M.toPP.Hom N.toPP),
    (∀ ι [Fintype ι] (B : N.toPP.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) ∧
      ∀ ι [Fintype ι] (A B : M.toPP.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  let δ := diag (hyperfilter ℕ) M
  obtain ⟨N, φ, hs, hr⟩ := exists_len (limLen δ) <| complete_limLen δ fun ι _ A hA =>
    ⟨_, tendsto_diag_app Nat.hyperfilter_le_atTop (by simpa only [cauchySeq_iff, δ, rel_diag] using hA)⟩
  refine ⟨N, φ.comp (toLim δ), fun ι _ B ε hε => ?_, fun ι _ A B => (hr ι _ _).trans (rel_diag _ M A B)⟩
  obtain ⟨X, rfl⟩ := hs ι B
  obtain ⟨A, hA⟩ := exists_near δ X hε
  exact ⟨A, (congrArg₂ (· + ·) (hr ι _ _) (hr ι _ _)).trans_lt hA⟩

end AbcFoundations.RelLength
