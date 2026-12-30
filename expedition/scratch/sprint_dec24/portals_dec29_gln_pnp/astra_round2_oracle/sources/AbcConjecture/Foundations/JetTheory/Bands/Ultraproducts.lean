module

public import AbcConjecture.Foundations.JetTheory.Bands.ExchangeableSequences
public import AbcConjecture.Foundations.JetTheory.Bands.FinitaryGroup
import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationUltralimit.UniformTails
import AbcConjecture.Foundations.Preliminaries.Filtrations.GradingInvariants
import AbcConjecture.Foundations.Preliminaries.Filtrations.AntitoneFamilies

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

variable {K : Type} [Field K] {G : Type} [Group G]
def Tight {I : Type} (𝒰 : Ultrafilter I) {N : I → FiniteLengthSystem.{0} K} (x : ∀ i, (N i).F) : Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).clip A) ≤ ε
structure UP {I : Type} (𝒰 : Ultrafilter I) (N : I → FiniteLengthSystem.{0} K) (Ω : FiniteLengthSystem.{0} K) where
  cls : ∀ (ι : Type) [Fintype ι], (∀ i, (N i).Sub ι) → Ω.Sub ι
  surj : ∀ ι [Fintype ι], Function.Surjective (cls ι)
  cls_inf : ∀ ι [Fintype ι] S T, cls ι (fun i => S i ⊓ T i) = cls ι S ⊓ cls ι T
  cls_sup : ∀ ι [Fintype ι] S T, cls ι (fun i => S i ⊔ T i) = cls ι S ⊔ cls ι T
  cls_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S, cls κ (fun i => (S i).map t) = (cls ι S).map t
  cls_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S,
    cls ι (fun i => (S i).comap t) = (cls κ S).comap t
  cls_top : ∀ ι [Fintype ι], cls ι (fun _ => ⊤) = ⊤
  length_cls : ∀ ι [Fintype ι] S, FiniteLengthSystem.lg (cls ι S) = ulim 𝒰 fun i => FiniteLengthSystem.lg (S i)
  lim : (∀ i, (N i).F) → Ω.F
  lim_step : ∀ x, Tight 𝒰 x → ∀ t, (lim x).step t = ⨅ s ∈ Set.Iio t, cls Unit fun i => (x i).step s
variable {I : Type} {𝒰 : Ultrafilter I} {N N' : I → FiniteLengthSystem.{0} K} {M Ω Ω' : FiniteLengthSystem.{0} K}
private theorem tight_smul {x : ∀ i, (N i).F} (t : ℝ≥0) (hx : Tight 𝒰 x) : Tight 𝒰 fun i => t • x i := by
  obtain rfl | ht := eq_or_ne t 0
  · exact FilUltralimit.HasUniformSquareTails.of_within (.of_forall fun i => by rw [HCone.zero_smul']; exact Fil.within_zero)
  · intro ε hε
    have pos : (0 : ℝ) < t := by positivity
    obtain ⟨A, hA⟩ := hx (ε / t) (by positivity)
    refine ⟨t * A, hA.mono fun i hi => ?_⟩
    rwa [Fil.smul_clip ht, HCone.dist_smul, ← le_div_iff₀' pos]
private theorem exists_extend {ι : Type} [Fintype ι] (s : Set I) (f : ∀ i ∈ s, (N i).Sub ι) :
    ∃ F : ∀ i, (N i).Sub ι, ∀ i (hi : i ∈ s), F i = f i hi := by
  classical exact ⟨fun i => if hi : i ∈ s then f i hi else ⊥, fun i hi => dite_eq_left hi⟩
theorem exists_UP (𝒰 : Ultrafilter I) (N : I → FiniteLengthSystem.{0} K) (h : ∀ i, (N i).mass = 1) :
    ∃ Ω, Nonempty (UP 𝒰 N Ω) := by
  obtain ⟨Ω, ⟨V⟩⟩ := FiniteLengthSystem.exists_ultra 𝒰 N 1 fun i => (h i).le
  exact ⟨Ω, ⟨{
    cls _ _ := V.cls
    surj _ _ := V.cls_surjective
    cls_inf _ _ := V.cls_inf
    cls_sup _ _ := V.cls_sup
    cls_map := V.cls_map
    cls_comap := V.cls_comap
    cls_top _ _ := V.cls_top
    length_cls _ _ := V.length_cls
    lim := V.lim
    lim_step _ hx := (V.toRkLat Unit).lim_step hx }⟩⟩
namespace UP
variable (U : UP 𝒰 N Ω) (h : ∀ i, (N i).mass = 1)
theorem cls_bot (ι : Type) [Fintype ι] : U.cls ι (fun _ => ⊥) = ⊥ :=
  RkLat.eq_bot_of_val (by simp only [FiniteLengthSystem.val_eq_length, U.length_cls, FiniteLengthSystem.length_bot₂, ultralimit_const, le_refl])
private theorem exists_piHom : ∃ φ : (PP.pi fun i => (N i).toPP).Hom Ω.toPP,
    ∀ ι [Fintype ι] S, φ.app ι (PP.piSub S) = U.cls ι S := by
  choose π hπ using fun i => PP.exists_projHom (N := fun i => (N i).toPP) i
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => U.cls ι fun i => (π i).app ι A, fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩,
    fun t A => ?_, fun t A => ?_⟩, fun ι _ S => congrArg _ (funext fun i => hπ i ι S)⟩
  · exact (congrArg _ (funext fun i => (π i).app_sup A B)).trans (U.cls_sup ι _ _)
  · exact (congrArg _ (funext fun i => (π i).app_inf A B)).trans (U.cls_inf ι _ _)
  · exact (congrArg _ (funext fun i => (π i).app_top)).trans (U.cls_top ι)
  · exact (congrArg _ (funext fun i => (π i).app_bot)).trans (U.cls_bot ι)
  · exact (congrArg _ (funext fun i => (π i).app_map t A)).trans (U.cls_map t _)
  · exact (congrArg _ (funext fun i => (π i).app_comap t A)).trans (U.cls_comap t _)
include h in
theorem exists_isUltra : ∃ V : FiniteLengthSystem.IsUltra 𝒰 N Ω, (∀ ι [Fintype ι] S, V.cls S = U.cls ι S) ∧
    ∀ x, Tight 𝒰 x → V.lim x = U.lim x := by
  obtain ⟨φ, hφ⟩ := U.exists_piHom
  let V : FiniteLengthSystem.IsUltra 𝒰 N Ω :=
    { hom := φ
      surj ι _ A := let ⟨S, hS⟩ := U.surj ι A; ⟨PP.piSub S, (hφ ι S).trans hS⟩
      length_app ι _ S A hA := by
        rw [show A = PP.piSub S from PP.Sub.ext fun x => (hA x).trans PP.mem_piSub.symm, hφ, U.length_cls]
      bdd := ⟨1, .of_forall fun i => (h i).le⟩ }
  refine ⟨V, hφ, fun x hx => Fil.ext (funext fun t => ?_)⟩
  rw [U.lim_step x hx, (V.toRkLat Unit).lim_step hx]
  exact biInf_congr fun s _ => hφ Unit _
include U h
theorem mass : Ω.mass = 1 := by
  obtain ⟨V, -⟩ := U.exists_isUltra h
  exact tendsto_nhds_unique V.tendsto_mass (tendsto_const_nhds.congr fun i => (h i).symm)
theorem tendsto_inner_ultralimit {x y} (hx : Tight 𝒰 x) (hy : Tight 𝒰 y) :
    Tendsto (fun i => ip (x i) (y i)) 𝒰 (𝓝 (ip (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, lim⟩ := U.exists_isUltra h
  rw [← lim x hx, ← lim y hy]
  exact (V.toRkLat Unit).tendsto_inner_lim hx hy
theorem tendsto_dist {x y} (hx : Tight 𝒰 x) (hy : Tight 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, lim⟩ := U.exists_isUltra h
  rw [← lim x hx, ← lim y hy]
  exact (V.toRkLat Unit).tendsto_dist hx hy
theorem tendsto_mean {x} (hx : Tight 𝒰 x) : Tendsto (fun i => (x i).mean) 𝒰 (𝓝 (U.lim x).mean) := by
  obtain ⟨V, -, lim⟩ := U.exists_isUltra h
  rw [← lim x hx]
  exact (V.toRkLat Unit).tendsto_mean hx
theorem lim_box {x y} (hx : Tight 𝒰 x) (hy : Tight 𝒰 y) : U.lim (fun i => x i ⊞₂ y i) = U.lim x ⊞₂ U.lim y := by
  obtain ⟨V, -, lim⟩ := U.exists_isUltra h
  obtain ⟨tight, e⟩ := (V.toRkLat Unit).lim_box hx hy
  rwa [← lim x hx, ← lim y hy, ← lim _ tight]
theorem lim_smul (t : ℝ≥0) {x} (hx : Tight 𝒰 x) : U.lim (fun i => t • x i) = t • U.lim x := by
  obtain ⟨V, -, lim⟩ := U.exists_isUltra h
  obtain ⟨tight, e⟩ := (V.toRkLat Unit).lim_smul hx (tendsto_const_nhds (x := t))
  rwa [← lim x hx, ← lim _ tight]
theorem lim_clip (A : ℝ≥0) {x} (hx : Tight 𝒰 x) : U.lim (fun i => (x i).clip A) = (U.lim x).clip A := by
  obtain ⟨V, -, lim⟩ := U.exists_isUltra h
  rw [← lim x hx, ← lim _ (FilUltralimit.HasUniformSquareTails.of_within (.of_forall fun i => Fil.within_clip_self (x i) A))]
  exact (V.toRkLat Unit).lim_clip hx A
private theorem lim_indMean {x : ℕ → ∀ i, (N i).F} (hx : ∀ n, Tight 𝒰 (x n)) (n : ℕ) :
    Tight 𝒰 (fun i => indMean (fun k => x k i) n) ∧
      U.lim (fun i => indMean (fun k => x k i) n) = indMean (fun k => U.lim (x k)) n := by
  induction n with
  | zero => exact ⟨hx 0, rfl⟩
  | succ n ih =>
    have ht : (1 / (n + 2) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩
    simp only [indMean, geo_eq_box _ _ ht]
    refine ⟨FilUltralimit.HasUniformSquareTails.box (tight_smul _ ih.1) (tight_smul _ (hx _)), ?_⟩
    rw [U.lim_box h (tight_smul _ ih.1) (tight_smul _ (hx _)), U.lim_smul h _ ih.1, U.lim_smul h _ (hx _), ih.2]
theorem lim_tailBarycenter {x : ℕ → ∀ i, (N i).F} (hx : Tight 𝒰 (x 0)) (he : ∀ i, IsExchangeableSeq fun n => x n i)
    (hl : ∀ n i, (x n i).law = (x 0 i).law) (he' : IsExchangeableSeq fun n => U.lim (x n)) :
    Tight 𝒰 (fun i => tb fun n => x n i) ∧ U.lim (fun i => tb fun n => x n i) = tb fun n => U.lim (x n) := by
  have mean := U.lim_indMean h fun n => Fil.UniformlySquareIntegrable.of_law hx (.of_forall (hl n))
  obtain ⟨V, -, -⟩ := U.exists_isUltra h
  obtain ⟨B, hB⟩ := (((V.toRkLat Unit).tendsto_nrm hx).pow 2).isBoundedUnder_le
  have rate : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I),
      dist (indMean (fun k => x k i) n) (tb fun k => x k i) ≤ √(B / (n + 1)) := fun n => by
    filter_upwards [eventually_map.1 hB] with i hi
    refine Real.le_sqrt_of_sq_le (((he i).dist_indMean n).trans ?_)
    gcongr
    linarith [(he i).dist_tailBarycenter_sq 0, sq_nonneg (nrm (tb fun k => x k i))]
  have small : Tendsto (fun n : ℕ => √(B / (n + 1))) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero, Real.sqrt_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul B).sqrt
  have tight : Tight 𝒰 fun i => tb fun n => x n i := Fil.UniformlySquareIntegrable.of_near fun ε hε => by
    obtain ⟨n, hn⟩ := (small.eventually (eventually_le_nhds hε)).exists
    exact ⟨_, (mean n).1, (rate n).mono fun i hi => (dist_comm _ _).trans_le (hi.trans hn)⟩
  refine ⟨tight, tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) he'.tendsto⟩
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) small
  rw [← (mean n).2]
  exact le_of_tendsto (U.tendsto_dist h (mean n).1 tight) (rate n)
theorem exists_act (Γ : I → Subgroup G) (hΓ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ Γ i) (b : ∀ i, Act (Γ i) (N i)) :
    ∃ a : Act G Ω, ∀ g ι [Fintype ι] (S T : ∀ i, (N i).Sub ι),
      (∀ᶠ i in (𝒰 : Filter I), ∃ hg : g ∈ Γ i, T i = ((b i).hom ⟨g, hg⟩).app ι (S i)) →
      U.cls ι T = (a.hom g).app ι (U.cls ι S) := by
  classical
  obtain ⟨V, cls, -⟩ := U.exists_isUltra h
  simp only [← cls]
  obtain ⟨B, hB⟩ := V.exists_act (G := fun i => Γ i) fun i => ⟨(b i).toAct, (b i).lg⟩
  have germ : ∀ {σ τ : ∀ i, Γ i}, (∀ᶠ i in (𝒰 : Filter I), σ i = τ i) →
      ∀ ι [Fintype ι] S, (B.hom σ).app ι S = (B.hom τ).app ι S := fun e ι _ S => by
    obtain ⟨S, rfl⟩ := V.cls_surjective S
    rw [hB, hB]
    exact V.cls_congr (e.mono fun i hi => by rw [hi])
  let π : G → ∀ i, Γ i := fun g i => if hg : g ∈ Γ i then ⟨g, hg⟩ else 1
  have hπ : ∀ g i (hg : g ∈ Γ i), π g i = ⟨g, hg⟩ := fun g i hg => dite_eq_left hg
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ S => ?_, fun g g' ι _ S => ?_⟩, fun g => B.lg (π g)⟩,
    fun g ι _ S T e => ?_⟩
  · exact (germ (.of_forall fun i => hπ 1 i (one_mem _)) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hΓ g, hΓ g'] with i h₁ h₂
    rw [Pi.mul_apply, hπ g i h₁, hπ g' i h₂, hπ _ i (mul_mem h₁ h₂)]
    rfl
  · refine (V.cls_congr ?_).trans (hB (π g) ι S).symm
    filter_upwards [e] with i ⟨hg, hi⟩
    rw [hi, hπ g i hg]
theorem exists_degen (s : Set I) (hs : s ∈ 𝒰) (d : ∀ i ∈ s, FiniteLengthSystem.Degen M (N i)) :
    ∃ D : FiniteLengthSystem.Degen M Ω, (∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι),
        (∀ i (hi : i ∈ s), T i = (d i hi).gr ι S) → D.gr ι S = U.cls ι T) ∧
      ∀ (x : M.F) (y : ∀ i, (N i).F), (∀ i (hi : i ∈ s), y i = (d i hi).fil x) →
        Tight 𝒰 y ∧ D.fil x = U.lim y := by
  obtain ⟨V, cls, -⟩ := U.exists_isUltra h
  have le : ∀ {ι} [Fintype ι] {S T : ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i ≤ T i) → V.cls S ≤ V.cls T := fun e =>
    inf_eq_left.1 ((V.cls_inf _ _).symm.trans (V.cls_congr (mem_of_superset hs fun i hi => inf_eq_left.2 (e i hi))))
  have eq : ∀ {ι} [Fintype ι] {S T : ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i = T i) → V.cls S = V.cls T := fun e =>
    V.cls_congr (mem_of_superset hs e)
  choose F hF using fun ι [Fintype ι] (A : M.Sub ι) => exists_extend s fun i hi => (d i hi).gr ι A
  let D : FiniteLengthSystem.Degen M Ω :=
    { gr ι _ := ⟨fun A => V.cls (F ι A), fun A B hAB => le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact ((d i hi).gr ι).mono hAB⟩
      lengthGr ι _ A := (V.length_cls _).trans ((ultralimit_congr (mem_of_superset hs fun i hi => by
        rw [Set.mem_ofPred_eq, hF _ _ i hi, (d i hi).lengthGr])).trans (ultralimit_const _))
      gr_top ι _ := (eq fun i hi => (hF _ _ i hi).trans ((d i hi).gr_top ι)).trans V.cls_top
      map_le t A := (V.cls_map t _).ge.trans (le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact (d i hi).map_le t A)
      le_comap t B := (le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact (d i hi).le_comap t B).trans (V.cls_comap t _).le
      gr_oplus A B := (eq fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi, hF _ _ i hi, (d i hi).gr_oplus]).trans (V.cls_oplus _ _) }
  have gr : ∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι), (∀ i (hi : i ∈ s), T i = (d i hi).gr ι S) →
      D.gr ι S = U.cls ι T := fun ι _ S T e => (eq fun i hi => (hF _ _ i hi).trans (e i hi).symm).trans (cls ι T)
  refine ⟨D, gr, fun x y e => ?_⟩
  have tight : Tight 𝒰 y := Fil.UniformlySquareIntegrable.of_const_law (μ := x.law) (mem_of_superset hs fun i hi => by
    rw [Set.mem_ofPred_eq, e i hi, degen_law])
  refine ⟨tight, Fil.ext (funext fun t => ?_)⟩
  rw [U.lim_step y tight, (D.fil x).left]
  exact biInf_congr fun r _ => gr Unit (x.step r) _ fun i hi => by rw [e i hi]; rfl
theorem exists_hom (s : Set I) (hs : s ∈ 𝒰) (φ : ∀ i ∈ s, M.toPP.Hom (N i).toPP)
    (hφ : ∀ i hi ι [Fintype ι] (S : M.Sub ι), FiniteLengthSystem.lg (M := N i) ((φ i hi).app ι S) = FiniteLengthSystem.lg S) :
    ∃ Φ : M.toPP.Hom Ω.toPP, ∀ ι [Fintype ι] (S : M.Sub ι), FiniteLengthSystem.lg (M := Ω) (Φ.app ι S) = FiniteLengthSystem.lg S ∧
      ∀ T : ∀ i, (N i).Sub ι, (∀ i (hi : i ∈ s), T i = (φ i hi).app ι S) → Φ.app ι S = U.cls ι T := by
  obtain ⟨V, cls, -⟩ := U.exists_isUltra h
  have eq : ∀ {ι} [Fintype ι] {S T : ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i = T i) → V.cls S = V.cls T := fun e =>
    V.cls_congr (mem_of_superset hs e)
  choose F hF using fun ι [Fintype ι] (A : M.Sub ι) => exists_extend (N := N) s fun i hi => (φ i hi).app ι A
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => V.cls (F ι A), fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_, fun t A => ?_⟩,
    fun ι _ S => ⟨?_, fun T e => (eq fun i hi => (hF _ _ i hi).trans (e i hi).symm).trans (cls ι T)⟩⟩
  · exact (eq fun i hi => by simp only [Pi.sup_apply, hF _ _ i hi, PP.Hom.app_sup]).trans (V.cls_sup _ _)
  · exact (eq fun i hi => by simp only [Pi.inf_apply, hF _ _ i hi, PP.Hom.app_inf]).trans (V.cls_inf _ _)
  · exact (eq fun i hi => (hF _ _ i hi).trans (φ i hi).app_top).trans V.cls_top
  · exact (eq fun i hi => (hF _ _ i hi).trans (φ i hi).app_bot).trans V.cls_bot
  · exact (eq fun i hi => by rw [hF _ _ i hi, hF _ _ i hi, (φ i hi).app_map]).trans (V.cls_map t _)
  · exact (eq fun i hi => by rw [hF _ _ i hi, hF _ _ i hi, (φ i hi).app_comap]).trans (V.cls_comap t _)
  · exact (V.length_cls _).trans ((ultralimit_congr (mem_of_superset hs fun i hi => by
      rw [Set.mem_ofPred_eq, hF _ _ i hi, hφ])).trans (ultralimit_const _))
private theorem fil_lim (U' : UP 𝒰 N' Ω') (d : ∀ i, FiniteLengthSystem.Degen (N i) (N' i)) (D : FiniteLengthSystem.Degen Ω Ω')
    (hD : ∀ ι [Fintype ι] S, D.gr ι (U.cls ι S) = U'.cls ι fun i => (d i).gr ι (S i)) {x} (hx : Tight 𝒰 x) :
    D.fil (U.lim x) = U'.lim fun i => (d i).fil (x i) := by
  obtain ⟨V, cls, lim⟩ := U.exists_isUltra h
  obtain ⟨V', cls', lim'⟩ := U'.exists_isUltra fun i => (degen_mass (d i)).trans (h i)
  rw [← lim x hx, ← lim' _ (Fil.UniformlySquareIntegrable.of_law hx (.of_forall fun i => degen_law (d i) (x i)))]
  exact V.fil_lim V' d (fun ι _ S => by rw [cls, cls', hD]) hx
theorem exists_degen₂ (U' : UP 𝒰 N' Ω') (d : ∀ i, FiniteLengthSystem.Degen (N i) (N' i)) :
    ∃ D : FiniteLengthSystem.Degen Ω Ω', (∀ ι [Fintype ι] S, D.gr ι (U.cls ι S) = U'.cls ι fun i => (d i).gr ι (S i)) ∧
      ∀ x, Tight 𝒰 x → D.fil (U.lim x) = U'.lim fun i => (d i).fil (x i) := by
  obtain ⟨V, cls, -⟩ := U.exists_isUltra h
  obtain ⟨V', cls', -⟩ := U'.exists_isUltra fun i => (degen_mass (d i)).trans (h i)
  obtain ⟨D, hD⟩ := V.exists_degen V' d
  simp only [cls, cls'] at hD
  exact ⟨D, hD, fun x hx => U.fil_lim h U' d D hD hx⟩
end UP
theorem Tight.box {x y : ∀ i, (N i).F} (_h : ∀ i, (N i).mass = 1) (hx : Tight 𝒰 x) (hy : Tight 𝒰 y) :
    Tight 𝒰 fun i => x i ⊞₂ y i := FilUltralimit.HasUniformSquareTails.box hx hy
theorem Tight.const (x : M.F) : Tight 𝒰 (N := fun _ => M) fun _ => x :=
  Fil.UniformlySquareIntegrable.of_const_law (.of_forall fun _ => rfl)
theorem Tight.of_law {x : ∀ i, (N i).F} {y : ∀ i, (N' i).F} (hx : Tight 𝒰 x) (h : ∀ i, (y i).law = (x i).law) :
    Tight 𝒰 y := Fil.UniformlySquareIntegrable.of_law hx (.of_forall h)

structure StageUltrapower (𝒰 : Ultrafilter I) (S T : Stage K G) extends Ext S T where
  U : UP 𝒰 (fun _ => S.src.M) T.src.M
  U' : UP 𝒰 (fun _ => S.tgt.M) T.tgt.M
  i_app : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A
  i'_app : ∀ ι [Fintype ι] A, i'.hom.app ι A = U'.cls ι fun _ => A
  act : ∀ g ι [Fintype ι] A, (T.src.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (S.src.a.hom g).app ι (A n)
  act' : ∀ g ι [Fintype ι] A, (T.tgt.a.hom g).app ι (U'.cls ι A) = U'.cls ι fun n => (S.tgt.a.hom g).app ι (A n)
  gr : ∀ ι [Fintype ι] A, T.d.gr ι (U.cls ι A) = U'.cls ι fun n => S.d.gr ι (A n)
private theorem fil_diag {O : Obj K G} {b : Act G Ω} (U : UP 𝒰 (fun _ => O.M) Ω) (i : EquivariantHom O.a b)
    (hi : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) (x) : i.fil x = U.lim fun _ => x := by
  refine Fil.ext (funext fun t => ?_)
  rw [U.lim_step _ (Tight.const x), (i.fil x).left]
  exact biInf_congr fun r _ => hi Unit _
private theorem exists_ultrapower_with_diagonal (𝒰 : Ultrafilter I) (O : Obj K G) :
    ∃ (P : Obj K G) (U : UP 𝒰 (fun _ => O.M) P.M) (i : EquivariantHom O.a P.a),
      (∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) ∧
      ∀ g ι [Fintype ι] A, (P.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (O.a.hom g).app ι (A n) := by
  have one : ∀ _ : I, O.M.mass = 1 := fun _ => O.one
  obtain ⟨Ω, ⟨U⟩⟩ := exists_UP 𝒰 (fun _ => O.M) one
  obtain ⟨a, ha⟩ := U.exists_act one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun _ => O.a.comp (Subgroup.subtype ⊤)
  have act : ∀ g ι [Fintype ι] A, (a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (O.a.hom g).app ι (A n) :=
    fun g ι _ A => (ha g ι A _ (.of_forall fun _ => ⟨trivial, rfl⟩)).symm
  obtain ⟨Φ, hΦ⟩ := U.exists_hom one Set.univ univ_mem (fun _ _ => PP.Hom.id _) fun _ _ _ _ _ => rfl
  have diag : ∀ ι [Fintype ι] A, Φ.app ι A = U.cls ι fun _ => A := fun ι _ A => (hΦ ι A).2 _ fun _ _ => rfl
  exact ⟨⟨Ω, a, U.mass one⟩, U, ⟨Φ, fun ι _ A => (hΦ ι A).1, fun g ι _ A => by rw [diag, diag, act]⟩, diag, act⟩
theorem exists_stageUltrapower (𝒰 : Ultrafilter I) (S : Stage K G) : ∃ T, Nonempty (StageUltrapower 𝒰 S T) := by
  obtain ⟨P, U, i, diag, act⟩ := exists_ultrapower_with_diagonal 𝒰 S.src
  obtain ⟨P', U', i', diag', act'⟩ := exists_ultrapower_with_diagonal 𝒰 S.tgt
  obtain ⟨D, gr, fil⟩ := U.exists_degen₂ (fun _ => S.src.one) U' fun _ => S.d.toDegen
  have equi : ∀ g ι [Fintype ι] A, D.gr ι ((P.a.hom g).app ι A) = (P'.a.hom g).app ι (D.gr ι A) := fun g ι _ A => by
    obtain ⟨A, rfl⟩ := U.surj ι A
    simp only [act, act', gr, S.d.equi]
  refine ⟨⟨P, P', ⟨D, equi⟩⟩, ⟨⟨⟨i, i', fun x => ?_⟩, U, U', diag, diag', act, act', gr⟩⟩⟩
  rw [fil_diag U i diag, fil_diag U' i' diag']
  exact fil _ (Tight.const x)
namespace StageUltrapower
variable {S T : Stage K G} (E : StageUltrapower 𝒰 S T)
theorem i_fil (x) : E.i.fil x = E.U.lim fun _ => x := fil_diag E.U E.i E.i_app x
theorem i'_fil (x) : E.i'.fil x = E.U'.lim fun _ => x := fil_diag E.U' E.i' E.i'_app x
theorem act_lim (g) {x} (hx : Tight 𝒰 x) : T.src.a.fil g (E.U.lim x) = E.U.lim fun n => S.src.a.fil g (x n) := by
  obtain ⟨V, cls, lim⟩ := E.U.exists_isUltra fun _ => S.src.one
  rw [← lim x hx, ← lim (fun n => S.src.a.fil g (x n)) (hx.of_law fun n => FiniteLengthSystem.law_mapFiltration _ _ (x n))]
  exact V.act_lim (b := ⟨T.src.a.toAct, T.src.a.lg⟩) (fun _ => S.src.a.lg g)
    (fun A => by rw [cls, cls]; exact E.act g Unit A) hx
theorem d_lim {x} (hx : Tight 𝒰 x) : T.d.fil (E.U.lim x) = E.U'.lim fun n => S.d.fil (x n) :=
  E.U.fil_lim (fun _ => S.src.one) E.U' (fun _ => S.d.toDegen) T.d.toDegen E.gr hx
end StageUltrapower

end AbcFoundations.JetTheory
