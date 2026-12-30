module

public import AbcConjecture.Foundations.HarderNarasimhan.IntegerLabelInvariance
import AbcConjecture.Foundations.HadamardValuedLattices.Subquotients.Powers
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Calculus
import AbcConjecture.Foundations.HarderNarasimhan.SmallQuotient.Distances

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] {M N : FiniteLengthSystem.{0} K}

structure Lax (M N : FiniteLengthSystem.{0} K) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι →o N.Sub ι
  app_sup : ∀ {ι} [Fintype ι] (A B : M.Sub ι), app ι (A ⊔ B) = app ι A ⊔ app ι B
  app_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : M.Sub ι), app κ (A.map t) = (app ι A).map t
  lip : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, B ≤ A → FiniteLengthSystem.lg (app ι A) - FiniteLengthSystem.lg (app ι B) ≤ FiniteLengthSystem.lg A - FiniteLengthSystem.lg B
  app_bot : ∀ ι [Fintype ι], app ι ⊥ = ⊥
theorem Lax.app_comap_le (π : Lax M N) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (B : M.Sub κ) :
    π.app ι (B.comap t) ≤ (π.app κ B).comap t :=
  PP.Sub.map_le_iff.1 ((π.app_map t _).ge.trans ((π.app κ).mono (PP.Sub.map_comap_le t B)))
private theorem Lax.app_iSup (π : Lax M N) {ι J : Type} [Fintype ι] [Fintype J] (A : J → M.Sub ι) :
    π.app ι (⨆ j, A j) = ⨆ j, π.app ι (A j) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact Finset.apply_sup_eq_sup_comp (π.app ι) π.app_sup (π.app_bot ι)
private theorem Lax.app_directSum_le (π : Lax M N) {J : Type} [Fintype J] {A : J → M.Sub Unit} {A' : J → N.Sub Unit}
    (h : ∀ j, π.app Unit (A j) ≤ A' j) : π.app J (directSumSub A) ≤ directSumSub A' :=
  le_iInf fun j => ((π.app J).mono (iInf_le _ j)).trans ((π.app_comap_le _ _).trans (PP.Sub.comap_mono _ (h j)))
private theorem Lax.app_hFam_le (π : Lax M N) {k : ℕ} {D : Data M k} {D' : Data N k} (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) (e e' : ℕ) :
    π.app _ (D.hFam e e') ≤ D'.hFam e e' := by
  have gam : ∀ e, π.app _ (D.Gam e) ≤ D'.Gam e := fun e => le_iInf fun v => by
    refine ((π.app _).mono (iInf_le _ v)).trans ((π.app_map _ _).trans_le ?_)
    rw [hg, hR]
    exact PP.Sub.map_mono _ (π.app_directSum_le fun j => hz v _)
  have gamJ : ∀ e e', π.app _ (D.GeneratedSections e e') ≤ D'.GeneratedSections e e' := fun e e' =>
    (π.app_iSup _).trans_le (iSup_mono fun i => (π.app_map _ _).trans_le (PP.Sub.map_mono _ (gam e)))
  have hRR : D'.RR = D.RR := by rw [Data.RR, Data.RR, hR]
  have hl : D'.linearFormProduct = D.linearFormProduct := by rw [Data.linearFormProduct, Data.linearFormProduct, hg, hR]
  rw [Data.hFam, Data.hFam, hRR, hl]
  exact (π.app_comap_le _ _).trans (PP.Sub.comap_mono _ (gamJ _ _))
private theorem exists_range [Infinite K] {k : ℕ} (D : Data M k) {R : Fin k → ℕ} (hR : ∀ v, D.R v ≤ R v) :
    ∃ D' : Data M k, D'.g = D.g ∧ D'.z = D.z ∧ D'.R = R ∧ ∀ p, D'.hn.fib p = D.hn.fib p := by
  refine ⟨{ D with R := R, int := fun v => (D.int v).mono (hR v) }, rfl, rfl, rfl, fun p => ?_⟩
  simpa using hnCurve_fiber_congr D { D with R := R, int := fun v => (D.int v).mono (hR v) } (Function.Embedding.refl _) 0
    (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => by simp) (fun w hw => absurd ⟨w, rfl⟩ hw) p 1 one_ne_zero
theorem Lax.hn_le [Infinite K] (π : Lax M N) {k : ℕ} (D : Data M k) (D' : Data N k) (hg : D'.g = D.g)
    (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    π.app Unit ((D.hn.fib p).step a) ≤ (D'.hn.fib p).step a := by
  obtain ⟨E, Eg, Ez, ER, Efib⟩ := exists_range D (R := D.R ⊔ D'.R) fun v => le_sup_left
  obtain ⟨E', Eg', Ez', ER', Efib'⟩ := exists_range D' (R := D.R ⊔ D'.R) fun v => le_sup_right
  have hR : E'.R = E.R := ER'.trans ER.symm
  have idx : E'.idx a = E.idx a := by rw [Data.idx, Data.idx, Data.RR, Data.RR, hR]
  rw [← Efib, ← Efib', Data.hnCurve_fiber_step, Data.hnCurve_fiber_step, idx, Data.labelWordSubbundle_fib _ _ hp, Data.labelWordSubbundle_fib _ _ hp, π.app_map]
  exact PP.Sub.map_mono _ (π.app_hFam_le (by rw [Eg, Eg', hg]) hR (by rwa [Ez, Ez']) _ _)

abbrev sq (A B : M.Sub Unit) (h : B ≤ A) : FiniteLengthSystem.{0} K := M.toLen.sq A B h (FiniteLengthSystem.rel_ne_top _ _)
private theorem directSum_eq_pow (ι : Type) [Fintype ι] (A : M.Sub Unit) : (directSumSub fun _ : ι => A) = A.pow ι :=
  PP.Sub.ext fun x => (mem_directSumSub _ x).trans PP.Sub.mem_pow.symm
private theorem mem_liftSq_subquotientRestrict {A B : M.Sub Unit} (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι)
    (x : ι × Unit → M.W) : x ∈ PP.liftSq A B (FiniteLengthSystem.subquotientRestrict h ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ directSumSub fun _ => A) ⊔ directSumSub fun _ => B).1 := by
  rw [directSum_eq_pow, directSum_eq_pow, ← TateTwistSubquotients.above_subquotientRestrict (h := h), TateTwistSubquotients.mem_above]
  rfl
theorem exists_res (A B : M.Sub Unit) (h : B ≤ A) : ∃ r : ∀ (ι : Type) [Fintype ι], M.Sub ι →o (sq A B h).Sub ι,
    ∀ ι [Fintype ι] (S : M.Sub ι) (x : ι × Unit → M.W), x ∈ PP.liftSq A B (r ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ directSumSub fun _ => A) ⊔ directSumSub fun _ => B).1 :=
  ⟨FiniteLengthSystem.subquotientRestrict h, fun _ _ => mem_liftSq_subquotientRestrict h⟩
def res (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : M.Sub ι →o (sq A B h).Sub ι :=
  (exists_res A B h).choose ι
theorem res_eq (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : res A B h ι = FiniteLengthSystem.subquotientRestrict h ι :=
  OrderHom.ext _ _ (funext fun S => Len.lift_injective (PP.Sub.ext fun x =>
    ((exists_res A B h).choose_spec ι S x).trans (mem_liftSq_subquotientRestrict h S x).symm))
theorem length_res (A B : M.Sub Unit) (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι) : FiniteLengthSystem.lg (res A B h ι S) =
    FiniteLengthSystem.lg (M := M) (S ⊓ directSumSub fun _ => A) - FiniteLengthSystem.lg (M := M) (S ⊓ directSumSub fun _ => B) := by
  rw [res_eq, directSum_eq_pow, directSum_eq_pow]
  exact FiniteLengthSystem.length_subquotientRestrict h S
theorem res_surjective (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] :
    Function.Surjective (res A B h ι) := by
  rw [res_eq]
  exact FiniteLengthSystem.subquotientRestrict_surjective h
theorem isFil_res (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : IsFil fun a => res A B h Unit (x.step a) := by
  rw [res_eq]
  exact (FiniteLengthSystem.subquotientFiltration h x).isFil
def inducedFiltration₂ (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : (sq A B h).F := (isFil_res A B h x).fil
theorem inducedFiltration_eq (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : inducedFiltration₂ A B h x = FiniteLengthSystem.subquotientFiltration h x :=
  Fil.ext (funext fun a => congrArg (fun r => r (x.step a)) (res_eq A B h Unit))
theorem mean_inducedFiltration (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) :
    (inducedFiltration₂ A B h x).mean = ip (Fil.ind A) x - ip (Fil.ind B) x := by
  have : Fact (B ≤ A) := ⟨h⟩
  rw [inducedFiltration_eq, ← Fil.mean_res]
  exact (congrArg Fil.mean (TateTwistSubquotients.subquotientFiltration_eq x)).trans (Fil.mean_mapVal _ _ _ _)
theorem dist_inducedFiltration_le (A B : M.Sub Unit) (h : B ≤ A) (x y : M.F) :
    dist (inducedFiltration₂ A B h x) (inducedFiltration₂ A B h y) ≤ dist x y := by
  rw [inducedFiltration_eq, inducedFiltration_eq]
  exact ((FiniteLengthSystem.subquotientFiltration_lip h).dist_le_mul x y).trans_eq (by simp)
theorem exists_lax_quot (B : M.Sub Unit) :
    ∃ π : Lax M (sq ⊤ B le_top), ∀ ι [Fintype ι], π.app ι = res ⊤ B le_top ι := by
  refine ⟨{
    app := FiniteLengthSystem.subquotientRestrict le_top
    app_sup S T := FiniteLengthSystem.subquotientRestrict_sup le_top (le_top.trans PP.Sub.pow_top.ge)
    app_map t S := FiniteLengthSystem.subquotientRestrict_map le_top t (le_top.trans PP.Sub.pow_top.ge)
    lip {ι} _ S T l := ?_
    app_bot := FiniteLengthSystem.subquotientRestrict_bot le_top }, fun ι _ => (res_eq ⊤ B le_top ι).symm⟩
  have mono : FiniteLengthSystem.lg (M := M) (T ⊓ B.pow ι) ≤ FiniteLengthSystem.lg (M := M) (S ⊓ B.pow ι) :=
    FiniteLengthSystem.length_strictMono.monotone (inf_le_inf_right _ l)
  refine (congrArg₂ (· - ·) (FiniteLengthSystem.length_subquotientRestrict le_top S) (FiniteLengthSystem.length_subquotientRestrict le_top T)).trans_le ?_
  rw [PP.Sub.pow_top, inf_top_eq, inf_top_eq]
  linarith
theorem exists_lax_incl (A : M.Sub Unit) : ∃ π : Lax (sq A ⊥ bot_le) M,
    ∀ ι [Fintype ι] (S : M.Sub ι), π.app ι (res A ⊥ bot_le ι S) = S ⊓ directSumSub fun _ => A := by
  have above : ∀ ι [Fintype ι] (S : M.Sub ι), TateTwistSubquotients.above (FiniteLengthSystem.subquotientRestrict (bot_le : ⊥ ≤ A) ι S) = S ⊓ A.pow ι :=
    fun ι _ S => by rw [TateTwistSubquotients.above_subquotientRestrict, PP.Sub.pow_bot, sup_bot_eq]
  have len : ∀ ι [Fintype ι] (T : (M.subquotientSystem ⊥ A bot_le).Sub ι), FiniteLengthSystem.lg (TateTwistSubquotients.above T) = FiniteLengthSystem.lg T := fun ι _ T => by
    obtain ⟨S, rfl⟩ := FiniteLengthSystem.subquotientRestrict_surjective bot_le T
    rw [above, FiniteLengthSystem.length_subquotientRestrict, PP.Sub.pow_bot, inf_bot_eq, FiniteLengthSystem.length_bot₂, sub_zero]
  refine ⟨{
    app ι _ := ⟨TateTwistSubquotients.above (h := bot_le), fun _ _ => TateTwistSubquotients.above_le.2⟩
    app_sup := TateTwistSubquotients.above_sup
    app_map t S := (TateTwistSubquotients.above_map t S).trans (by rw [PP.Sub.pow_bot, sup_bot_eq]; rfl)
    lip {ι} _ S T _ := (congrArg₂ (· - ·) (len ι S) (len ι T)).le
    app_bot ι _ := ?_ }, fun ι _ S => ?_⟩
  · exact (congrArg TateTwistSubquotients.above (FiniteLengthSystem.subquotientRestrict_bot bot_le ι).symm).trans ((above ι ⊥).trans (bot_inf_eq _))
  · rw [res_eq, directSum_eq_pow]
    exact above ι S
private theorem dist_inducedFiltration (A B : M.Sub Unit) [h : Fact (B ≤ A)] (x y : M.F) :
    dist (inducedFiltration₂ A B h.out x) (inducedFiltration₂ A B h.out y) = dist (Fil.res B A x) (Fil.res B A y) := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [inducedFiltration_eq, inducedFiltration_eq, Fil.dist_sq (Fil.res B A x), ← FiniteLengthSystem.law2_subquotientFiltration h.out]
  exact Fil.dist_sq _ _
theorem dist_le_dist_inducedFiltration_add (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, FiniteLengthSystem.lg O ≤ δ →
    dist x y ≤ dist (inducedFiltration₂ ⊤ O le_top x) (inducedFiltration₂ ⊤ O le_top y) + ε := by
  obtain ⟨δ, hδ, h⟩ := SmallQuotient.dist_le_res x y hε
  exact ⟨δ, hδ, fun O hO => (h O hO).trans_eq (by rw [← dist_inducedFiltration])⟩
theorem inducedFiltration_smul (A B : M.Sub Unit) (h : B ≤ A) (c : ℝ≥0) (x : M.F) : inducedFiltration₂ A B h (c • x) = c • inducedFiltration₂ A B h x := by
  rw [inducedFiltration_eq, inducedFiltration_eq]
  refine Fil.ext (funext fun a => ?_)
  change FiniteLengthSystem.subquotientRestrict h Unit ((c • x).step a) = (c • FiniteLengthSystem.subquotientFiltration h x).step a
  simp only [Fil.smul_def, Fil.scale_step, Fil.const_step, apply_ite (FiniteLengthSystem.subquotientRestrict h Unit), FiniteLengthSystem.subquotientRestrict_top,
    FiniteLengthSystem.subquotientRestrict_bot, FiniteLengthSystem.subquotientFiltration_step]
theorem dist_inducedFiltration_box_le (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, FiniteLengthSystem.lg O ≤ δ →
    dist (inducedFiltration₂ ⊤ O le_top (x ⊞₂ y)) (inducedFiltration₂ ⊤ O le_top x ⊞₂ inducedFiltration₂ ⊤ O le_top y) ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := dist_le_dist_inducedFiltration_add x y (ε := ε ^ 2 / (2 * dist x y + 1)) (by positivity)
  refine ⟨δ, hδ, fun O hO => (abs_le_of_sq_le_sq' ?_ hε.le).2⟩
  refine (SmallQuotient.dist_map_box_sq_le (dist_inducedFiltration_le ⊤ O le_top) (inducedFiltration_smul ⊤ O le_top) x y).trans ?_
  have near := h O hO
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)] at near
  have short := sub_nonneg.2 (dist_inducedFiltration_le ⊤ O le_top x y)
  nlinarith [mul_nonneg short short]

def UniformlySquareIntegrableFamily {I : Type} (𝒰 : Ultrafilter I) {M : I → FiniteLengthSystem.{0} K} (x : ∀ i, (M i).F) : Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).clip A) ≤ ε
def IsLim {I : Type} {𝒰 : Ultrafilter I} {M : I → FiniteLengthSystem.{0} K} {N : FiniteLengthSystem.{0} K} (U : FiniteLengthSystem.IsUltra 𝒰 M N)
    (x : ∀ i, (M i).F) (y : N.F) : Prop :=
  ∀ A : ℝ → (PP.pi fun i => (M i).toPP).Sub Unit,
    (∀ b w, w ∈ (A b).1 ↔ ∀ i, (fun k => w k i) ∈ ((x i).step b).1) →
    ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.hom.app Unit (A b)
end HarderNarasimhan
end AbcFoundations
