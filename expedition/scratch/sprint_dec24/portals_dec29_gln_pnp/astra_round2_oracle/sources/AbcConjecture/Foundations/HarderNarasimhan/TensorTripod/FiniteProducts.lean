module

public import AbcConjecture.Foundations.HarderNarasimhan.TensorTripod.Tripod
public import AbcConjecture.Foundations.HarderNarasimhan.TensorTripod.CoinBernoulliSums
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.LengthPreservingMaps

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators Measure
noncomputable section
namespace AbcFoundations.JetTheory.TensorTripod
open HCone HarderNarasimhan PP FiniteLengthSystem
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

def tensEll (L : OnePoint K → FiberFiltration M) (c : ℝ≥0) (s : OnePoint K) : FiberFiltration (plane M) :=
  mapFiltration₂ (toPlane M) length_toPlane (L s) ⊞₂ c • ell M s

section One
variable (hM : M.mass = 1) {L : OnePoint K → FiberFiltration M} {c : ℝ≥0} {s s' : OnePoint K}
include hM
omit [IsAlgClosed K]

theorem par_ell (h : s ≠ s') (c : ℝ≥0) (x : FiberFiltration M) :
    Par (c • ell M s) (c • ell M s') (mapFiltration₂ (toPlane M) length_toPlane x) :=
  Par.smul_left (((opp_ell hM h).keeps_iff _).1 (keeps_ell hM s s' x)) c

theorem opp_tensEll (h : s ≠ s') (o : Fil.Opp (L s) (L s')) : Fil.Opp (tensEll L c s) (tensEll L c s') :=
  (opp_box (opp_smul (opp_ell hM h) c) ((mapFiltration_opp_iff _ _).2 o) (par_ell hM h c _) (par_ell hM h c _)).1

theorem keeps_tensEll (h : s ≠ s') (o : Fil.Opp (L s) (L s')) {y : FiberFiltration M} (k : Fil.Keeps (L s) (L s') y) :
    Fil.Keeps (tensEll L c s) (tensEll L c s') (mapFiltration₂ (toPlane M) length_toPlane y) :=
  ((opp_tensEll hM h o).keeps_iff _).2 <|
    (opp_box (opp_smul (opp_ell hM h) c) ((mapFiltration_opp_iff _ _).2 o) (par_ell hM h c _) (par_ell hM h c _)).2 _
      (par_ell hM h c y) ((((mapFiltration_opp_iff _ _).2 o).keeps_iff _).1 (mapFiltration_keeps _ _ o k))

theorem law_tensEll (hc : c ≠ 0) (s : OnePoint K) : (tensEll L c s).law = (L s).law ∗ coin (c * (1 / 2)) := by
  have prod := Fil.jointLaw_eq_prod (x := mapFiltration₂ (toPlane M) length_toPlane (L s)) (y := c • ell M s) fun a b =>
    length_inf_of_indep (indep_ell hM) ⟨_, rfl⟩ ⟨s, _, Fil.smul_step hc _ b⟩
  rw [tensEll, Fil.law_box, prod, mapFiltration₂, Fil.law_mapVal,
    law_smul_coin (x := ell M s) (law_half (L := Lat (plane M)) (mass_plane hM) (length_line hM s)) hc]
  rfl

theorem dist_tensEll (s : OnePoint K) : dist (mapFiltration₂ (toPlane M) length_toPlane (L s)) (tensEll L c s) = c * (1 / 2) := by
  rw [tensEll, dist_box_self, nrm_smul, ell, nrm_half (L := Lat (plane M)) (mass_plane hM) (length_line hM s)]
end One

omit [CharP K p] [IsAlgClosed K] in
theorem keptThree_iff {L : OnePoint K → FiberFiltration M} {y : FiberFiltration M} : KeptByThreeGradings L y ↔
    Fil.Keeps (L (rat p (0 : ZMod p))) (L (rat p (1 : ZMod p))) y ∧
      Fil.Keeps (L (rat p (0 : ZMod p))) (L (rat p .infty)) y ∧
        Fil.Keeps (L (rat p (1 : ZMod p))) (L (rat p .infty)) y := by
  rw [rat_zero, rat_one, rat_infty, KeptByThreeGradings]

omit [CharP K p] [IsAlgClosed K] in
theorem keptThree_of_keeps_imp {M' : FiniteLengthSystem.{0} K} {L : OnePoint K → FiberFiltration M} {L' : OnePoint K → FiberFiltration M'} {y : FiberFiltration M} {y' : FiberFiltration M'}
    (h : ∀ s s', s ≠ s' → Fil.Keeps (L (rat p s)) (L (rat p s')) y → Fil.Keeps (L' (rat p s)) (L' (rat p s')) y')
    (k : KeptByThreeGradings L y) : KeptByThreeGradings L' y' :=
  (keptThree_iff p).2 (((keptThree_iff p).1 k).imp (h _ _ (by simp)) (And.imp (h _ _ (by simp)) (h _ _ (by simp))))

theorem tripod_tensEll (hM : M.mass = 1) {L : OnePoint K → FiberFiltration M} (hL : Tripod p L) (i : ℕ) :
    Tripod p (tensEll L ((p : ℝ≥0) ^ i)⁻¹) where
  opp s s' h := opp_tensEll hM ((rat p).injective.ne h) (hL.opp s s' h)
  unstable₂ s := by
    have ne : ((p : ℝ≥0) ^ i)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
    refine (hInf_add p (nodes K) (fun v => mapFiltration₂ (toPlane M) length_toPlane (L v)) (fun v => ((p : ℝ≥0) ^ i)⁻¹ • ell M v)
      (rat p s) (indep_ell hM) (fun v _ a => .gen ⟨_, rfl⟩) fun v _ a => .gen ⟨v, _, Fil.smul_step ne _ a⟩).trans ?_
    rw [hInf_hom, hL.unstable₂ s, (tripod_smul p (tripod_ell p hM) i).unstable₂ s, tensEll]

omit [IsAlgClosed K] in
theorem length_hom_comp {N P : FiniteLengthSystem.{0} K} {φ : M.toPP.Hom N.toPP} (hφ : ∀ A, lg (M := N) (φ.app Unit A) = lg A)
    {ψ : N.toPP.Hom P.toPP} (hψ : ∀ A, lg (M := P) (ψ.app Unit A) = lg A) (A : M.Sub Unit) :
    lg (M := P) ((ψ.comp φ).app Unit A) = lg A := (hψ _).trans (hφ A)

omit [IsAlgClosed K] in
theorem mapFiltration_comp {N P : FiniteLengthSystem.{0} K} (φ : M.toPP.Hom N.toPP) (hφ) (ψ : N.toPP.Hom P.toPP) (hψ) (x : FiberFiltration M) :
    mapFiltration₂ (ψ.comp φ) (length_hom_comp hφ hψ) x = mapFiltration₂ ψ hψ (mapFiltration₂ φ hφ x) := Fil.ext rfl

structure Stage (L : OnePoint K → FiberFiltration M) (r : ℝ) (ν : Measure ℝ) where
  N : FiniteLengthSystem.{0} K
  mass : N.mass = 1
  φ : M.toPP.Hom N.toPP
  length_phi : ∀ A : M.Sub Unit, lg (M := N) (φ.app Unit A) = lg A
  T : OnePoint K → FiberFiltration N
  tripod : Tripod p T
  keeps : ∀ s s' y, s ≠ s' → Fil.Keeps (L (rat p s)) (L (rat p s')) y →
    Fil.Keeps (T (rat p s)) (T (rat p s')) (mapFiltration₂ φ length_phi y)
  dist_le : ∀ s, dist (T s) (mapFiltration₂ φ length_phi (L s)) ≤ r
  tail : ∀ s (A : ℝ≥0), ∃ y, Fil.Within y (A + r) ∧ dist (T s) y ≤ dist (L s) ((L s).clip A)
  law : ∀ s, (T s).law = (L s).law ∗ ν

variable {p} {L : OnePoint K → FiberFiltration M} {r r' : ℝ} {ν : Measure ℝ}

def Stage.zero (hM : M.mass = 1) (hL : Tripod p L) : Stage p L 0 (Measure.dirac 0) where
  N := M
  mass := hM
  φ := Hom.id _
  length_phi _ := rfl
  T := L
  tripod := hL
  keeps _ _ _ _ k := k
  dist_le s := (dist_self (L s)).le
  tail s A := ⟨_, (add_zero (A : ℝ)).symm ▸ Fil.within_clip_self (L s) A, le_rfl⟩
  law _ := (Measure.conv_dirac_zero _).symm

def Stage.succ [SFinite ν] (S : Stage p L r ν) (i : ℕ) (h : r + (((p : ℝ≥0) ^ i)⁻¹ : ℝ≥0) * (1 / 2) ≤ r') :
    Stage p L r' (ν ∗ coin ((((p : ℝ≥0) ^ i)⁻¹ : ℝ≥0) * (1 / 2))) where
  N := plane S.N
  mass := mass_plane S.mass
  φ := (toPlane S.N).comp S.φ
  length_phi := length_hom_comp S.length_phi length_toPlane
  T := tensEll S.T ((p : ℝ≥0) ^ i)⁻¹
  tripod := tripod_tensEll p S.mass S.tripod i
  keeps s s' y ne k := by
    rw [mapFiltration_comp S.φ S.length_phi _ length_toPlane]
    exact keeps_tensEll S.mass ((rat p).injective.ne ne) (S.tripod.opp s s' ne) (S.keeps s s' y ne k)
  dist_le s := by
    rw [mapFiltration_comp S.φ S.length_phi _ length_toPlane]
    refine (dist_triangle_left _ _ (mapFiltration₂ (toPlane S.N) length_toPlane (S.T s))).trans ?_
    have := (isometry_mapFiltration₂ (toPlane S.N) length_toPlane).dist_eq (S.T s) (mapFiltration₂ S.φ S.length_phi (L s))
    exact (add_le_add (dist_tensEll S.mass s).le (this.trans_le (S.dist_le s))).trans (by linarith)
  tail s A := by
    obtain ⟨y, hy, near⟩ := S.tail s A
    refine ⟨mapFiltration₂ (toPlane S.N) length_toPlane y ⊞₂ ((p : ℝ≥0) ^ i)⁻¹ • ell S.N s,
      (Within.box (Within.mapVal _ _ _ hy) ((within_half _).smul _)).mono (by linarith), (dist_box ..).trans ?_⟩
    rwa [dist_self, add_zero, (isometry_mapFiltration₂ _ _).dist_eq]
  law s := by
    rw [law_tensEll S.mass (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))), S.law,
      Measure.conv_assoc]

variable (p) in
def inversePrimePowWeight (i₀ n : ℕ) : ℝ := (((p : ℝ≥0) ^ (i₀ + n))⁻¹ : ℝ≥0)

theorem inversePrimePowWeight_pos (i₀ n : ℕ) : 0 < inversePrimePowWeight p i₀ n := by
  have := (Fact.out : p.Prime).pos
  unfold inversePrimePowWeight
  positivity

theorem two_mul_weights_succ_le (i₀ n : ℕ) : 2 * inversePrimePowWeight p i₀ (n + 1) ≤ inversePrimePowWeight p i₀ n := by
  have two : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have e : inversePrimePowWeight p i₀ n = p * inversePrimePowWeight p i₀ (n + 1) := by
    simp only [inversePrimePowWeight, ← add_assoc, pow_succ]
    push_cast
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right two (inversePrimePowWeight_pos _ _).le

theorem nonempty_stage (hM : M.mass = 1) (hL : Tripod p L) (i₀ n : ℕ) :
    Nonempty (Stage p L (inversePrimePowWeight p i₀ 0 - inversePrimePowWeight p i₀ n) (coins (inversePrimePowWeight p i₀) n)) := by
  induction n with
  | zero => rw [sub_self]; exact ⟨Stage.zero hM hL⟩
  | succ n ih =>
    refine ⟨ih.some.succ (i₀ + n) ?_⟩
    change _ + inversePrimePowWeight p i₀ n * _ ≤ _
    linarith [two_mul_weights_succ_le (p := p) i₀ n]
end AbcFoundations.JetTheory.TensorTripod
