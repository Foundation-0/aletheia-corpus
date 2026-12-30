module

public import AbcConjecture.Foundations.JetTheory.LiftCone.Basic

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ} {D : Digits W} {η l : ℝ} {G : UniformVariablePoint W j}

theorem Unif.digits_pair {n : ℕ} {L L' : NameSampleSpace → ZMod (p ^ n)} (h : Unif (pair L L')) :
    Unif fun ω (a : Fin 2 × Fin n) => (dig p a.2 ∘ ![L, L'] a.1) ω := by
  have bij : Function.Bijective fun (x : Fin 2 → ZMod (p ^ n)) (a : Fin 2 × Fin n) => dig p a.2 (x a.1) :=
    (Equiv.curry _ _ _).symm.bijective.comp (bijective_digits n).comp_left
  exact h.vec_two.comp (balanced_equiv (Equiv.ofBijective _ bij))
theorem LiftCone.lin_two {R : Type} [CommRing R] (a : Fin 2 → R) (E₁ E₂ : NameSampleSpace → R) :
    lin a ![E₁, E₂] = fun ω => a 0 * E₁ ω + a 1 * E₂ ω := by
  funext ω
  simp [lin]

namespace InvMember
open BandLaw LiftCone
variable [W.IsDense] {O : InvMember D η l G} (h : Par p η l) (hG : Good D η l j G)
  {ϱ ϱ' : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : UniformVariablePoint W (j + 1)}
include h hG
private theorem Lift.plane (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ' γ' q') (g : FinitaryGLZModPow p j) :
    InFrameCone G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ' : ℝ)) (q (fE (fr g 0)) ⊞₂ q' (fE (fr g 1))) ∧
    O.gr (q (fE (fr g 0)) ⊞₂ q' (fE (fr g 1))) =
      O.gr (ϱ • G.up (j + 1) (fE (fr g 0)) ⊞₂ ϱ' • G.up (j + 1) (fE (fr g 1))) ⊞₂
        (O.Z.F γ (reduceVecModP (fr g 0)) ⊞₂ O.Z.F γ' (reduceVecModP (fr g 1))) := by
  have mem : ∀ (c : ℝ≥0) i, c • G.up (j + 1) (fE (fr g i)) ∈ FrameConeClosure G g := fun c i => ((inFrameCone_up h hG g i).smul h hG c).mem
  refine ⟨(hq.inU h hG g 0).box h hG (hq'.inU h hG g 1), ?_⟩
  rw [O.gr_box h hG (hq.inU h hG g 0).mem (hq'.inU h hG g 1).mem, hq.gr_at h hG (reduceVecModP_fr_ne g 0),
    hq'.gr_at h hG (reduceVecModP_fr_ne g 1), O.gr_box h hG (mem ϱ 0) (mem ϱ' 1), O.gr_smul, O.gr_smul,
    O.prod_plane h hG (O.perp_F h hG g hq.prof (reduceVecModP_fr_ne g 0)) (O.perp_F h hG g hq'.prof (reduceVecModP_fr_ne g 1))]
private theorem Lift.shear (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ' γ' q') (hϱ : ϱ ≤ ϱ') (m : ℕ)
    (bands : O.Z.F γ (Finsupp.single 0 1 + (m : ZMod p) • Finsupp.single 1 1) ⊞₂ O.Z.F γ' (Finsupp.single 1 1) =
      O.Z.F γ (Finsupp.single 0 1) ⊞₂ O.Z.F γ' (Finsupp.single 1 1)) {L L'} (hL : Unif (pair L L')) :
    q (fun ω => L ω + m • L' ω) ⊞₂ q' L' = q L ⊞₂ q' L' := by
  have h₀ := unif_fr_pair (1 : FinitaryGLZModPow p j)
  obtain ⟨σ, rfl, rfl⟩ := h₀.conj_pair hL
  rw [← hq.isNormalPoint₂.eqv σ _ h₀.fst, ← hq'.isNormalPoint₂.eqv σ _ h₀.snd, ← g_box]
  refine (congrArg (· ⊞₂ _) (hq.isNormalPoint₂.eqv σ _ (h₀.add_fun (m • ·)).fst).symm).trans
    ((g_box _ _ _).symm.trans (congrArg (σ • ·) ?_))
  have bar : reduceVecModP (eA 0 + (m : ZMod (p ^ (j + 1))) • eA 1 : AA p j) =
      Finsupp.single 0 1 + (m : ZMod p) • Finsupp.single 1 1 := by
    rw [reduceVecModP_add, reduceVecModP_smul, reduceVecModP_eA, reduceVecModP_eA, digit_zero_eq_castHom₂, map_natCast]
  obtain ⟨g, g₀, g₁⟩ := exists_frame_two (a := eA 0 + (m : ZMod (p ^ (j + 1))) • eA 1) (b := (eA 1 : AA p j))
    (by rw [bar, reduceVecModP_eA]; exact indep_single_add _)
  have form₀ : fE (fr g 0) = fun ω => fE (fr 1 0) ω + m • fE (fr 1 1) ω := by
    simp only [g₀, fE, form_add, form_smul, nsmul_eq_mul]
    rfl
  have form₁ : fE (fr g 1) = fE (fr 1 1) := congrArg fE g₁
  have flat : ∀ {x : UniformVariablePoint W (j + 1)}, Eqv x → ShiftLe x x →
      ϱ • x (fE (fr g 0)) ⊞₂ ϱ' • x (fE (fr g 1)) = ϱ • x (fE (fr 1 0)) ⊞₂ ϱ' • x (fE (fr 1 1)) := fun hx le => by
    rw [form₀, form₁]
    exact (le.smul_le hϱ).nsmul (hx.smul ϱ) (hx.smul ϱ') m h₀
  obtain ⟨inU, gr⟩ := hq.plane h hG hq' g
  obtain ⟨inU₁, gr₁⟩ := hq.plane h hG hq' 1
  have up := hG.read_up h j.le_succ
  rw [flat up.1.eqv up.2.1, g₀, g₁, bar, reduceVecModP_eA, bands, ← reduceVecModP_eA (j := j), ← reduceVecModP_eA (j := j), ← g₀] at gr
  rw [← form₀]
  rw [g₁] at inU
  exact O.eq_of_gr h hG (inU.congr h hG (by rw [theta_two, theta_two, flat equivariant_varFiltration varFiltration_le_self])).mem inU₁.mem
    (gr.trans gr₁.symm)
theorem Lift.mono (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ' γ' q') (hϱ : ϱ ≤ ϱ')
    (hγ : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : ShiftLe q q' := fun _ _ hE => by
  simpa using hq.shear h hG hq' hϱ 1 (by simpa using O.Z.flat_le hq.prof hq'.prof hγ) hE
theorem lift_smul_G (O : InvMember D η l G) (ϱ : ℝ≥0) : O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := by
  simpa using (O.lift_G h hG).smul h hG ϱ
theorem Lift.shift (hq : O.Lift ϱ γ q) (hϱ : ϱ ≤ ϱ') {L L'} (hL : Unif (pair L L')) :
    q (fun ω => L ω + p * L' ω) ⊞₂ ϱ' • G.up (j + 1) L' = q L ⊞₂ ϱ' • G.up (j + 1) L' := by
  simpa using hq.shear h hG (O.lift_smul_G h hG ϱ') hϱ p (by simp) hL
private theorem Lift.label_eq_of_basis_change (hq : O.Lift ϱ γ q) {E₁ E₂} (hE : Unif (pair E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) (hg : IsUnit g) (hs : dig p 0 (g 0 1) = 0) :
    q (lin (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (lin (g 1) ![E₁, E₂]) = q E₁ ⊞₂ ϱ • G.up (j + 1) E₂ := by
  have hy := O.lift_smul_G h hG ϱ
  have le : ShiftLe (fun E => ϱ • G.up (j + 1) E) q := hy.mono h hG hq le_rfl fun _ _ => zero_le
  have smul : ∀ (c : ZMod (p ^ (j + 1))) a, lin (c • a) ![E₁, E₂] = fun ω => c * lin a ![E₁, E₂] ω := fun c a => by
    simp [lin_two, mul_add, mul_assoc]
  have add : ∀ a b, lin (a + b) ![E₁, E₂] = fun ω => lin a ![E₁, E₂] ω + lin b ![E₁, E₂] ω := fun a b => by
    funext ω
    simp only [lin_two, Pi.add_apply]
    ring
  refine (stab_induction {0} (fun g => Unif (pair (lin (g 0) ![E₁, E₂]) (lin (g 1) ![E₁, E₂])) ∧
    q (lin (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (lin (g 1) ![E₁, E₂]) = q E₁ ⊞₂ ϱ • G.up (j + 1) E₂)
    ?_ ?_ ?_ ?_ g hg (by simpa [Fin.forall_fin_two] using hs)).2
  · simpa [lin_two] using hE
  · simp only [Fin.forall_fin_two, Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one,
      Matrix.updateRow_ne one_ne_zero, smul]
    refine fun g => ⟨fun β ⟨u, e⟩ => ⟨u.shear fun _ => β.mulLeft, ?_⟩,
      fun β ⟨u, e⟩ => ⟨(u.swap.shear fun _ => β.mulLeft).swap, ?_⟩⟩
    · rw [hq.unit h hG β u.fst, e]
    · rw [← e]
      exact congrArg _ (hy.unit h hG β u.snd)
  · rintro g l l' ne mem ⟨u, e⟩
    obtain ⟨rfl, rfl⟩ : l = 1 ∧ l' = 0 := by revert l l'; decide
    rw [Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one, add]
    refine ⟨(u.swap.add_fun id).swap, ?_⟩
    rw [← e, box_comm, box_comm (q _)]
    exact le _ _ u.swap
  · rintro g l l' ne ⟨u, e⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : l = 0 ∧ l' = 1 ∨ l = 1 ∧ l' = 0 := by revert l l'; decide
    · rw [Matrix.updateRow_self, Matrix.updateRow_ne one_ne_zero, add, smul]
      exact ⟨u.add_fun (p * ·), (hq.shift h hG le_rfl u).trans e⟩
    · rw [Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one, add, smul]
      refine ⟨(u.swap.add_fun (p * ·)).swap, ?_⟩
      rw [← e, box_comm, box_comm (q _)]
      simpa using le.nsmul hy.isNormalPoint₂.eqv hq.isNormalPoint₂.eqv p u.swap
theorem Lift.label_eq_of_line_mod_prime (hq : O.Lift ϱ γ q) {E₁ E₂} (hE : Unif (pair E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) (hg : IsUnit g) (s : OnePoint (ZMod p))
    (hs : match s with
      | OnePoint.infty => dig p 0 (g 0 0) = 0
      | (s : ZMod p) => dig p 0 (g 0 1) = s * dig p 0 (g 0 0)) :
    q (lin (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (lin (g 1) ![E₁, E₂]) =
      lab q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ s := by
  suffices key : ∃ g' : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1))), IsUnit g'.det ∧ dig p 0 (g' 0 1) = 0 ∧
      ∀ i, lin (g i) ![E₁, E₂] = lin (g' i) ![planeLine E₁ E₂ s, colineVar E₁ E₂ s] by
    obtain ⟨g', unit, line, e⟩ := key
    rw [e, e]
    exact hq.label_eq_of_basis_change h hG (unif_line hE s).1 g' ((Matrix.isUnit_iff_isUnit_det _).2 unit) line
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two] at hg
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨Matrix.of fun i => ![g i 1, g i 0], ?_, hs, fun i => ?_⟩
    · convert hg.neg using 1
      simp [Matrix.det_fin_two]
    · simp [lin_two, planeLine, colineVar, add_comm]
  | coe s =>
    refine ⟨Matrix.of fun i => ![g i 0, g i 1 - s.val * g i 0], ?_, ?_, fun i => ?_⟩
    · convert hg using 1
      simp [Matrix.det_fin_two]
      ring
    · change dig p 0 (g 0 1 - (s.val : ZMod (p ^ (j + 1))) * g 0 0) = 0
      simp only [digit_zero_eq_castHom₂] at hs ⊢
      rw [map_sub, map_mul, map_natCast, ZMod.natCast_zmod_val, hs, sub_self]
    · funext ω
      simp [lin_two, planeLine, colineVar]
      ring
set_option linter.unusedSectionVars false in
theorem Lift.subGaussian_lift (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ' γ' q') {L L'} (hL : Unif (pair L L')) :
    HasSubGaussianMoments (q L) ∧ HasSubGaussianMoments (q L ⊞₂ q' L') := by
  have hp : 3 ≤ p := by have := h.p7; omega
  refine ⟨(Near.dig hL.fst hp (isBoundedBorelProfile_levelDigitProfile hq.prof) (hq.near L hL.fst)).2, ?_⟩
  have one : ∀ α, lin ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] = ![L, L'] α := by
    simp [Fin.forall_fin_two, lin_two]
  have digit : ∀ α i, digitOfLinearForm i ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] =
      dig p i ∘ ![L, L'] α := by
    simp [Fin.forall_fin_two, digitOfLinearForm, lin, digit_zero_eq_castHom₂, funext_iff]
  set c : Fin 2 → ℕ → ℝ → ℝ≥0 := ![levelDigitProfile η l j ϱ γ, levelDigitProfile η l j ϱ' γ']
  have prof : ∀ α i, IsBoundedBorelProfile p (c α i) := Fin.forall_fin_two.2 ⟨isBoundedBorelProfile_levelDigitProfile hq.prof, isBoundedBorelProfile_levelDigitProfile hq'.prof⟩
  have near := chart (D := D) hL.vec_two 1 isUnit_one c prof ![q L, q' L']
    (by simpa only [one] using Fin.forall_fin_two.2 ⟨hq.isNormalPoint₂.eqv.fix hL.fst, hq'.isNormalPoint₂.eqv.fix hL.snd⟩)
    (by simpa only [one] using Fin.forall_fin_two.2 ⟨hq.near L hL.fst, hq'.near L' hL.snd⟩) hp
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat hL.digits_pair
  have tail := D.subGaussian hp hL.digits_pair (fun a => c a.1 a.2) fun a => prof a.1 a.2
  rw [flat.finsetBoxSum_prod fun a => mem _ a (prof _ _)] at tail
  rw [boxSum_of_subset_pair zero_ne_one (u := ![q L, q' L']) (by decide) (by simp)] at near
  simp only [digit, fun α => flat.finsetBoxSum_range (w := fun i => D.band (c α i) (dig p i ∘ ![L, L'] α))
    fun i hi => mem _ (α, ⟨i, hi⟩) (prof α i)] at near
  obtain ⟨law, norm, -⟩ := near.law
  change HasSubGaussianMoments (![q L, q' L'] 0 ⊞₂ ![q L, q' L'] 1)
  rw [HasSubGaussianMoments, law, norm]
  exact tail
end InvMember

end AbcFoundations.JetTheory
