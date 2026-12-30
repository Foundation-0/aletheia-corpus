module

public import AbcConjecture.Foundations.HarderNarasimhan.FiberLaws
import AbcConjecture.Foundations.Preliminaries.Filtrations.GradingInvariants
import AbcConjecture.Foundations.Preliminaries.Filtrations.Finite

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.RoundedLabels
open HCone HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

section Lab
variable (p : ℕ) [Fact p.Prime]

theorem pow_ne (f : ℕ) : (p : ℝ≥0) ^ f ≠ 0 := pow_ne_zero f (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem tendsto_pow : Tendsto (fun f : ℕ => (p : ℝ) ^ f) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)

def lab (f : ℕ) (z : M.F) : M.F := ((p : ℝ≥0) ^ f)⁻¹ • intPart (p ^ f * f) ((p : ℝ≥0) ^ f • z)

theorem pow_smul_roundedLabel (f : ℕ) (z : M.F) : (p : ℝ≥0) ^ f • lab p f z = intPart (p ^ f * f) ((p : ℝ≥0) ^ f • z) :=
  smul_inv_smul₀ (pow_ne p f) _

theorem isIntegerLabel_roundedLabel (f : ℕ) (z : M.F) : IsIntegerLabel ((p : ℝ≥0) ^ f • lab p f z) (p ^ f * f) :=
  pow_smul_roundedLabel p f z ▸ intLab_intPart _ _

theorem dist_roundedLabel_le (f : ℕ) (z : M.F) : dist (lab p f z) z ≤ √M.mass / p ^ f + dist z (z.clip f) := by
  have round : dist (lab p f z) (z.clip f) ≤ √M.mass / p ^ f := by
    have near := Fil.dist_round (θ := 0) one_pos ((p : ℝ≥0) ^ f • z.clip f)
    conv_lhs => rw [← inv_smul_smul₀ (pow_ne p f) (z.clip f)]
    rw [lab, HCone.dist_smul, intPart, Nat.cast_mul, Nat.cast_pow, Fil.smul_clip (pow_ne p f), dist_comm,
      div_eq_inv_mul]
    push_cast
    gcongr
    exact near.trans_eq (one_mul _)
  linarith [dist_triangle_right (lab p f z) z (z.clip f)]

theorem tendsto_roundedLabel (z : M.F) : Tendsto (fun f => lab p f z) atTop (𝓝 z) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun f => dist_roundedLabel_le p f z) ?_)
  simpa using ((tendsto_pow p).const_div_atTop √M.mass).add (Fil.tendsto_dist_clip z)

theorem roundedLabel_step_mem {𝒟 : Set (Lat M)} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) {z : M.F} (hz : ∀ a, z.step a ∈ 𝒟) (f : ℕ)
    (a : ℝ) : (lab p f z).step a ∈ 𝒟 := by
  rw [lab, Fil.smul_step (inv_ne_zero (pow_ne p f)), intPart, Fil.round_step, Fil.step_clip_eq_ite,
    Fil.smul_step (pow_ne p f)]
  split_ifs
  exacts [top, hz _, bot]
end Lab

section Node
omit [Field K]
def node (N : Finset (OnePoint K)) (v : Fin N.card) : OnePoint K := N.equivFin.symm v

theorem node_mem (N : Finset (OnePoint K)) (v : Fin N.card) : node N v ∈ N := (N.equivFin.symm v).2

theorem exists_node {N : Finset (OnePoint K)} {w : OnePoint K} (hw : w ∈ N) : ∃ v, node N v = w :=
  ⟨N.equivFin ⟨w, hw⟩, by simp [node]⟩

theorem sum_node {A : Type*} [AddCommMonoid A] (N : Finset (OnePoint K)) (F : OnePoint K → A) :
    ∑ v, F (node N v) = ∑ w ∈ N, F w :=
  (N.equivFin.symm.sum_comp fun w => F w).trans (Finset.sum_coe_sort N F)
end Node

theorem apart_nodeMat {a b : OnePoint K} (h : a ≠ b) :
    nodeMat a 0 0 * nodeMat b 0 1 ≠ nodeMat a 0 1 * nodeMat b 0 0 := by
  cases a <;> cases b <;> simp_all [nodeMat, eq_comm]

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K))

structure IsLevel (f : ℕ) (y : OnePoint K → FiberFiltration M) (D : Data M N.card) : Prop where
  g : D.g = fun v => nodeMat (root p f (node N v))
  z : ∀ v, D.z v = (p : ℝ≥0) ^ f • y (node N v)
  fib : ∀ s, D.hn.fib (pt (root p f s)) = (p : ℝ≥0) ^ f • hInf p N y s

theorem exists_isLevel (f : ℕ) {y : OnePoint K → FiberFiltration M} (hy : ∀ v ∈ N, ∃ R, IsIntegerLabel ((p : ℝ≥0) ^ f • y v) R) :
    ∃ D, IsLevel p N f y D := by
  classical
  choose R hR using fun v => hy _ (node_mem N v)
  have inj : Function.Injective fun v => root p f (node N v) := fun v w h =>
    N.equivFin.symm.injective (Subtype.ext (Function.LeftInverse.injective ((Lev.frob K p).up_root f) h))
  let D : Data M N.card :=
    { g v := nodeMat (root p f (node N v))
      det v := by rw [det_nodeMat]; exact one_ne_zero
      apart _ _ h := apart_nodeMat (inj.ne h)
      z v := (p : ℝ≥0) ^ f • y (node N v)
      R := R
      int := hR }
  refine ⟨D, rfl, fun _ => rfl, fun s => ?_⟩
  rw [← hInf_frob p N y s f]
  refine (hInf_eq_fib p _ _ _ D (fun v => root p f (node N v)) (fun w => ⟨fun hw => ?_, ?_⟩)
    (fun v => (lin_nodeMat_eq_zero _ _).2 rfl) fun v => by rw [Lev.up_root]).symm
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨v, rfl⟩ := exists_node hu
    exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩
    exact Finset.mem_image_of_mem _ (node_mem N v)

theorem exists_isLevel_roundedLabel (f : ℕ) (z : OnePoint K → FiberFiltration M) : ∃ D, IsLevel p N f (fun v => lab p f (z v)) D :=
  exists_isLevel p N f fun v _ => ⟨_, isIntegerLabel_roundedLabel p f (z v)⟩

theorem tendsto_hInf {y : ℕ → OnePoint K → FiberFiltration M} {z : OnePoint K → FiberFiltration M}
    (h : ∀ v ∈ N, Tendsto (fun f => y f v) atTop (𝓝 (z v))) (s : OnePoint K) :
    Tendsto (fun f => hInf p N (y f) s) atTop (𝓝 (hInf p N z s)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun f => hInf_lip p N _ z s) ?_)
  simpa using tendsto_finsetSum N fun v hv => tendsto_iff_dist_tendsto_zero.1 (h v hv)

theorem tendsto_strongFiber_roundedLabel (z : OnePoint K → FiberFiltration M) (s : OnePoint K) :
    Tendsto (fun f => hInf p N (fun v => lab p f (z v)) s) atTop (𝓝 (hInf p N z s)) :=
  tendsto_hInf p N (fun v _ => tendsto_roundedLabel p (z v)) s

theorem hInf_step_mem {𝒟 : Set (Lat M)} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (closed : ValLat.cl 𝒟 ⊆ 𝒟)
    (fib : ∀ D : Data M N.card, (∀ v a, (D.z v).step a ∈ 𝒟) → ∀ q ≠ 0, ∀ a, (D.hn.fib q).step a ∈ 𝒟)
    {z : OnePoint K → FiberFiltration M} (hz : ∀ v ∈ N, ∀ a, (z v).step a ∈ 𝒟) (s : OnePoint K) (a : ℝ) :
    (hInf p N z s).step a ∈ 𝒟 := by
  refine (Fil.isClosed_steps closed).mem_of_tendsto (tendsto_strongFiber_roundedLabel p N z s) (.of_forall fun f b => ?_) a
  obtain ⟨D, hD⟩ := exists_isLevel_roundedLabel p N f z
  have steps : ∀ v c, (D.z v).step c ∈ 𝒟 := fun v c => by
    rw [hD.z, Fil.smul_step (pow_ne p f)]
    exact roundedLabel_step_mem p top bot (hz _ (node_mem N v)) f _
  rw [← inv_smul_smul₀ (pow_ne p f) (hInf p N _ s), ← hD.fib, Fil.smul_step (inv_ne_zero (pow_ne p f))]
  exact fib D steps _ (pt_ne_zero _) _
end AbcFoundations.JetTheory.RoundedLabels
