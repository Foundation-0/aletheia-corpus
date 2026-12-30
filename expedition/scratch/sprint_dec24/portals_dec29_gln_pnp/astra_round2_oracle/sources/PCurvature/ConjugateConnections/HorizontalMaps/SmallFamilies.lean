import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace PCurvatureTheory.Conjugate.Horizontal
open Filter Topology Real Metric Polynomial

variable {ι κ V W : Type*} {N : ι → ℕ} {L : ι → ℝ} [NormedAddCommGroup V] [NormedAddCommGroup W]

def Small (N : ι → ℕ) (L : ι → ℝ) (f : ι → V) : Prop := ∃ K : ℝ, ∀ n, ‖f n‖ ≤ exp (K * (N n + 1) - L n)

namespace Small
variable {f g : ι → V} {c d : ι → ℂ}

theorem mono {g : ι → W} (hf : Small N L f) (h : ∀ n, ‖g n‖ ≤ ‖f n‖) : Small N L g :=
  hf.imp fun _ hK n => (h n).trans (hK n)

theorem congr (hf : Small N L f) (h : ∀ n, g n = f n) : Small N L g := hf.mono fun n => by rw [h]

theorem zero : Small N L fun _ => (0 : V) := ⟨0, fun n => by simp [exp_nonneg]⟩

theorem of_linear (M : ℝ) (h : ∀ n, ‖f n‖ ≤ M * (N n + 1) + 1) : Small N 0 f :=
  ⟨M, fun n => (h n).trans (by simpa using add_one_le_exp _)⟩

theorem of_bounded (M : ℝ) (h : ∀ n, ‖f n‖ ≤ M) : Small N 0 f :=
  of_linear M fun n => by nlinarith [h n, (norm_nonneg _).trans (h n), (N n).cast_nonneg (α := ℝ)]

theorem of_le_mul {U : Type*} [NormedAddCommGroup U] {u : ι → U} {w : ι → W} (hu : Small N 0 u) (hw : Small N L w)
    (h : ∀ n, ‖f n‖ ≤ ‖u n‖ * ‖w n‖) : Small N L f := by
  obtain ⟨K, hK⟩ := hu
  obtain ⟨M, hM⟩ := hw
  refine ⟨K + M, fun n => (h n).trans ((mul_le_mul (hK n) (hM n) (norm_nonneg _) (exp_nonneg _)).trans_eq ?_)⟩
  rw [← exp_add, Pi.zero_apply]; ring_nf

theorem add (hf : Small N L f) (hg : Small N L g) : Small N L fun n => f n + g n := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨M, hM⟩ := hg
  refine of_le_mul (u := fun _ => (2 : ℝ)) (w := fun n => exp (max K M * (N n + 1) - L n)) (of_bounded 2 (by simp))
    ⟨max K M, by simp⟩ fun n => ?_
  simp only [norm_ofNat, norm_eq_abs, abs_exp, two_mul]
  exact norm_add_le_of_le ((hK n).trans (by gcongr; simp)) ((hM n).trans (by gcongr; simp))

theorem sub (hf : Small N L f) (hg : Small N L g) : Small N L fun n => f n - g n :=
  (hf.add (hg.mono fun n => (norm_neg (g n)).le)).congr fun _ => sub_eq_add_neg _ _

theorem sum {f : κ → ι → V} (h : ∀ i, Small N L (f i)) (s : Finset κ) : Small N L fun n => ∑ i ∈ s, f i n := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons i s _ ih => simpa only [Finset.sum_cons] using (h i).add ih

theorem mul (hc : Small N 0 c) (hd : Small N L d) : Small N L fun n => c n * d n := hc.of_le_mul hd fun _ => norm_mul_le _ _

theorem prod {f : κ → ι → ℂ} (h : ∀ i, Small N 0 (f i)) (s : Finset κ) : Small N 0 fun n => ∏ i ∈ s, f i n := by
  induction s using Finset.cons_induction with
  | empty => exact of_bounded 1 (by simp)
  | cons i s _ ih => simpa only [Finset.prod_cons] using (h i).mul ih

theorem moderate (hf : Small N L f) (hL : 0 ≤ L) : Small N 0 f :=
  hf.imp fun _ hK n => (hK n).trans (by gcongr; exact hL n)

theorem prod_sub {f g : κ → ι → ℂ} (hL : 0 ≤ L) (hf : ∀ i, Small N 0 (f i)) (h : ∀ i, Small N L fun n => f i n - g i n) (s : Finset κ) :
    Small N L fun n => ∏ i ∈ s, f i n - ∏ i ∈ s, g i n := by
  induction s using Finset.cons_induction with
  | empty => simpa using zero
  | cons i s _ ih =>
    exact (((prod hf s).mul (h i)).add (((hf i).sub ((h i).moderate hL)).mul ih)).congr fun n => by simp only [Finset.prod_cons]; ring

theorem det_sub [Fintype κ] [DecidableEq κ] {f g : ι → Matrix κ κ ℂ} (hL : 0 ≤ L) (hf : ∀ i j, Small N 0 (f · i j))
    (h : ∀ i j, Small N L fun n => f n i j - g n i j) : Small N L fun n => (f n).det - (g n).det := by
  simp only [Matrix.det_apply', ← Finset.sum_sub_distrib, ← mul_sub]
  exact sum (fun σ : Equiv.Perm κ => (of_bounded _ fun _ => le_rfl).mul (prod_sub hL (fun i => hf (σ i) i) (fun i => h (σ i) i) _)) _

theorem pi [Fintype κ] {f : ι → κ → V} : Small N L f ↔ ∀ i, Small N L (f · i) := by
  classical
  exact ⟨fun h i => h.mono fun n => norm_le_pi_norm _ i, fun h =>
    (sum (f := fun i n => (Pi.single i (f n i) : κ → V)) (fun i => (h i).mono fun n => (Pi.norm_single _).le) .univ).congr
      fun n => (Finset.univ_sum_single _).symm⟩

theorem eval {p : ι → ℂ[X]} {b : ι → ℝ} (hb : Small N L b) (hp : ∀ n k, ‖(p n).coeff k‖ ≤ b n)
    (hd : ∃ d, ∀ n, (p n).natDegree ≤ d * (N n + 1)) {M : ℝ} (hc : ∀ n, ‖c n‖ ≤ M) : Small N L fun n => (p n).eval (c n) := by
  obtain ⟨d, hd⟩ := hd
  have h₁ : Small N 0 fun n => exp (M * d * (N n + 1)) := ⟨M * d, by simp⟩
  have h₂ : Small N 0 fun n => ((d * (N n + 1) + 1 : ℕ) : ℝ) := of_linear d fun n => by rw [Real.norm_natCast]; simp
  refine h₂.of_le_mul (h₁.of_le_mul (f := fun n => exp (M * d * (N n + 1)) * b n) hb fun n => norm_mul_le _ _) fun n => ?_
  have hM := (norm_nonneg _).trans (hc n)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hd n))]
  refine (norm_sum_le_of_le _ (n := fun _ => exp (M * d * (N n + 1)) * |b n|) fun k hk => ?_).trans_eq (by rw [Real.norm_natCast]; simp)
  have hk : (k : ℝ) ≤ d * (N n + 1) := mod_cast Finset.mem_range_succ_iff.1 hk
  rw [norm_mul, norm_pow, mul_comm]
  gcongr
  · calc _ ≤ exp M ^ k := by gcongr; linarith [hc n, add_one_le_exp M]
      _ ≤ _ := by rw [← exp_nat_mul, exp_le_exp]; nlinarith
  · exact (hp n k).trans (le_abs_self _)

variable [NormedSpace ℂ V] [NormedSpace ℂ W]

theorem smul (hc : Small N 0 c) (hf : Small N L f) : Small N L fun n => c n • f n := hc.of_le_mul hf fun _ => norm_smul_le _ _

theorem apply {T : ι → V →L[ℂ] W} (hT : Small N 0 T) (hf : Small N L f) : Small N L fun n => T n (f n) :=
  hT.of_le_mul hf fun n => (T n).le_opNorm _

variable [FiniteDimensional ℂ V]

theorem map (hf : Small N L f) (T : V →ₗ[ℂ] W) : Small N L fun n => T (f n) :=
  apply (T := fun _ => T.toContinuousLinearMap) (of_bounded _ fun _ => le_rfl) hf

variable (N L) in
def space : Submodule ℂ (ι → ℂ) where
  carrier := {f | Small N L f}
  zero_mem' := zero
  add_mem' := add
  smul_mem' c _ h := mul (c := fun _ => c) (of_bounded _ fun _ => le_rfl) h

theorem exists_mem (I : Submodule ℂ V) (h : ∀ Φ : (ι → V) → V, (∀ u v, (Small N L fun n => u n - v n) → Φ u = Φ v) →
    (∀ (T : V →ₗ[ℂ] V) (u : ι → V), Φ (fun n => T (u n)) = T (Φ u)) → Φ f ∈ I) :
    ∃ g : ι → V, (∀ n, g n ∈ I) ∧ Small N L fun n => f n - g n := by
  obtain ⟨p, hp⟩ := I.subtype.exists_leftInverse_of_injective I.ker_subtype
  refine ⟨fun n => p (f n), fun n => (p _).2, ?_⟩
  have key (l : Module.Dual ℂ V) : (fun n => l (f n - p (f n))) ∈ space N L := by
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ => ?_
    have (u : ι → V) : ∃ v, ∀ l : Module.Dual ℂ V, l v = φ fun n => l (u n) :=
      ⟨(Module.evalEquiv ℂ V).symm (φ ∘ₗ LinearMap.pi fun n => Module.Dual.eval ℂ V (u n)), fun l => Module.apply_evalEquiv_symm_apply ..⟩
    choose Φ hΦ using this
    have ext {v w : V} (h : ∀ l : Module.Dual ℂ V, l v = l w) : v = w := Module.eval_apply_injective ℂ (LinearMap.ext h)
    have hI := h Φ (fun u v huv => ext fun l => by
      rw [hΦ, hΦ, ← sub_eq_zero, ← map_sub]
      exact (Submodule.mem_dualAnnihilator _).1 hφ _ ((huv.map l).congr (by simp)))
      fun T u => ext fun l => (hΦ _ l).trans (hΦ u (l ∘ₗ T)).symm
    have : p (Φ f) = ⟨_, hI⟩ := LinearMap.congr_fun hp ⟨_, hI⟩
    simpa [this] using (hΦ f (l ∘ₗ (.id - I.subtype ∘ₗ p))).symm
  let b := Module.finBasis ℂ V
  exact (sum (fun i => map (key (b.coord i)) (LinearMap.toSpanSingleton ℂ V (b i))) .univ).congr fun n => (b.sum_repr _).symm

end Small

def around (ι : Type*) (a : ℂ) : Filter (ι → ℂ) := (𝓝 a).smallSets.comap Set.range

variable {a : ℂ} {p : (ι → ℂ) → Prop}

theorem eventually_around : (∀ᶠ x in around ι a, p x) ↔ ∃ r > 0, ∀ x : ι → ℂ, (∀ n, x n ∈ ball a r) → p x := by
  simp only [around, (nhds_basis_ball.smallSets.comap _).eventually_iff, Set.mem_preimage, Set.mem_powerset_iff, Set.range_subset_iff]

theorem around_forall {p : ℂ → Prop} (h : ∀ᶠ z in 𝓝 a, p z) : ∀ᶠ x in around ι a, ∀ n, p (x n) := by
  obtain ⟨r, hr, h⟩ := eventually_nhds_iff_ball.1 h
  exact eventually_around.2 ⟨r, hr, fun x hx n => h _ (hx n)⟩

theorem around_open (h : ∀ᶠ x in around ι a, p x) : ∀ᶠ z in 𝓝 a, ∀ᶠ x in around ι z, p x := by
  obtain ⟨r, hr, h⟩ := eventually_around.1 h
  filter_upwards [ball_mem_nhds a hr] with z hz using (around_forall (isOpen_ball.eventually_mem hz)).mono h

theorem around_bounded {f : ℂ → V} (h : ContinuousAt f a) : ∀ᶠ x in around ι a, ∀ n, ‖f (x n)‖ ≤ ‖f a‖ + 1 :=
  around_forall (h.norm.eventually (eventually_le_nhds (lt_add_one _)))

theorem around_moderate (N : ι → ℕ) {f : ℂ → V} (h : ContinuousAt f a) : ∀ᶠ x in around ι a, Small N 0 fun n => f (x n) :=
  (around_bounded h).mono fun _ => .of_bounded _

end PCurvatureTheory.Conjugate.Horizontal
