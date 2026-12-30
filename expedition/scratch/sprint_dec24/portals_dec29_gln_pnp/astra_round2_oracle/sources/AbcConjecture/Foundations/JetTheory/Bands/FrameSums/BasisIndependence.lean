module

public import AbcConjecture.Foundations.JetTheory.Bands.MemberOperations
public import AbcConjecture.Foundations.JetTheory.Bands.FrameSums.FiniteSubspaces

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace AbcFoundations.JetTheory.Top
open HCone

section Cone
variable {X : Type*} [MetricSpace X] [HCone X]
theorem eq_of_norm_sq_le_inner {x y : X} (hx : nrm x ^ 2 ≤ ip x y) (hy : nrm y ^ 2 ≤ ip x y) : x = y := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [dist_sq_eq]
  linarith
variable [Hadamard X]
theorem inner_self_box (x y : X) : ip x (x ⊞₂ y) = nrm x ^ 2 + ip x y := by
  rw [ip, nrm_box_sq, dist_box_self]; ring
theorem box_left_comm {x y z : X} (hx : ip x (y ⊞₂ z) ≤ ip x y + ip x z) (hy : ip y (x ⊞₂ z) ≤ ip y x + ip y z) :
    x ⊞₂ (y ⊞₂ z) = y ⊞₂ (x ⊞₂ z) := by
  have expand : ∀ w, ip w x + ip w y + ip w z ≤ ip (x ⊞₂ (y ⊞₂ z)) w := fun w => by
    linarith [coneInner_box_superadditive w x (y ⊞₂ z), coneInner_box_superadditive w y z, coneInner_comm w (x ⊞₂ (y ⊞₂ z))]
  have h₁ := expand x
  have h₂ := expand y
  have h₃ := expand z
  rw [coneInner_self] at h₁ h₂ h₃
  have h₄ := coneInner_box_superadditive (x ⊞₂ (y ⊞₂ z)) y (x ⊞₂ z)
  have h₅ := coneInner_box_superadditive (x ⊞₂ (y ⊞₂ z)) x z
  refine eq_of_norm_sq_le_inner ?_ ?_ <;> rw [nrm_box_sq, nrm_box_sq] <;> linarith [coneInner_comm y x, coneInner_comm z x, coneInner_comm z y]
end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} (Q : Half a)

def sq : ℝ := nrm (Q.F (e p 0)) ^ 2
theorem nrm_F {d : Vec p} (hd : d ≠ 0) : nrm (Q.F d) ^ 2 = sq Q := by
  obtain ⟨g, hg, -⟩ := exists_far (B := ⊥) (d := d) (by simpa using hd)
  rw [← hg, ← Q.F_g g _ (e_ne_zero 0), Act.fil, norm_mapFiltration₂, sq]
theorem inner_F_F_nonneg {u v : Vec p} (hu : u ≠ 0) (hv : v ≠ 0) : 0 ≤ ip (Q.F u) (Q.F v) := by
  by_cases h : u ∈ line v
  · obtain ⟨r, rfl⟩ := mem_span_singleton.1 h
    rw [Q.F_smul r v (left_ne_zero_of_smul hu), coneInner_self]
    positivity
  · obtain ⟨g, rfl, rfl⟩ := exists_pair hv h
    rw [← Q.F_g g _ (e_ne_zero 0), ← Q.F_g g _ (e_ne_zero 1), Act.fil, Act.fil, inner_mapFiltration₂, Q.inner_F_F_eq_zero]
theorem flat {u v : Vec p} (hv : v ≠ 0) (hu : u ∉ line v) : Q.F (u + v) ⊞₂ Q.F v = Q.F u ⊞₂ Q.F v := by
  obtain ⟨g, rfl, rfl⟩ := exists_pair hv hu
  have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (eStar p 0) h
  rw [← map_add, ← Q.F_g g _ ne, ← Q.F_g g _ (e_ne_zero 0), ← Q.F_g g _ (e_ne_zero 1), Act.fil, Act.fil, Act.fil,
    ← mapFiltration_box₂, ← mapFiltration_box₂, Q.flatF]

inductive Comb : Sp p → M.F → Prop
  | bot : Comb ⊥ 0
  | step {B x d} : Comb B x → d ∉ B → Comb (line d ⊔ B) (Q.F d ⊞₂ x)

variable {Q} {B C : Sp p} {x y ξ : M.F} {d : Vec p}
theorem ne_zero_of_notMem (hd : d ∉ B) : d ≠ 0 := fun h => hd (h ▸ B.zero_mem)
theorem exists_comb (Q : Half a) (B : Sp p) [FiniteDimensional (ZMod p) B] : ∃ x, Comb Q B x :=
  step_induction (P := fun B => ∃ x, Comb Q B x) bot_le ⟨0, .bot⟩ fun _ _ _ _ hd ⟨_, h⟩ => ⟨_, h.step hd⟩

namespace Comb
theorem fin (h : Comb Q B x) : FiniteDimensional (ZMod p) B := by
  induction h with
  | bot => infer_instance
  | step _ _ ih => infer_instance
theorem map (h : Comb Q B x) (g : FinitaryGL p) : Comb Q (B.map g.1.toLinearMap) (a.fil g x) := by
  induction h with
  | bot => rw [Submodule.map_bot, Act.fil, mapFiltration_zero₃]; exact .bot
  | step _ hd ih =>
    rw [Submodule.map_sup, map_span, Set.image_singleton, Act.fil, mapFiltration_box₂]
    change Comb Q _ (a.fil g _ ⊞₂ a.fil g _)
    rw [Q.F_g g _ (ne_zero_of_notMem hd)]
    exact ih.step (by simpa using hd)
theorem fixed (h : Comb Q B x) {g : FinitaryGL p} (hg : ∀ v ∈ B, g.1 v = v) : a.fil g x = x := by
  induction h with
  | bot => exact mapFiltration_zero₃ _ _
  | step _ hd ih =>
    rw [Act.fil, mapFiltration_box₂]
    change a.fil g _ ⊞₂ a.fil g _ = _
    rw [Q.F_g g _ (ne_zero_of_notMem hd), hg _ (mem_sup_left (mem_span_singleton_self _)),
      ih fun v hv => hg v (mem_sup_right hv)]
theorem mul_finrank_le_inner (h : Comb Q B x) {t : ℝ} (ht : ∀ u ∈ B, u ≠ 0 → t ≤ ip ξ (Q.F u)) :
    t * finrank (ZMod p) B ≤ ip ξ x := by
  induction h with
  | bot => simp
  | @step _ x d h hd ih =>
    have := h.fin
    rw [finrank_step hd]
    linarith [coneInner_box_superadditive ξ (Q.F d) x, ih fun u hu => ht u (mem_sup_right hu),
      ht _ (mem_sup_left (mem_span_singleton_self _)) (ne_zero_of_notMem hd)]
theorem inner_line_nonneg_of_comb (h : Comb Q B x) (hd : d ≠ 0) : 0 ≤ ip (Q.F d) x := by
  simpa using h.mul_finrank_le_inner fun u _ hu => inner_F_F_nonneg Q hd hu

variable (hQ : Q.Far)
include hQ
theorem orth (h : Comb Q B x) (hd : d ∉ B) : ip (Q.F d) x = 0 := by
  have := h.fin
  refine le_antisymm ?_ (h.inner_line_nonneg_of_comb (ne_zero_of_notMem hd))
  obtain ⟨g, rfl, far⟩ := exists_far hd
  have := hQ _ (far.mono fun n hn => (h.map g⁻¹).fixed hn)
  rwa [← inner_mapFiltration₂ (a.hom g) (a.lg g Unit), ← Act.fil, ← Act.fil, ← Act.fil_mul, mul_inv_cancel, Act.fil_one,
    Q.F_g g _ (e_ne_zero 0)] at this
theorem nrm_sq (h : Comb Q B x) : nrm x ^ 2 = sq Q * finrank (ZMod p) B := by
  induction h with
  | bot => simp
  | step h hd ih =>
    have := h.fin
    rw [nrm_box_sq, finrank_step hd, ih, h.orth hQ hd, nrm_F Q (ne_zero_of_notMem hd)]
    ring
theorem swap {u v : Vec p} (h : Comb Q C x) (hu : u ∉ C) (hv : v ∉ line u ⊔ C) :
    Q.F v ⊞₂ (Q.F u ⊞₂ x) = Q.F u ⊞₂ (Q.F v ⊞₂ x) := by
  have hv' : v ∉ C := fun h => hv (mem_sup_right h)
  have u0 := ne_zero_of_notMem hu
  have v0 := ne_zero_of_notMem hv
  refine box_left_comm ?_ ?_
  · rw [(h.step hu).orth hQ hv]
    exact add_nonneg (inner_F_F_nonneg Q v0 u0) (h.inner_line_nonneg_of_comb v0)
  · rw [(h.step hv').orth hQ (notMem_exchange hu hv)]
    exact add_nonneg (inner_F_F_nonneg Q u0 v0) (h.inner_line_nonneg_of_comb u0)
private theorem eq_of_lines (h : Comb Q B x) (lines : ∀ u ∈ B, u ≠ 0 → sq Q ≤ ip x (Q.F u)) (h' : Comb Q B y) :
    x = y := eq_of_norm_sq_le_inner (h.nrm_sq hQ ▸ h'.mul_finrank_le_inner lines) (h'.nrm_sq hQ ▸ h'.mul_finrank_le_inner lines)
theorem sq_le_inner_line_of_comb (h : Comb Q B x) : ∀ d ∈ B, d ≠ 0 → sq Q ≤ ip x (Q.F d) := by
  induction hn : finrank (ZMod p) B using Nat.strong_induction_on generalizing B x with | _ n ih => ?_
  obtain - | @⟨B, x, v, h, hv⟩ := h
  · simp
  have := h.fin
  have dim : finrank (ZMod p) B < n := by exact_mod_cast hn ▸ (finrank_step hv).symm ▸ lt_add_one _
  have lines := ih _ dim h rfl
  have v0 := ne_zero_of_notMem hv
  intro d hd d0
  obtain ⟨_, hw, u, hu, rfl⟩ := mem_sup.1 hd
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hw
  rw [coneInner_comm]
  obtain rfl | r0 := eq_or_ne r 0
  · rw [zero_smul, zero_add] at d0 ⊢
    linarith [coneInner_box_superadditive (Q.F u) (Q.F v) x, inner_F_F_nonneg Q d0 v0, lines u hu d0, coneInner_comm x (Q.F u)]
  obtain rfl | u0 := eq_or_ne u 0
  · rw [add_zero, Q.F_smul r v r0, inner_self_box, nrm_F Q v0, h.orth hQ hv, add_zero]
  by_cases hB : B ≤ line u
  · obtain rfl : B = line u ⊔ ⊥ := by simpa using hB.antisymm ((span_singleton_le_iff_mem _ _).2 hu)
    rw [h.eq_of_lines hQ lines (Comb.bot.step (by simpa using u0)), box_zero, ← Q.F_smul r v r0,
      ← flat Q u0 (by simpa [smul_mem_iff _ r0] using hv), inner_self_box, nrm_F Q d0]
    exact le_add_of_nonneg_right (inner_F_F_nonneg Q d0 u0)
  · obtain ⟨w, hw, hwu⟩ := SetLike.not_le_iff_exists.1 hB
    obtain ⟨φ, -, φw, φu⟩ := exists_form hwu
    have split := line_sup_ker hw (φw ▸ one_ne_zero : φ w ≠ 0)
    obtain ⟨z, hz⟩ := exists_comb Q (B ⊓ LinearMap.ker φ)
    have hw' : w ∉ B ⊓ LinearMap.ker φ := fun h => by simpa [φw] using h.2
    have hv' : v ∉ B ⊓ LinearMap.ker φ := fun h => hv h.1
    have dim' : finrank (ZMod p) ↥(line v ⊔ B ⊓ LinearMap.ker φ) < n := by
      have : (finrank (ZMod p) ↥(line v ⊔ B ⊓ LinearMap.ker φ) : ℝ) = finrank (ZMod p) B := by
        rw [finrank_step hv', finrank_ker hw (φw ▸ one_ne_zero : φ w ≠ 0)]
      exact (Nat.cast_injective this).trans_lt dim
    have low := ih _ dim' (hz.step hv') rfl _ (add_mem (mem_sup_left (smul_mem _ r (mem_span_singleton_self v)))
      (mem_sup_right ⟨hu, φu u (mem_span_singleton_self u)⟩)) d0
    rw [h.eq_of_lines hQ lines (split ▸ hz.step hw'), hz.swap hQ hw' (split.symm ▸ hv)]
    linarith [coneInner_box_superadditive (Q.F (r • v + u)) (Q.F w) (Q.F v ⊞₂ z), inner_F_F_nonneg Q d0 (ne_zero_of_notMem hw'),
      coneInner_comm (Q.F v ⊞₂ z) (Q.F (r • v + u))]
theorem unique (h : Comb Q B x) (h' : Comb Q B y) : x = y := h.eq_of_lines hQ (h.sq_le_inner_line_of_comb hQ) h'
end Comb

end AbcFoundations.JetTheory.Top
