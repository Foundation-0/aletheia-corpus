module

public import AbcConjecture.Foundations.HarderNarasimhan.SubbundleGradedFiber.PoleOrderKey
public import AbcConjecture.Foundations.Preliminaries.ValuedLattices.Inequalities

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard PP PP.Sub
namespace HarderNarasimhan.GradedFiberBundle
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

def Carry (p : M.W →ₗ[K] M.W) (c c' : Cells M) : Prop :=
  (∀ m, ∀ w ∈ (st c.z m).el, p w ∈ (st c'.z m).el) ∧ ∀ m, ∀ w ∈ (st c.z' m).el, p w ∈ (st c'.z' m).el

theorem Carry.swap {p : M.W →ₗ[K] M.W} {c c' : Cells M} (h : Carry p c c') : Carry p (swap c) (swap c') := h.symm

section Projection
variable {p : M.W →ₗ[K] M.W} {B : M.Sub Unit} (ker : ∀ w, w ∈ B.el ↔ p w = 0) (rest : ∀ w, w - p w ∈ B.el)
  {c c' : Cells M} (h : Carry p c c') (h' : Carry p c' c')

include ker h' in
private theorem grSub_ker : c'.grSub Unit B = B := by
  refine FiniteLengthSystem.eq_of_le_of_length_le₂ ?_ (c'.length_grSub _ B).ge
  rw [grSub_unit]
  refine iSup_le fun m => le_of_elements_subset₂ fun w hw => (ker w).2 (eq_zero_of_mem (m := m) ?_ (h'.2 _ w hw.2))
  obtain ⟨b, hb, ht⟩ := mem_elements_sup_iff_sub.1 hw.1
  simpa only [map_sub, (ker b).1 hb.1, sub_zero] using h'.1 _ _ ht

include ker rest h h' in
private theorem grSub_le_grSub {V : M.Sub Unit} (hV : B ≤ V) : c.grSub Unit V ≤ c'.grSub Unit V := by
  rw [grSub_unit c]
  refine iSup_le fun m => le_of_elements_subset₂ fun w hw => ?_
  obtain ⟨v, hv, ht⟩ := mem_elements_sup_iff_sub.1 hw.1
  rw [← sub_add_cancel w (p w)]
  refine Submodule.add_mem _ (elements_mono₃ ((grSub_ker ker h').ge.trans (c'.grSub_mono _ hV)) (rest w)) ?_
  rw [grSub_unit]
  refine elements_mono₃ (le_iSup (fun m => ((V ⊓ st c'.z m) ⊔ st c'.z (m + 1)) ⊓ st c'.z' (-m)) m) (mem_elements_inf₂.2
    ⟨mem_elements_sup_iff_sub.2 ⟨p v, mem_elements_inf₂.2 ⟨?_, h.1 _ v hv.2⟩, map_sub p w v ▸ h.1 _ _ ht⟩, h.2 _ w hw.2⟩)
  rw [← sub_sub_cancel v (p v)]
  exact Submodule.sub_mem _ hv.1 (elements_mono₃ hV (rest v))

variable {n : ℕ} {N : ℤ}

include ker h h' in
private theorem lead_le_lead {E : M.Sub (Fin n)} (hE : E ≤ win (st c.z) n N) (hE' : E ≤ win (st c'.z) n N) :
    lead c n N E ≤ lead c' n N E ⊔ B := le_of_elements_subset₂ fun w hw => by
  obtain ⟨x, hx, rfl⟩ := (mem_lead hE).1 hw
  refine mem_elements_sup_iff_sub.2 ⟨_, (mem_lead hE').2 ⟨x, hx, rfl⟩, ?_⟩
  rw [leadingElement, leadingElement, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ => (ker _).2 (eq_zero_of_mem (c := c') (m := N - i) ?_ ?_)
  · rw [← sub_sub_sub_cancel_left _ _ (x i), map_sub]
    exact Submodule.sub_mem _ (h'.1 _ _ (sub_cellProjection_mem (mem_jetWindow_iff.1 (hE' hx) i)))
      (h.1 _ _ (sub_cellProjection_mem (mem_jetWindow_iff.1 (hE hx) i)))
  · rw [map_sub]
    exact Submodule.sub_mem _ (h.2 _ _ (cellProj_mem_step_neg c _ _)) (h'.2 _ _ (cellProj_mem_step_neg c' _ _))

include rest h in
private theorem length_layer_le (m : ℤ) :
    FiniteLengthSystem.lg (M := M) (st c.z (m + 1) ⊓ st c'.z m) - FiniteLengthSystem.lg (M := M) (st c.z (m + 1) ⊓ st c'.z (m + 1)) ≤
      FiniteLengthSystem.lg (M := M) (st c'.z m ⊓ B) - FiniteLengthSystem.lg (M := M) (st c'.z (m + 1) ⊓ B) := by
  have anti : st c'.z (m + 1) ≤ st c'.z m := st_anti _ (by omega)
  have h₁ : st c.z (m + 1) ⊓ st c'.z m ≤ st c.z (m + 1) ⊓ (st c'.z (m + 1) ⊔ st c'.z m ⊓ B) :=
    le_inf inf_le_left (le_of_elements_subset₂ fun w hw => mem_elements_sup_iff_sub.2 ⟨p w, h.1 _ w hw.1,
      mem_elements_inf₂.2 ⟨Submodule.sub_mem _ hw.2 (elements_mono₃ anti (h.1 _ w hw.1)), rest w⟩⟩)
  have h₂ := ValLat.val_inf_sub_le (L := M.Sub Unit) (st c.z (m + 1))
    (le_sup_left : st c'.z (m + 1) ≤ st c'.z (m + 1) ⊔ st c'.z m ⊓ B)
  have h₃ := FiniteLengthSystem.length_modular₂ (st c'.z (m + 1)) (st c'.z m ⊓ B)
  rw [← inf_assoc, inf_eq_left.2 anti] at h₃
  simp only [FiniteLengthSystem.val_eq_length] at h₂
  linarith [FiniteLengthSystem.length_mono₂ h₁]

include rest h in
private theorem length_window_le : FiniteLengthSystem.lg (M := M) (win (fun m => st c.z m ⊓ st c'.z m) n N ⊓ win (st c.z) n (N + 1)) -
    FiniteLengthSystem.lg (win (fun m => st c.z m ⊓ st c'.z m) n (N + 1)) ≤ FiniteLengthSystem.lg B := by
  let F : ℕ → ℝ := fun i => FiniteLengthSystem.lg (M := M) (st c'.z (N + 1 - i) ⊓ B)
  have tele : ∑ i : Fin n, (F (i + 1) - F i) ≤ FiniteLengthSystem.lg B := by
    rw [Fin.sum_univ_eq_sum_range (fun i => F (i + 1) - F i), Finset.sum_range_sub]
    linarith [FiniteLengthSystem.length_nonneg₃ (M := M) (st c'.z (N + 1 - (0 : ℕ)) ⊓ B),
      FiniteLengthSystem.length_mono₂ (inf_le_right : st c'.z (N + 1 - n) ⊓ B ≤ B)]
  refine le_trans ?_ tele
  rw [win, win, win, directSumSub_inf, length_directSumSub, length_directSumSub, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have anti : st c.z (N - i + 1) ≤ st c.z (N - i) := st_anti _ (by omega)
  simp only [F, Nat.cast_succ, add_sub_add_right_eq_sub]
  simp only [add_sub_right_comm]
  rw [inf_right_comm, inf_eq_right.2 anti]
  exact length_layer_le rest h _

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : Subbundle₂ M)

include hg rest h in
private theorem rk_sub_le (h₀ : (c.R : ℤ) ≤ N) (h₁ : N - n ≤ -c.R) (h₁' : N - n ≤ -c'.R) :
    𝔟.rk - FiniteLengthSystem.lg (lead c (n + 1) N (sec 𝔟 (fun m => st c.z m ⊓ st c'.z m) g (n + 1) N)) ≤ FiniteLengthSystem.lg B := by
  have full := length_sections_sub_eq_rank 𝔟 (fun m => st c.z m ⊓ st c'.z m) hg (N := N) (n := n)
    (by rw [st_eq_bot c.int (by omega), bot_inf_eq]) (by rw [st_eq_top c.int h₁, st_eq_top c'.int h₁', inf_idem])
  have le : win (fun m => st c.z m ⊓ st c'.z m) (n + 1) (N + 1) ≤
      win (fun m => st c.z m ⊓ st c'.z m) (n + 1) N ⊓ win (st c.z) (n + 1) (N + 1) :=
    le_inf (window_succ_le ((st_anti _).inf (st_anti _)) _ _) (window_le_window fun _ => inf_le_left)
  have lip := ValLat.val_inf_sub_le (L := M.Sub (Fin (n + 1))) (𝔟.jet g (n + 1)) le
  rw [length_lead ((sections_le_window _ _).trans (window_le_window fun _ => inf_le_left)), sec, inf_assoc]
  simp only [FiniteLengthSystem.val_eq_length, sec] at lip full
  linarith [length_window_le (n := n + 1) (N := N) rest h]

include hg ker rest h h' in
private theorem rel_gradedFiber_le : ValLat.rel (𝔟.subbundleGradedFiber g c) (𝔟.subbundleGradedFiber g c') ≤ 2 * FiniteLengthSystem.lg B := by
  obtain ⟨N, n, h₀, h₀', h₁, h₁'⟩ : ∃ (N : ℤ) (n : ℕ), c.R ≤ N ∧ c'.R ≤ N ∧ N - n ≤ -c.R ∧ N - n ≤ -c'.R :=
    ⟨c.R + c'.R, 2 * (c.R + c'.R), by omega⟩
  set E := sec 𝔟 (fun m => st c.z m ⊓ st c'.z m) g (n + 1) N
  have hE : E ≤ sec 𝔟 (st c.z) g (n + 1) N := inf_le_inf_left _ (window_le_window fun _ => inf_le_left)
  have hE' : E ≤ sec 𝔟 (st c'.z) g (n + 1) N := inf_le_inf_left _ (window_le_window fun _ => inf_le_right)
  have hS : lead c (n + 1) N E ≤ fibre 𝔟 g c := (lead_mono hE).trans (lead_sec 𝔟 hg h₀ (by omega)).le
  have hS' : lead c (n + 1) N E ≤ fibre 𝔟 g c' ⊔ B :=
    (lead_le_lead ker h h' (hE.trans (sections_le_window _ _)) (hE'.trans (sections_le_window _ _))).trans
      (sup_le_sup_right ((lead_mono hE').trans (lead_sec 𝔟 hg h₀' (by omega)).le) _)
  have first : ValLat.rel (𝔟.subbundleGradedFiber g c) ((swap c).grSub Unit (lead c (n + 1) N E)) ≤ FiniteLengthSystem.lg B := by
    rw [ValLat.rel, gradedFiber_eq_grSub, inf_eq_right.2 ((swap c).grSub_mono _ hS), FiniteLengthSystem.val_eq_length, FiniteLengthSystem.val_eq_length,
      Cells.length_grSub, Cells.length_grSub, length_fibre_cells_eq_rank 𝔟 hg]
    exact rk_sub_le rest h hg 𝔟 h₀ h₁ h₁'
  have second : ValLat.rel ((swap c).grSub Unit (lead c (n + 1) N E)) (𝔟.subbundleGradedFiber g c') ≤ FiniteLengthSystem.lg B := by
    refine (ValLat.rel_mono_left (((swap c).grSub_mono _ hS').trans
      (grSub_le_grSub ker rest h.swap h'.swap le_sup_right)) _).trans ?_
    rw [ValLat.rel, gradedFiber_eq_grSub, inf_eq_right.2 ((swap c').grSub_mono _ le_sup_left), FiniteLengthSystem.val_eq_length,
      FiniteLengthSystem.val_eq_length, Cells.length_grSub, Cells.length_grSub]
    linarith [FiniteLengthSystem.length_modular₂ (fibre 𝔟 g c') B, FiniteLengthSystem.length_nonneg₃ (M := M) (fibre 𝔟 g c' ⊓ B)]
  linarith [ValLat.rel_triangle (𝔟.subbundleGradedFiber g c) ((swap c).grSub Unit (lead c (n + 1) N E)) (𝔟.subbundleGradedFiber g c')]
end Projection

theorem dist_gradedFiber_le₂ {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : Subbundle₂ M) (c c' : Cells M)
    {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, ∀ S ∈ [c.z.step a, c.z'.step a, c'.z.step a, c'.z'.step a], S = (S ⊓ A) ⊔ (S ⊓ B))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    ValLat.d1 (𝔟.subbundleGradedFiber g c) (𝔟.subbundleGradedFiber g c') ≤ 4 * FiniteLengthSystem.lg B := by
  have compl : IsCompl A.el B.el :=
    ⟨Submodule.disjoint_def.2 fun w ha hb => mem_elements_bot₂.1 (elements_mono₃ hAB.inf_eq_bot.le (mem_elements_inf₂.2 ⟨ha, hb⟩)),
      codisjoint_iff_le_sup.2 fun w _ => Submodule.mem_sup.2 (mem_elements_sup₂.1 (elements_mono₃ hAB.sup_eq_top.ge trivial))⟩
  let p := A.el.projection B.el compl
  have ker : ∀ w, w ∈ B.el ↔ p w = 0 := fun w => (Submodule.projection_apply_eq_zero_iff compl).symm
  have rest : ∀ w, w - p w ∈ B.el := Submodule.sub_projection_mem compl
  have carry : ∀ {S S' : M.Sub Unit}, S = (S ⊓ A) ⊔ (S ⊓ B) → S ⊓ A = S' ⊓ A → ∀ w ∈ S.el, p w ∈ S'.el := by
    intro S S' split e w hw
    rw [split] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_elements_sup₂.1 hw
    rw [map_add, (ker b).1 hb.2, add_zero, Submodule.projection_apply_left compl ⟨a, ha.2⟩]
    exact (elements_mono₃ e.le ha).1
  have h₁ : Carry p c c' :=
    ⟨fun m => carry (hs m _ (by simp [st])) (he m).1, fun m => carry (hs m _ (by simp [st])) (he m).2⟩
  have h₂ : Carry p c' c :=
    ⟨fun m => carry (hs m _ (by simp [st])) (he m).1.symm, fun m => carry (hs m _ (by simp [st])) (he m).2.symm⟩
  have h₃ : Carry p c c := ⟨fun m => carry (hs m _ (by simp [st])) rfl, fun m => carry (hs m _ (by simp [st])) rfl⟩
  have h₄ : Carry p c' c' := ⟨fun m => carry (hs m _ (by simp [st])) rfl, fun m => carry (hs m _ (by simp [st])) rfl⟩
  rw [ValLat.d1_eq]
  linarith [rel_gradedFiber_le ker rest h₁ h₄ hg 𝔟, rel_gradedFiber_le ker rest h₂ h₃ hg 𝔟]

end HarderNarasimhan.GradedFiberBundle
end AbcFoundations
