module

public import AbcConjecture.Foundations.HarderNarasimhan.SubbundleGradedFiber.JetTruncation

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard PP PP.Sub
namespace HarderNarasimhan.GradedFiberBundle
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

def ones (K : Type) [Field K] (n : ℕ) : Matrix Unit (Fin n) K := fun _ _ => 1

theorem act_ones {n : ℕ} (x : Fin n → M.W) : act M.W (ones K n) x () = ∑ i, x i := by
  simp only [act_apply, ones, one_smul]

variable (c : Cells M) (n : ℕ) (N : ℤ)

def diag : M.Sub (Fin n) := win (fun m => st c.z m ⊓ st c.z' (-m)) n N

def lead (S : M.Sub (Fin n)) : M.Sub Unit := ((S ⊔ win (st c.z) n (N + 1)) ⊓ diag c n N).map (ones K n)

def leadingElement (x : Fin n → M.W) : M.W := ∑ i : Fin n, pr c (N - i) (x i)

variable {c n N}

theorem cellProj_leadingElement (x : Fin n → M.W) (i : Fin n) : pr c (N - i) (leadingElement c n N x) = pr c (N - i) (x i) := by
  rw [leadingElement, map_sum, Finset.sum_eq_single i (fun k _ hk => cellProj_cellProj_of_ne c (by omega) _) (by simp), cellProj_cellProj_self]

theorem lead_mono {S S' : M.Sub (Fin n)} (h : S ≤ S') : lead c n N S ≤ lead c n N S' :=
  map_mono _ (inf_le_inf_right _ (sup_le_sup_right h _))

private theorem mem_succ {x : Fin n → M.W} :
    x ∈ (win (st c.z) n (N + 1)).1 ↔ ∀ i : Fin n, x i ∈ (st c.z (N - i + 1)).el := by
  simp only [mem_jetWindow_iff, add_sub_right_comm]

private theorem cellProj_eq_of_mem_diag {d : Fin n → M.W} (hd : d ∈ (diag c n N).1) (i : Fin n) :
    pr c (N - i) (d i) = d i := cellProjection_eq_self (mem_jetWindow_iff.1 hd i).1 (mem_jetWindow_iff.1 hd i).2

private theorem cellProj_mem_diag (x : Fin n → M.W) : (fun i : Fin n => pr c (N - i) (x i)) ∈ (diag c n N).1 :=
  mem_jetWindow_iff.2 fun _ => mem_elements_inf₂.2 ⟨proj_mem₂ c _ _, cellProj_mem_step_neg c _ _⟩

variable {S : M.Sub (Fin n)} (hS : S ≤ win (st c.z) n N)
include hS

theorem mem_lead {w : M.W} : w ∈ (lead c n N S).el ↔ ∃ x ∈ S.1, leadingElement c n N x = w := by
  simp only [lead, mem_elements_map, act_ones]
  constructor
  · rintro ⟨d, ⟨hd, hd'⟩, rfl⟩
    obtain ⟨x, hx, t, ht, rfl⟩ := mem_sup.1 hd
    refine ⟨x, hx, Finset.sum_congr rfl fun i _ => ?_⟩
    rw [← cellProj_eq_of_mem_diag hd' i, Pi.add_apply, map_add, mem_st_iff.1 (mem_succ.1 ht i) _ (by omega), add_zero]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨_, ⟨mem_sup.2 ⟨x, hx, _, ?_, add_sub_cancel x _⟩, cellProj_mem_diag x⟩, rfl⟩
    rw [← neg_sub]
    exact Submodule.neg_mem _ (mem_succ.2 fun i => sub_cellProjection_mem (mem_jetWindow_iff.1 (hS hx) i))

theorem length_lead : FiniteLengthSystem.lg (lead c n N S) = FiniteLengthSystem.lg S - FiniteLengthSystem.lg (M := M) (S ⊓ win (st c.z) n (N + 1)) := by
  set P := win (st c.z) n (N + 1)
  have ker : (S ⊔ P) ⊓ diag c n N ⊓ Sub.comap (ones K n) ⊥ = ⊥ := le_bot_iff.1 fun d hd => by
    have h₀ : leadingElement c n N d = 0 := by
      have := congrFun (mem_bot.1 (mem_comap.1 hd.2)) ()
      rw [act_ones] at this
      exact (Finset.sum_congr rfl fun i _ => cellProj_eq_of_mem_diag hd.1.2 i).trans this
    refine mem_bot.2 (funext fun i => ?_)
    rw [← cellProj_eq_of_mem_diag hd.1.2 i, ← cellProj_leadingElement, h₀, map_zero, Pi.zero_apply]
  have disj : (S ⊔ P) ⊓ diag c n N ⊓ P = ⊥ := le_bot_iff.1 fun d hd =>
    mem_bot.2 (funext fun i => eq_zero_of_mem (mem_succ.1 hd.2 i) (mem_jetWindow_iff.1 hd.1.2 i).2)
  have span : (S ⊔ P) ⊓ diag c n N ⊔ P = S ⊔ P := by
    refine le_antisymm (sup_le inf_le_left le_sup_right) (sup_le (fun x hx => ?_) le_sup_right)
    have ht : (x - fun i : Fin n => pr c (N - i) (x i)) ∈ P.1 :=
      mem_succ.2 fun i => sub_cellProjection_mem (mem_jetWindow_iff.1 (hS hx) i)
    refine mem_sup.2 ⟨_, ⟨mem_sup.2 ⟨x, hx, _, P.1.neg_mem ht, ?_⟩, cellProj_mem_diag x⟩, _, ht, add_sub_cancel _ x⟩
    rw [neg_sub, add_sub_cancel]
  have h₁ := FiniteLengthSystem.length_eq_map_add_ker (ones K n) ((S ⊔ P) ⊓ diag c n N)
  have h₂ := FiniteLengthSystem.length_modular₂ ((S ⊔ P) ⊓ diag c n N) P
  have h₃ := FiniteLengthSystem.length_modular₂ S P
  rw [ker, FiniteLengthSystem.length_bot₂] at h₁
  rw [disj, span, FiniteLengthSystem.length_bot₂] at h₂
  rw [lead]
  linarith
omit hS

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : Subbundle₂ M)

def fibre (g : Matrix (Fin 2) (Fin 2) K) (c : Cells M) : M.Sub Unit :=
  lead c (2 * c.R + 1) c.R (sec 𝔟 (st c.z) g (2 * c.R + 1) c.R)

variable (hg : g.det ≠ 0)
include hg

theorem length_fibre_cells_eq_rank (c : Cells M) : FiniteLengthSystem.lg (fibre 𝔟 g c) = 𝔟.rk := by
  rw [fibre, length_lead (sections_le_window _ _), ← length_sections_sub_eq_rank 𝔟 (st c.z) hg (N := c.R) (n := 2 * c.R)
    (st_eq_bot c.int (by omega)) (st_eq_top c.int (by omega)), sec, inf_assoc,
    inf_eq_right.2 (window_succ_le (st_anti _) _ _), sec]

private theorem lead_raise (h : (c.R : ℤ) ≤ N) :
    lead c (n + 1) (N + 1) (sec 𝔟 (st c.z) g (n + 1) (N + 1)) = lead c n N (sec 𝔟 (st c.z) g n N) := by
  have cons : ∀ x : Fin n → M.W, leadingElement c (n + 1) (N + 1) (Fin.cons 0 x) = leadingElement c n N x := fun x => by
    simp [leadingElement, Fin.sum_univ_succ]
  refine Sub.ext fun w => ?_
  rw [mem_iff_mem_elements, mem_iff_mem_elements, mem_lead (sections_le_window _ _), mem_lead (sections_le_window _ _),
    sec_raise 𝔟 _ hg (st_eq_bot c.int (by omega))]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
    exact ⟨x, hx, by rw [← e, act_mulBy_X, cons]⟩
  · rintro ⟨x, hx, e⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← e, act_mulBy_X, cons]⟩

private theorem lead_extend (h : N - n < -c.R) :
    lead c (n + 1) N (sec 𝔟 (st c.z) g (n + 1) N) = lead c n N (sec 𝔟 (st c.z) g n N) := by
  have init : ∀ x : Fin (n + 1) → M.W, leadingElement c (n + 1) N x = leadingElement c n N (act M.W (trunc K n (n + 1)) x) :=
    fun x => by
      rw [act_trunc n.le_succ, leadingElement, Fin.sum_univ_castSucc, Fin.val_last, cellProj_eq_zero_of_gt h, add_zero]
      rfl
  refine Sub.ext fun w => ?_
  rw [mem_iff_mem_elements, mem_iff_mem_elements, mem_lead (sections_le_window _ _), mem_lead (sections_le_window _ _),
    ← sec_extend 𝔟 _ hg (st_eq_top c.int h.le)]
  constructor
  · rintro ⟨x, hx, e⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← e, init]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
    exact ⟨x, hx, by rw [← e, init]⟩

theorem lead_sec (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) : lead c n N (sec 𝔟 (st c.z) g n N) = fibre 𝔟 g c := by
  obtain ⟨a, rfl⟩ := Int.le.dest h₀
  obtain ⟨b, rfl⟩ : ∃ b, n = 2 * c.R + 1 + a + b := ⟨n - (2 * c.R + 1 + a), by omega⟩
  clear h₀ h₁
  induction b with
  | succ b ih => rw [← add_assoc, lead_extend 𝔟 hg (by omega), ih]
  | zero =>
    induction a with
    | zero => simp only [fibre, add_zero, Nat.cast_zero]
    | succ a ih =>
      rw [← ih, ← lead_raise 𝔟 hg (N := c.R + a) (by omega), Nat.cast_succ, add_assoc (c.R : ℤ)]
      rfl

end HarderNarasimhan.GradedFiberBundle
end AbcFoundations
