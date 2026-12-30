module

public import AbcConjecture.Foundations.Models.FiltrationModel
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.InjectiveImageLength

@[expose] public section

noncomputable section
namespace AbcFoundations.Tiling.TensorLength
open PP PP.Sub FiniteLengthSystem
universe u

variable {R : Type} [CommRing R] {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

section Elements
variable {M : PP.{u} R}

theorem mem_tens {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.tens T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr mem_pi (mem_comap.trans ?_)
  rw [act_pick Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact mem_pi

theorem tens_comm (S : M.Sub ι) (T : M.Sub κ) : T.tens S = (S.tens T).comap (sel R (Equiv.prodComm ι κ)) :=
  ext_mem fun _ => mem_tens.trans <| and_comm.trans <| Iff.symm <| mem_comap_selection_iff.trans mem_tens

theorem bot_tens (T : M.Sub κ) : (⊥ : M.Sub ι).tens T = ⊥ :=
  bot_unique fun _ hx => mem_bot.2 <| funext fun p => congrFun (mem_bot.1 ((mem_tens.1 hx).1 p.2)) p.1

open Classical in
def tensOne (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if p.2 = q.2 then t p.1 q.1 else 0

omit [Fintype ι'] in
theorem act_tensOne (t : Matrix ι' ι R) (x : ι × κ → M.W) (p : ι' × κ) :
    act M.W (tensOne κ t) x p = act M.W t (fun i => x (i, p.2)) p.1 := by
  rw [act_apply, act_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single p.2 (fun k _ hk => by simp [tensOne, hk.symm]) (by simp)]
  simp [tensOne]

theorem map_tensOne_map (s : Matrix μ ι' R) (t : Matrix ι' ι R) (X : M.Sub (ι × κ)) :
    (X.map (tensOne κ t)).map (tensOne κ s) = X.map (tensOne κ (s * t)) := by
  have mul : ∀ x : ι × κ → M.W,
      act M.W (tensOne κ s) (act M.W (tensOne κ t) x) = act M.W (tensOne κ (s * t)) x := fun x => by
    funext p
    simp only [act_tensOne, act_mul]
  refine ext_mem fun y => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (mul x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, mul x⟩

theorem map_tens_le (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    (S.tens T).map (tensOne κ t) ≤ (S.map t).tens T := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := mem_tens.1 hx
  simp only [mem_tens, act_tensOne]
  refine ⟨fun k => ⟨_, col k, rfl⟩, fun j => ?_⟩
  rw [show (fun k => act M.W t (fun i => x (i, k)) j) = ∑ i, t j i • fun k => x (i, k) from
    funext fun k => by simp [act_apply]]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (row i)

theorem tens_inf_ker (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    S.tens T ⊓ comap (tensOne κ t) ⊥ = (S ⊓ comap t ⊥).tens T :=
  ext_mem fun x => by
    simp only [mem_inf, mem_tens, mem_comap, mem_bot, funext_iff, act_tensOne, forall_and, Prod.forall,
      Pi.zero_apply]
    rw [forall_comm (α := ι')]
    tauto

theorem map_fromRows_inf_ker [DecidableEq μ] [DecidableEq ι'] (k : Matrix μ ι R) (p : Matrix ι' ι R) (n : M.Sub ι) :
    n.map (Matrix.fromRows k p) ⊓ comap (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R)) ⊥ =
      ((n ⊓ comap k ⊥).map p).map (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) := by
  rw [← map_inf_comap, comap_comap, map_map]
  simp only [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.fromRows_mul]
  have same : ∀ x ∈ (n ⊓ comap k ⊥).1,
      act M.W (Matrix.fromRows k p) x = act M.W (Matrix.fromRows (0 : Matrix μ ι R) p) x := fun x hx => by
    rw [act_fromRows, act_fromRows, act_zero, mem_bot.1 (mem_comap.1 hx.2)]
  exact ext_mem fun y => exists_congr fun x => and_congr_right fun hx => by rw [same x hx]

theorem inf_ker_inf_ker (k : Matrix μ ι R) (p : Matrix ι' ι R) (n : M.Sub ι) :
    n ⊓ comap k ⊥ ⊓ comap p ⊥ = n ⊓ comap (Matrix.fromRows k p) ⊥ :=
  ext_mem fun x => by
    simp only [mem_inf, mem_comap, mem_bot, act_fromRows, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, and_assoc]

theorem ker_lower [DecidableEq ι'] :
    comap (M := M) (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) ⊥ = ⊥ :=
  bot_unique fun x hx => mem_bot.2 <| funext fun i => by
    simpa [act_fromRows] using congrFun (mem_bot.1 (mem_comap.1 hx)) (.inr i)

end Elements

section Lengths
variable {M : FiniteLengthSystem.{u} R}

theorem length_tensor_comm₂ (S : M.Sub ι) (T : M.Sub κ) : lg (M := M) (T.tens S) = lg (M := M) (S.tens T) := by
  rw [tens_comm, length_comap_equiv]

def Prod (T : M.Sub κ) (S : M.Sub ι) : Prop := lg (M := M) (S.tens T) = lg S * lg T

theorem length_tensor_eq_image_add_kernel (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    lg (M := M) (S.tens T) =
      lg (M := M) ((S.tens T).map (tensOne κ t)) + lg (M := M) ((S ⊓ comap t ⊥).tens T) := by
  rw [← tens_inf_ker, ← length_eq_map_add_ker]

theorem length_tensor_le_image_add_kernel (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    lg (M := M) (S.tens T) ≤ lg (M := M) ((S.map t).tens T) + lg (M := M) ((S ⊓ comap t ⊥).tens T) := by
  rw [length_tensor_eq_image_add_kernel t]
  exact add_le_add_left (length_strictMono.monotone (map_tens_le t S T)) _

variable {T : M.Sub κ}

theorem length_map_tensor_eq_mul (t : Matrix ι' ι R) {S : M.Sub ι} (hS : Prod T S) (hK : Prod T (S ⊓ comap t ⊥)) :
    lg (M := M) ((S.tens T).map (tensOne κ t)) = lg (M := M) (S.map t) * lg T := by
  have e := length_tensor_eq_image_add_kernel t S T
  rw [hS, hK, length_eq_map_add_ker t S] at e
  linarith

theorem le_length_tensor_map (t : Matrix ι' ι R) {S : M.Sub ι} (hS : Prod T S) (hK : Prod T (S ⊓ comap t ⊥)) :
    lg (M := M) (S.map t) * lg T ≤ lg (M := M) ((S.map t).tens T) :=
  (length_map_tensor_eq_mul t hS hK).ge.trans (length_strictMono.monotone (map_tens_le t S T))

theorem length_tensor_kernel_le_mul (π : Matrix μ ι' R) (q : Matrix ι' ι R) {n : M.Sub ι} (hn : Prod T n)
    (hK : Prod T (n ⊓ comap (π * q) ⊥)) (hq : Prod T (n.map q)) :
    lg (M := M) ((n.map q ⊓ comap π ⊥).tens T) ≤ lg (M := M) (n.map q ⊓ comap π ⊥) * lg T := by
  have image : lg (M := M) (n.map (π * q)) * lg T ≤ lg (M := M) (((n.map q).tens T).map (tensOne κ π)) := by
    rw [← length_map_tensor_eq_mul _ hn hK, ← map_tensOne_map]
    exact length_strictMono.monotone (PP.Sub.map_mono _ (map_tens_le q n T))
  have e := length_tensor_eq_image_add_kernel π (n.map q) T
  rw [hq, length_eq_map_add_ker π (n.map q), PP.Sub.map_map] at e
  linarith

theorem prod_map_ker {n : M.Sub ι}
    (images : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), Prod T (n.map t))
    (kernels : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), Prod T (n ⊓ comap t ⊥))
    (k : Matrix μ ι R) (p : Matrix ι' ι R) : Prod T ((n ⊓ comap k ⊥).map p) := by
  classical
  refine le_antisymm ?_ (le_length_tensor_map p (kernels k) (by rw [inf_ker_inf_ker]; exact kernels _))
  have hn : Prod T n := by simpa using images (1 : Matrix ι ι R)
  have upper := length_tensor_kernel_le_mul (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R)) (Matrix.fromRows k p) hn
    (kernels _) (images _)
  rw [map_fromRows_inf_ker, length_map_of_ker ker_lower] at upper
  have lower := length_tensor_le_image_add_kernel (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) ((n ⊓ comap k ⊥).map p) T
  rw [ker_lower, inf_bot_eq, bot_tens, length_bot₂, add_zero] at lower
  exact lower.trans upper

end Lengths

end AbcFoundations.Tiling.TensorLength
