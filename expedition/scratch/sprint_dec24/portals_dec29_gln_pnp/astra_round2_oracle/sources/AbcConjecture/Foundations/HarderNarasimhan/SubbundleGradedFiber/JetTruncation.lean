module

public import AbcConjecture.Foundations.HarderNarasimhan.SubbundleGradedFiber.Projections

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard PP PP.Sub
namespace HarderNarasimhan.GradedFiberBundle
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

def win (s : ℤ → M.Sub Unit) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := directSumSub fun i : Fin n => s (N - i)

theorem mem_jetWindow_iff {s : ℤ → M.Sub Unit} {n : ℕ} {N : ℤ} {x : Fin n → M.W} :
    x ∈ (win s n N).1 ↔ ∀ i : Fin n, x i ∈ (s (N - i)).el := mem_directSumSub _ x

theorem window_le_window {s s' : ℤ → M.Sub Unit} {n : ℕ} {N N' : ℤ} (h : ∀ i : ℕ, s (N - i) ≤ s' (N' - i)) :
    win s n N ≤ win s' n N' := directSumSub_mono fun i => h i

theorem window_succ_le {s : ℤ → M.Sub Unit} (hs : Antitone s) (n : ℕ) (N : ℤ) : win s n (N + 1) ≤ win s n N :=
  window_le_window fun _ => hs (by omega)

theorem lattice_eq_window (z : M.F) (R : ℕ) : filtrationLattice z R = win (st z) (2 * R) R := by
  simp only [filtrationLattice, win, st, Int.cast_sub, Int.cast_natCast]

theorem act_mulBy_X {n : ℕ} (x : Fin n → M.W) :
    act M.W (mulBy (X ^ 1 : K[X]) n (n + 1)) x = (Fin.cons 0 x : Fin (n + 1) → M.W) := by
  funext r
  refine Fin.cases ?_ (fun r => ?_) r
  · simp [act_apply, mulBy]
  · simp [act_apply, mulBy, coeff_X_pow, Fin.val_inj]

theorem act_trunc {q q' : ℕ} (h : q ≤ q') (x : Fin q' → M.W) :
    act M.W (trunc K q q') x = fun i => x (Fin.castLE h i) :=
  act_pick (Fin.castLE h) _ (fun k => by simp) (fun k i hi => ite_eq_right fun e => hi (Fin.ext e.symm)) x

theorem act_coord {e : ℕ} (j : Fin e) (x : Fin e → M.W) : act M.W (coord K e j) x () = x j :=
  congrFun (act_pick (fun _ => j) _ (fun k => by simp)
    (fun k i hi => ite_eq_right fun e => hi (Fin.ext e)) x) ()

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : Subbundle₂ M) (s : ℤ → M.Sub Unit) {n : ℕ} {N : ℤ}

def sec (g : Matrix (Fin 2) (Fin 2) K) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := 𝔟.jet g n ⊓ win s n N

theorem sections_le_window : sec 𝔟 s g n N ≤ win s n N := inf_le_right

variable (hg : g.det ≠ 0)
include hg

theorem cons_mem_jet {x : Fin n → M.W} :
    (Fin.cons 0 x : Fin (n + 1) → M.W) ∈ (𝔟.jet g (n + 1)).1 ↔ x ∈ (𝔟.jet g n).1 := by
  rw [← act_mulBy_X, ← mem_comap, 𝔟.jet_comap_pow hg]

theorem sec_raise (h : s (N + 1) = ⊥) :
    sec 𝔟 s g (n + 1) (N + 1) = (sec 𝔟 s g n N).map (mulBy (X ^ 1) n (n + 1)) := by
  have idx : ∀ i : Fin n, N + 1 - (i.succ : ℕ) = N - i := fun i => by simp
  refine Sub.ext fun y => ⟨fun hy => ?_, ?_⟩
  · have h₀ : y 0 = 0 := by simpa [h, mem_elements_bot₂] using mem_jetWindow_iff.1 hy.2 0
    have e : (Fin.cons 0 (Fin.tail y) : Fin (n + 1) → M.W) = y := by rw [← h₀, Fin.cons_self_tail]
    refine ⟨Fin.tail y, ⟨(cons_mem_jet 𝔟 hg).1 (e.symm ▸ hy.1), mem_jetWindow_iff.2 fun i => ?_⟩, (act_mulBy_X _).trans e⟩
    rw [← idx]
    exact mem_jetWindow_iff.1 hy.2 i.succ
  · rintro ⟨x, hx, rfl⟩
    rw [act_mulBy_X]
    refine ⟨(cons_mem_jet 𝔟 hg).2 hx.1, mem_jetWindow_iff.2 fun i => Fin.cases (Submodule.zero_mem _) (fun i => ?_) i⟩
    rw [idx]
    exact mem_jetWindow_iff.1 hx.2 i

theorem sec_extend (h : s (N - n) = ⊤) :
    (sec 𝔟 s g (n + 1) N).map (trunc K n (n + 1)) = sec 𝔟 s g n N := by
  have e : win s (n + 1) N = (win s n N).comap (trunc K n (n + 1)) := Sub.ext fun x => by
    rw [mem_comap, act_trunc n.le_succ, mem_jetWindow_iff, mem_jetWindow_iff, Fin.forall_fin_succ']
    simp only [Fin.val_last, h, mem_elements_top₂, and_true]
    rfl
  rw [sec, e, map_inf_comap, 𝔟.jet_trunc hg n.le_succ, sec]

theorem length_sections_raise (h : s (N + 1) = ⊥) : FiniteLengthSystem.lg (sec 𝔟 s g (n + 1) (N + 1)) = FiniteLengthSystem.lg (sec 𝔟 s g n N) := by
  rw [sec_raise 𝔟 s hg h, FiniteLengthSystem.length_eq_map_add_ker (mulBy (X ^ 1) n (n + 1)) (sec 𝔟 s g n N),
    comap_mulBy_bot (by simp) n 1 (by simp), inf_bot_eq, FiniteLengthSystem.length_bot₂, add_zero]

theorem length_sections_extend (h : s (N - n) = ⊤) : FiniteLengthSystem.lg (sec 𝔟 s g (n + 1) N) = FiniteLengthSystem.lg (sec 𝔟 s g n N) + 𝔟.rk := by
  have ker : Sub.comap (trunc K n (n + 1)) (⊥ : M.Sub (Fin n)) ≤ win s (n + 1) N := fun x hx => by
    rw [mem_comap, act_trunc n.le_succ, mem_bot] at hx
    refine mem_jetWindow_iff.2 fun i => Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.val_last, h, mem_elements_top₂]
    · exact (show x i.castSucc = 0 from congrFun hx i) ▸ Submodule.zero_mem _
  have h₁ := FiniteLengthSystem.length_eq_map_add_ker (trunc K n (n + 1)) (sec 𝔟 s g (n + 1) N)
  have h₂ := FiniteLengthSystem.length_eq_map_add_ker (trunc K n (n + 1)) (𝔟.jet g (n + 1))
  rw [sec_extend 𝔟 s hg h, sec, inf_assoc, inf_eq_right.2 ker] at h₁
  rw [𝔟.jet_trunc hg n.le_succ, 𝔟.length_jet hg, 𝔟.length_jet hg] at h₂
  push_cast at h₂
  rw [sec]
  linarith

theorem length_sections_sub_eq_rank (h₀ : s (N + 1) = ⊥) (h₁ : s (N - n) = ⊤) :
    FiniteLengthSystem.lg (sec 𝔟 s g (n + 1) N) - FiniteLengthSystem.lg (sec 𝔟 s g (n + 1) (N + 1)) = 𝔟.rk := by
  rw [length_sections_raise 𝔟 s hg h₀, length_sections_extend 𝔟 s hg h₁, add_sub_cancel_left]

end HarderNarasimhan.GradedFiberBundle
end AbcFoundations
