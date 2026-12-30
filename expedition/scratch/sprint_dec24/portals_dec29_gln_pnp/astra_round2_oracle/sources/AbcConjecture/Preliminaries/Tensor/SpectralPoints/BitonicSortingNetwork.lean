module
public import AbcConjecture.Preliminaries.Tensor.SortingNetworks.Statements
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace SpectralPoints.BitonicSorter
open SortingNetworks
set_option linter.unusedSectionVars false

abbrev ComparatorLayer (u : ℕ) := List (Bits u × Fin u)
def cs {u} (b : ZMod 2) (p : Bits u) : Bits (u + 1) := Fin.cons b p
def lift {u} (L : ComparatorLayer u) : ComparatorLayer (u + 1) := L.map fun l => (cs 0 l.1, l.2.succ)
def merge : ∀ u, ComparatorLayer u
  | 0 => []
  | u + 1 => (cs 1 0, 0) :: lift (merge u)
def sort : ∀ u, ComparatorLayer u
  | 0 => []
  | u + 1 => lift (sort u) ++ (cs 1 1, 0) :: lift (merge u)
def flips : ∀ u, ComparatorLayer u
  | 0 => []
  | u + 1 => (cs 1 1, 0) :: lift (flips u)
def val : ∀ {u}, Bits u → ℕ
  | 0, _ => 0
  | u + 1, p => (p 0).val * 2 ^ u + val (Fin.tail p)

variable {u : ℕ} {α β : Type} [LinearOrder α] [LinearOrder β] {key : α → β}
lemma cs_add (a b) (p q : Bits u) : cs a p + cs b q = cs (a + b) (p + q) := by
  ext i; cases i using Fin.cases <;> rfl
lemma all_cs {P : Bits (u + 1) → Prop} (h0 : ∀ p, P (cs 0 p)) (h1 : ∀ p, P (cs 1 p)) (p) : P p := by
  have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rw [← Fin.cons_self_tail p]
  rcases this (p 0) with e | e <;> rw [e]; exacts [h0 _, h1 _]
lemma val_cons_zero (p : Bits u) : val (cs 0 p) = val p := by simp [val, cs]
lemma val1 (p : Bits u) : val (cs 1 p) = 2 ^ u + val p := by simp [val, cs, ZMod.val_one]
lemma z11 : (1 + 1 : ZMod 2) = 0 := by decide
lemma val_one (p : Bits u) : val (p + 1) + val p + 1 = 2 ^ u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    have e : (1 : Bits (u + 1)) = cs 1 1 := by ext i; cases i using Fin.cases <;> rfl
    induction p using all_cs <;> simp only [e, cs_add, z11, zero_add, val_cons_zero, val1, pow_succ] <;>
      grind
lemma val_zero : val (0 : Bits u) = 0 := by
  induction u with
  | zero => rfl
  | succ u ih => simp only [val, Pi.zero_apply, ZMod.val_zero, zero_mul, zero_add]; exact ih

noncomputable def run : ComparatorLayer u → (Bits u → α) → Bits u → α
  | [], it => it
  | l :: L, it => run L (cmpStep l it)
lemma run_app (L L' : ComparatorLayer u) (it : Bits u → α) : run (L ++ L') it = run L' (run L it) := by
  induction L generalizing it <;> simp [run, *]
lemma pass_app (L L' : ComparatorLayer u) (it : Bits u → α) (h : Pass key (L ++ L') it) :
    Pass key L' (run L it) := by
  induction L generalizing it with
  | nil => exact h
  | cons l L ih => exact ih _ h.2
lemma step_lift (l : Bits u × Fin u) (it : Bits (u + 1) → α) (b) :
    (fun p => cmpStep (cs 0 l.1, l.2.succ) it (cs b p)) = cmpStep l fun p => it (cs b p) := by
  ext p; simp only [cmpStep, cs_add, add_zero]; rfl
lemma run_lift (L : ComparatorLayer u) (it : Bits (u + 1) → α) (b p) :
    run (lift L) it (cs b p) = run L (fun p => it (cs b p)) p := by
  induction L generalizing it with
  | nil => rfl
  | cons l L ih => rw [run, ← step_lift]; exact ih _
lemma pass_lift (L : ComparatorLayer u) (it : Bits (u + 1) → α) (b) (h : Pass key (lift L) it) :
    Pass key L fun p => it (cs b p) := by
  induction L generalizing it with
  | nil => trivial
  | cons l L ih =>
    exact ⟨fun p => by simpa only [cs_add, add_zero] using h.1 (cs b p), step_lift l it b ▸ ih _ h.2⟩
lemma step0 (x p : Bits u) (it : Bits (u + 1) → α) :
    cmpStep (cs 1 x, 0) it (cs 0 p) = min (it (cs 0 p)) (it (cs 1 (p + x))) := by
  simp only [cmpStep, cs_add, zero_add]; exact if_pos rfl
lemma step1 (x p : Bits u) (it : Bits (u + 1) → α) :
    cmpStep (cs 1 x, 0) it (cs 1 p) = max (it (cs 1 p)) (it (cs 0 (p + x))) := by
  simp only [cmpStep, cs_add, z11]; exact if_neg (one_ne_zero (α := ZMod 2))

lemma step_mem (l) (it : Bits u → α) (p) : ∃ q, cmpStep l it p = it q := by
  unfold cmpStep; split_ifs
  exacts [(min_choice ..).elim (⟨_, ·⟩) (⟨_, ·⟩), (max_choice ..).elim (⟨_, ·⟩) (⟨_, ·⟩)]
lemma run_mem (L : ComparatorLayer u) (it : Bits u → α) (p) : ∃ q, run L it p = it q := by
  induction L generalizing it with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih => obtain ⟨q, e⟩ := ih (cmpStep l it); exact (step_mem l it q).imp fun _ => e.trans
lemma mem_run (L : ComparatorLayer u) (hL : ∀ l ∈ L, l.1 l.2 = 1) (it : Bits u → α) (p) :
    ∃ q, it p = run L it q := by
  induction L generalizing it p with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih =>
    obtain ⟨q, e⟩ : ∃ q, it p = cmpStep l it q := by
      have e : p + l.1 + l.1 = p := by ext; simp [add_assoc, CharTwo.add_self_eq_zero]
      have : ∀ a : ZMod 2, a + 1 = 0 ↔ ¬ a = 0 := by decide
      by_contra hc
      have h1 := not_exists.1 hc p; have h2 := not_exists.1 hc (p + l.1)
      simp only [cmpStep, e, Pi.add_apply, hL l (by simp), this] at h1 h2
      grind
    exact e ▸ ih (fun l h => hL l (by simp [h])) _ q

def Sorted (it : Bits u → α) : Prop := ∀ p q, val p ≤ val q → it p ≤ it q
def Bit (it : Bits u → α) : Prop := ∀ t, ∃ a b, (∀ p, t ≤ it p ↔ a ≤ val p ∧ val p < b) ∨
  ∀ p, t ≤ it p ↔ ¬ (a ≤ val p ∧ val p < b)

lemma join {L : ComparatorLayer u} (ih : ∀ it : Bits u → α, Bit it → Sorted (run L it)) (it : Bits (u + 1) → α)
    (h0 : Bit fun p => it (cs 0 p)) (h1 : Bit fun p => it (cs 1 p))
    (h : ∀ t p q, t ≤ it (cs 0 p) → t ≤ it (cs 1 q)) : Sorted (run (lift L) it) := by
  intro p q
  induction p using all_cs with
  | h0 p =>
    induction q using all_cs with
    | h0 q => simpa only [val_cons_zero, run_lift] using ih _ h0 p q
    | h1 q =>
      obtain ⟨_, e⟩ := run_mem L (fun p => it (cs 0 p)) p
      obtain ⟨_, e'⟩ := run_mem L (fun p => it (cs 1 p)) q
      rw [run_lift, run_lift, e, e']; exact fun _ => h _ _ _ le_rfl
  | h1 p =>
    induction q using all_cs with
    | h0 q => rw [val_cons_zero, val1]; have := val_one q; omega
    | h1 q => simpa only [val1, run_lift, add_le_add_iff_left] using ih _ h1 p q

lemma merge_correct (u) : ∀ it : Bits u → α, Bit it → Sorted (run (merge u) it) := by
  induction u with
  | zero => exact fun it _ p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it h
    have key : ∀ a b, ∃ a' b', (∀ v < 2 ^ u, (a ≤ v ∧ v < b ∨ a ≤ 2 ^ u + v ∧ 2 ^ u + v < b) ↔
        a' ≤ v ∧ v < b') ∨ ∀ v < 2 ^ u, (a ≤ v ∧ v < b ∨ a ≤ 2 ^ u + v ∧ 2 ^ u + v < b) ↔
        ¬ (a' ≤ v ∧ v < b') := fun a b => by
      by_cases 2 ^ u ≤ a
      · exact ⟨a - 2 ^ u, b - 2 ^ u, Or.inl (by omega)⟩
      by_cases b ≤ 2 ^ u
      · exact ⟨a, b, Or.inl (by omega)⟩
      · exact ⟨b - 2 ^ u, a, Or.inr (by omega)⟩
    have lt : ∀ p : Bits u, val p < 2 ^ u := fun p => by have := val_one p; omega
    refine join ih _ (fun t => ?_) (fun t => ?_) fun t p q => ?_ <;>
      obtain ⟨a, b, H | H⟩ := h t <;>
      simp only [step0, step1, add_zero, le_min_iff, le_max_iff, H, val_cons_zero, val1]
    · exact ⟨a, b - 2 ^ u, Or.inl fun p => by have := lt p; omega⟩
    · obtain ⟨a', b', e⟩ := key a b
      exact ⟨a', b', e.symm.imp (fun e p => by have := e _ (lt p); omega)
        fun e p => by have := e _ (lt p); omega⟩
    · obtain ⟨a', b', e⟩ := key a b
      exact ⟨a', b', e.imp (fun e p => by have := e _ (lt p); omega)
        fun e p => by have := e _ (lt p); omega⟩
    · exact ⟨a, b - 2 ^ u, Or.inr fun p => by have := lt p; omega⟩
    all_goals have := lt p; have := lt q; omega

lemma Sorted.thr {it : Bits u → α} (h : Sorted it) (t : α) : ∃ a, ∀ p, t ≤ it p ↔ a ≤ val p := by
  classical
  by_cases e : ∃ n p, val p = n ∧ t ≤ it p
  · obtain ⟨q, e1, e2⟩ := Nat.find_spec e
    exact ⟨_, fun p => ⟨fun h => Nat.find_min' e ⟨p, rfl, h⟩, fun H => e2.trans (h _ _ (e1 ▸ H))⟩⟩
  · exact ⟨2 ^ u, fun p => iff_of_false (fun h => e ⟨_, p, rfl, h⟩) (by have := val_one p; omega)⟩

lemma sorted_run_sort (u) : ∀ it : Bits u → α, Sorted (run (sort u) it) := by
  induction u with
  | zero => exact fun it p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it
    rw [sort, run_app]
    refine join (merge_correct u) _ (fun t => ?_) (fun t => ?_) fun t p q => ?_ <;>
      obtain ⟨a, A⟩ := (ih fun p => it (cs 0 p)).thr t <;>
      obtain ⟨b, B⟩ := (ih fun p => it (cs 1 p)).thr t <;>
      simp only [step0, step1, le_min_iff, le_max_iff, run_lift, A, B]
    · exact ⟨a, 2 ^ u - b, Or.inl fun p => by have := val_one p; omega⟩
    · exact ⟨2 ^ u - a, b, Or.inr fun p => by have := val_one p; omega⟩
    · have := val_one p; have := val_one q; omega

lemma eq_of_key_eq_of_pass_flips (hk : Monotone key) (u) : ∀ it : Bits u → α, Sorted it → Pass key (flips u) it →
    ∀ p q, key (it p) = key (it q) → it p = it q := by
  induction u with
  | zero => exact fun it _ _ p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    rintro it h ⟨h1, h2⟩
    have le : ∀ p q, it (cs 0 p) ≤ it (cs 1 q) := fun p q => h _ _ (by
      rw [val_cons_zero, val1]; have := val_one p; omega)
    rw [show cmpStep (cs 1 1, 0) it = it from funext (all_cs (fun p => by rw [step0, min_eq_left (le ..)])
      fun p => by rw [step1, max_eq_left (le ..)])] at h2
    have g0 := ih _ (fun p q e => h _ _ (by rwa [val_cons_zero, val_cons_zero])) (pass_lift _ _ 0 h2)
    have g1 := ih _ (fun p q e => h _ _ (by rw [val1, val1]; omega)) (pass_lift _ _ 1 h2)
    have cr : ∀ p q, key (it (cs 0 p)) = key (it (cs 1 q)) → it (cs 0 p) = it (cs 1 q) :=
      fun p q e => by
        have a := hk (h (cs 0 p) (cs 0 (0 + 1)) (by
          rw [val_cons_zero, val_cons_zero]; have := val_one p; have := val_one (0 : Bits u); rw [val_zero] at this
          omega))
        have b := hk (le (0 + 1) 0)
        have c := hk (h (cs 1 0) (cs 1 q) (by rw [val1, val1, val_zero]; omega))
        have d := h1 (cs 1 0)
        simp only [cs_add, z11] at d
        exact (g0 _ _ (by order)).trans ((d (by order)).symm.trans (g1 _ _ (by order)))
    exact all_cs (fun p => all_cs (g0 p) (cr p)) fun p =>
      all_cs (fun q e => (cr q p e.symm).symm) (g1 p)

theorem sorter : SortingNetworks.BitonicSortingNetwork := by
  intro u
  have lm : ∀ u, (merge u).length = u := fun u => by induction u <;> simp [merge, lift, *]
  have lf : ∀ u, (flips u).length = u := fun u => by induction u <;> simp [flips, lift, *]
  have ls : ∀ u, (sort u).length ≤ u ^ 2 := fun u => by
    induction u <;> simp [sort, lift, lm]; nlinarith
  have vl : ∀ {u} {L : ComparatorLayer u}, (∀ l ∈ L, l.1 l.2 = 1) → ∀ l ∈ lift L, l.1 l.2 = 1 := fun h l hl => by
    obtain ⟨l, h2, rfl⟩ := List.mem_map.1 hl; exact h l h2
  have vm : ∀ u, ∀ l ∈ merge u, l.1 l.2 = 1 := fun u => by
    induction u with
    | zero => simp [merge]
    | succ u ih => exact List.forall_mem_cons.2 ⟨rfl, vl ih⟩
  have vs : ∀ u, ∀ l ∈ sort u, l.1 l.2 = 1 := fun u => by
    induction u with
    | zero => simp [sort]
    | succ u ih => exact List.forall_mem_append.2 ⟨vl ih, List.forall_mem_cons.2 ⟨rfl, vl (vm u)⟩⟩
  refine ⟨sort u ++ flips u, by rw [List.length_append, lf]; nlinarith [ls u],
    fun α β _ _ key hk it => ⟨fun h p q => ?_, ?_⟩⟩
  · obtain ⟨p, e⟩ := mem_run _ (vs u) it p; obtain ⟨q, e'⟩ := mem_run _ (vs u) it q
    rw [e, e']; exact eq_of_key_eq_of_pass_flips hk u _ (sorted_run_sort u it) (pass_app _ _ _ h) p q
  · induction sort u ++ flips u generalizing it with
    | nil => exact fun _ => trivial
    | cons l L ih =>
      refine fun h => ⟨fun p => h _ _, ih _ fun p q => ?_⟩
      obtain ⟨p, e⟩ := step_mem l it p; obtain ⟨q, e'⟩ := step_mem l it q
      rw [e, e']; exact h p q

end SpectralPoints.BitonicSorter
