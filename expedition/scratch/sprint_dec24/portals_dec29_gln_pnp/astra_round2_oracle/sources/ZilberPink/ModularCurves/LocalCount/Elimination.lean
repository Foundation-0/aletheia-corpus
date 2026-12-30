import Mathlib
import ZilberPink.ModularCurves.LocalCount.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.H.CoordinateElimination

open Finset

noncomputable section

variable {n : ℕ} (τ : ℂ → Fin n → ℂ) (Sg : Finset ℂ) (x : ℂ → Fin 8 → ℤ)

theorem gen_mem {D E : ℕ} {S' : Finset (Fin n)} (β : Fin 8 → ℕ)
    (hβ : β ∈ Finset.Nat.antidiagonalTuple 8 D) (a : Fin n → ℕ) (ha : ∀ k, k ∉ S' → a k = 0)
    (hE : ∀ k, a k ≤ E) : (fun u : Sg => mono τ x β a (u : ℂ)) ∈ FSp τ Sg x D E S' :=
  Submodule.subset_span ⟨β, hβ, a, ha, hE, rfl⟩

theorem mem_FSp_of_degree_eq {D E D' E' : ℕ} {S' : Finset (Fin n)} {f : Sg → ℂ}
    (h : f ∈ FSp τ Sg x D E S') (hD : D = D') (hE : E = E') : f ∈ FSp τ Sg x D' E' S' :=
  hD ▸ hE ▸ h

theorem mono_mul (β β' : Fin 8 → ℕ) (a a' : Fin n → ℕ) (u : ℂ) :
    mono τ x β a u * mono τ x β' a' u = mono τ x (β + β') (a + a') u := by
  simp only [mono, intMonomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

theorem mul_mem_FSp {D E D' E' : ℕ} {S' : Finset (Fin n)} {f g : Sg → ℂ}
    (hf : f ∈ FSp τ Sg x D E S') (hg : g ∈ FSp τ Sg x D' E' S') :
    f * g ∈ FSp τ Sg x (D + D') (E + E') S' := by
  have key : FSp τ Sg x D E S' * FSp τ Sg x D' E' S' ≤ FSp τ Sg x (D + D') (E + E') S' := by
    unfold FSp
    rw [Submodule.span_mul_span]
    apply Submodule.span_le.2
    rintro _ ⟨f, ⟨β, hβ, a, ha, haE, rfl⟩, g, ⟨β', hβ', a', ha', haE', rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨β + β', ?_, a + a', ?_, ?_, ?_⟩
    · rw [Finset.Nat.mem_antidiagonalTuple] at hβ hβ' ⊢
      simp [Finset.sum_add_distrib, hβ, hβ']
    · intro k hk
      simp [ha k hk, ha' k hk]
    · intro k
      exact Nat.add_le_add (haE k) (haE' k)
    · funext u
      exact mono_mul τ x β β' a a' u
  exact key (Submodule.mul_mem_mul hf hg)

theorem one_mem {S' : Finset (Fin n)} : (1 : Sg → ℂ) ∈ FSp τ Sg x 0 0 S' := by
  have h := gen_mem τ Sg x (S' := S') (D := 0) (E := 0) (0 : Fin 8 → ℕ) (by simp [Finset.Nat.mem_antidiagonalTuple]) 0 (fun _ _ => rfl)
    (fun _ => le_refl _)
  convert h using 1
  funext u
  simp [mono, intMonomial]

theorem pow_mem {S' : Finset (Fin n)} {p : Sg → ℂ} (hp : p ∈ FSp τ Sg x 1 1 S') (m : ℕ) :
    p ^ m ∈ FSp τ Sg x m m S' := by
  induction m with
  | zero => simpa using one_mem τ Sg x
  | succ m ih =>
    rw [pow_succ]
    exact mul_mem_FSp τ Sg x ih hp

theorem x_mem {E : ℕ} {S' : Finset (Fin n)} (j : Fin 8) :
    (fun u : Sg => ((x u j : ℤ) : ℂ)) ∈ FSp τ Sg x 1 E S' := by
  have h := gen_mem τ Sg x (S' := S') (D := 1) (E := E) (Pi.single j 1) (by simp [Finset.Nat.mem_antidiagonalTuple]) 0 (fun _ _ => rfl)
    (fun _ => Nat.zero_le _)
  convert h using 1
  funext u
  simp [mono, intMonomial, Pi.single_apply]

theorem xt_mem {S' : Finset (Fin n)} (j : Fin 8) (k : Fin n) (hk : k ∈ S') :
    (fun u : Sg => ((x u j : ℤ) : ℂ) * τ u k) ∈ FSp τ Sg x 1 1 S' := by
  have h := gen_mem τ Sg x (S' := S') (D := 1) (E := 1) (Pi.single j 1) (by simp [Finset.Nat.mem_antidiagonalTuple]) (Pi.single k 1)
    (fun l hl => by
      have : l ≠ k := fun h => hl (h ▸ hk)
      simp [this])
    (fun l => by
      by_cases hl : l = k
      · subst hl; simp
      · simp [hl])
  convert h using 1
  funext u
  simp [mono, intMonomial, Pi.single_apply]

theorem coord_mul_mem_FSp {S' : Finset (Fin n)} (j : Fin 8) (k : Fin n)
    (hk : k ∈ S' ∨ ∃ w : ℂ, ∀ u ∈ Sg, τ u k = w) :
    (fun u : Sg => ((x u j : ℤ) : ℂ) * τ u k) ∈ FSp τ Sg x 1 1 S' := by
  rcases hk with hk | ⟨w, hw⟩
  · exact xt_mem τ Sg x j k hk
  · have h := Submodule.smul_mem _ w (x_mem τ Sg x (E := 1) (S' := S') j)
    convert h using 1
    funext u
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hw u u.2, mul_comm]

theorem mono_split (β : Fin 8 → ℕ) (a : Fin n → ℕ) (v : Fin n) (u : ℂ) :
    mono τ x β a u = mono τ x β (Function.update a v 0) u * τ u v ^ (a v) := by
  unfold mono
  rw [Fintype.prod_eq_mul_prod_compl v (fun k => τ u k ^ a k),
    Fintype.prod_eq_mul_prod_compl v (fun k => τ u k ^ Function.update a v 0 k)]
  have h : ∏ k ∈ ({v}ᶜ : Finset (Fin n)), τ u k ^ Function.update a v 0 k =
      ∏ k ∈ ({v}ᶜ : Finset (Fin n)), τ u k ^ a k := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (by simpa using hk)]
  rw [h]
  simp only [Function.update_self, pow_zero, one_mul]
  ring

theorem pow_split {S' : Finset (Fin n)} (v : Fin n) {p p' p'' : Sg → ℂ}
    (hp : p ∈ FSp τ Sg x 1 1 S') (hp' : p' ∈ FSp τ Sg x 1 1 S') (hp'' : p'' ∈ FSp τ Sg x 1 1 S')
    (hrel : ∀ u : Sg, p u * τ u v ^ 2 = p' u * τ u v + p'' u) (m : ℕ) :
    ∃ A ∈ FSp τ Sg x m m S', ∃ B ∈ FSp τ Sg x m m S',
      ∀ u : Sg, p u ^ m * τ u v ^ m = A u + B u * τ u v := by
  induction m with
  | zero =>
    refine ⟨1, one_mem τ Sg x, 0, Submodule.zero_mem _, fun u => ?_⟩
    simp
  | succ m ih =>
    obtain ⟨A, hA, B, hB, hAB⟩ := ih
    refine ⟨B * p'', mul_mem_FSp τ Sg x hB hp'', A * p + B * p',
      Submodule.add_mem _ (mul_mem_FSp τ Sg x hA hp) (mul_mem_FSp τ Sg x hB hp'), fun u => ?_⟩
    simp only [Pi.mul_apply, Pi.add_apply]
    linear_combination (p u * τ u v) * hAB u + B u * hrel u

theorem finrank_le_two (V W : Submodule ℂ (Sg → ℂ)) (c vf : Sg → ℂ) (hc : ∀ u, c u ≠ 0)
    (h : V.map (LinearMap.mulLeft ℂ c) ≤ W ⊔ W.map (LinearMap.mulLeft ℂ vf)) :
    Module.finrank ℂ V ≤ 2 * Module.finrank ℂ W := by
  have hinj : Function.Injective (LinearMap.mulLeft ℂ c) := by
    intro f g hfg
    funext u
    have := congrFun hfg u
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply] at this
    exact mul_left_cancel₀ (hc u) this
  rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj V)]
  calc Module.finrank ℂ (V.map (LinearMap.mulLeft ℂ c))
      ≤ Module.finrank ℂ ↥(W ⊔ W.map (LinearMap.mulLeft ℂ vf)) := Submodule.finrank_mono h
    _ ≤ Module.finrank ℂ W + Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ vf)) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ Module.finrank ℂ W + Module.finrank ℂ W :=
        Nat.add_le_add_left (Submodule.finrank_map_le _ _) _
    _ = 2 * Module.finrank ℂ W := by ring

theorem finrank_le_sum {ι : Type} [DecidableEq ι] (s : Finset ι) (N : ι → Submodule ℂ (Sg → ℂ)) :
    ∀ V : Submodule ℂ (Sg → ℂ), V ≤ ⨆ i ∈ s, N i →
      Module.finrank ℂ V ≤ ∑ i ∈ s, Module.finrank ℂ (N i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro V hV
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, le_bot_iff] at hV
    subst hV
    simp
  | insert a s ha ih =>
    intro V hV
    rw [Finset.iSup_insert] at hV
    rw [Finset.sum_insert ha]
    calc Module.finrank ℂ V ≤ Module.finrank ℂ ↥(N a ⊔ ⨆ i ∈ s, N i) := Submodule.finrank_mono hV
      _ ≤ Module.finrank ℂ (N a) + Module.finrank ℂ ↥(⨆ i ∈ s, N i) :=
          Submodule.finrank_add_le_finrank_add_finrank _ _
      _ ≤ _ := Nat.add_le_add_left (ih _ le_rfl) _

theorem finrank_FSp_le_pow_mul_finrank (D E : ℕ) (S' : Finset (Fin n)) :
    Module.finrank ℂ (FSp τ Sg x D E S') ≤
      (E + 1) ^ S'.card * Module.finrank ℂ (FSp τ Sg x D 0 ∅) := by
  classical
  let A : Finset (Fin n → ℕ) :=
    Fintype.piFinset (fun k => if k ∈ S' then Finset.range (E + 1) else {0})
  let N : (Fin n → ℕ) → Submodule ℂ (Sg → ℂ) := fun a =>
    (FSp τ Sg x D 0 ∅).map (LinearMap.mulLeft ℂ (fun u : Sg => ∏ k, τ u k ^ a k))
  have hle : FSp τ Sg x D E S' ≤ ⨆ a ∈ A, N a := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨β, hβ, a, ha, haE, rfl⟩
    have haA : a ∈ A := by
      rw [Fintype.mem_piFinset]
      intro k
      by_cases hk : k ∈ S'
      · simp only [hk, if_true, Finset.mem_range]
        exact Nat.lt_succ_of_le (haE k)
      · simp only [hk, if_false, Finset.mem_singleton]
        exact ha k hk
    refine Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem haA ?_)
    refine ⟨fun u : Sg => mono τ x β 0 (u : ℂ),
      gen_mem τ Sg x β hβ 0 (fun _ _ => rfl) (fun _ => le_refl _), ?_⟩
    funext u
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, mono, Pi.zero_apply, pow_zero,
      Finset.prod_const_one, mul_one]
    ring
  calc Module.finrank ℂ (FSp τ Sg x D E S') ≤ ∑ a ∈ A, Module.finrank ℂ (N a) :=
        finrank_le_sum Sg A N _ hle
    _ ≤ ∑ _a ∈ A, Module.finrank ℂ (FSp τ Sg x D 0 ∅) :=
        Finset.sum_le_sum (fun a _ => Submodule.finrank_map_le _ _)
    _ = A.card * Module.finrank ℂ (FSp τ Sg x D 0 ∅) := by rw [Finset.sum_const, smul_eq_mul]
    _ = (E + 1) ^ S'.card * Module.finrank ℂ (FSp τ Sg x D 0 ∅) := by
        congr 1
        rw [Fintype.card_piFinset]
        have hc : ∀ k, (if k ∈ S' then Finset.range (E + 1) else ({0} : Finset ℕ)).card =
            if k ∈ S' then E + 1 else 1 := by
          intro k
          split_ifs <;> simp
        simp only [hc]
        rw [Fintype.prod_ite_mem, Finset.prod_const]

theorem lin_zero (a b : ℤ) (t : ℂ) (ht : 0 < t.im) (h : (a : ℂ) * t + b = 0) : a = 0 ∧ b = 0 := by
  have him : (a : ℝ) * t.im = 0 := by simpa using congrArg Complex.im h
  have ha : a = 0 := by
    rcases mul_eq_zero.1 him with h1 | h1
    · exact_mod_cast h1
    · linarith
  subst ha
  refine ⟨rfl, ?_⟩
  simpa using h

end

end ZilberPinkModularCurves.H.CoordinateElimination

namespace ZilberPinkModularCurves.H

open ZilberPinkModularCurves.H.CoordinateElimination

theorem quadraticEliminationRank_holds : QuadraticEliminationRank := by
  intro n τ Sg x S' v D E hq
  obtain ⟨p, p', p'', hp, hp', hp'', hne, hrel⟩ := hq
  refine finrank_le_two Sg _ (FSp τ Sg x (D + E) (2 * E) S') (p ^ E) (fun u : Sg => τ u v)
    (fun u => pow_ne_zero _ (hne u)) ?_
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨β, hβ, a, ha, haE, rfl⟩
  obtain ⟨A, hA, B, hB, hAB⟩ := pow_split τ Sg x v hp hp' hp'' hrel (a v)
  have hm : a v ≤ E := haE v
  set g' : Sg → ℂ := fun u => mono τ x β (Function.update a v 0) (u : ℂ) with hg'
  have hg'mem : g' ∈ FSp τ Sg x D E S' := by
    refine gen_mem τ Sg x β hβ _ (fun k hk => ?_) (fun k => ?_)
    · by_cases hkv : k = v
      · subst hkv; simp
      · rw [Function.update_of_ne hkv]
        exact ha k (by simp [hkv, hk])
    · by_cases hkv : k = v
      · subst hkv; simp
      · rw [Function.update_of_ne hkv]; exact haE k
  have hpE := pow_mem τ Sg x hp (E - a v)
  have h1 : g' * p ^ (E - a v) * A ∈ FSp τ Sg x (D + E) (2 * E) S' :=
    mem_FSp_of_degree_eq τ Sg x (mul_mem_FSp τ Sg x (mul_mem_FSp τ Sg x hg'mem hpE) hA) (by omega) (by omega)
  have h2 : g' * p ^ (E - a v) * B ∈ FSp τ Sg x (D + E) (2 * E) S' :=
    mem_FSp_of_degree_eq τ Sg x (mul_mem_FSp τ Sg x (mul_mem_FSp τ Sg x hg'mem hpE) hB) (by omega) (by omega)
  have heq : (LinearMap.mulLeft ℂ (p ^ E)) (fun u : Sg => mono τ x β a (u : ℂ)) =
      g' * p ^ (E - a v) * A + (LinearMap.mulLeft ℂ (fun u : Sg => τ u v)) (g' * p ^ (E - a v) * B) := by
    funext u
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply, hg']
    rw [mono_split τ x β a v]
    have hpow : p u ^ E = p u ^ (E - a v) * p u ^ a v := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    rw [hpow]
    linear_combination (mono τ x β (Function.update a v 0) (u : ℂ) * p u ^ (E - a v)) * hAB u
  rw [SetLike.mem_coe, Submodule.mem_comap, heq]
  exact Submodule.add_mem_sup h1 (Submodule.mem_map_of_mem h2)

theorem mobiusQuadraticRelation_holds : MobiusQuadraticRelation := by
  intro n τ Sg x s i k v S' hv him hrel hsc hk hi
  have ent : ∀ a b : Fin 2, (fun u : Sg => ((matrixAtSlot s (x u) a b : ℤ) : ℂ)) ∈ FSp τ Sg x 1 1 S' :=
    fun a b => x_mem τ Sg x ⟨4 * s.val + 2 * a.val + b.val, by omega⟩
  have entt : ∀ (a b : Fin 2) (w : Fin n), (w ∈ S' ∨ ∃ c : ℂ, ∀ u ∈ Sg, τ u w = c) →
      (fun u : Sg => ((matrixAtSlot s (x u) a b : ℤ) : ℂ) * τ u w) ∈ FSp τ Sg x 1 1 S' :=
    fun a b w hw => coord_mul_mem_FSp τ Sg x ⟨4 * s.val + 2 * a.val + b.val, by omega⟩ w hw
  by_cases hik : i = k
  ·
    subst hik
    have hvi : v = i := by rcases hv with h | h <;> exact h
    subst hvi
    refine ⟨fun u : Sg => ((matrixAtSlot s (x u) 1 0 : ℤ) : ℂ),
      fun u : Sg => ((matrixAtSlot s (x u) 0 0 : ℤ) : ℂ) - ((matrixAtSlot s (x u) 1 1 : ℤ) : ℂ),
      fun u : Sg => ((matrixAtSlot s (x u) 0 1 : ℤ) : ℂ), ent 1 0, Submodule.sub_mem _ (ent 0 0) (ent 1 1),
      ent 0 1, ?_, ?_⟩
    · intro u h0
      have hr := (hrel u u.2).2
      have h0' : ((matrixAtSlot s (x u) 1 0 : ℤ) : ℂ) = 0 := h0
      have hc : matrixAtSlot s (x u) 1 0 = 0 := by exact_mod_cast h0'
      rw [h0'] at hr
      have h' : ((matrixAtSlot s (x u) 0 0 - matrixAtSlot s (x u) 1 1 : ℤ) : ℂ) * τ u v + ((matrixAtSlot s (x u) 0 1 : ℤ) : ℂ) = 0 := by
        push_cast
        linear_combination hr
      obtain ⟨had, hb⟩ := lin_zero _ _ _ (him u u.2).1 h'
      apply hsc rfl u u.2
      refine ⟨matrixAtSlot s (x u) 0 0, ?_⟩
      rw [Matrix.scalar_apply]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [hc, hb]
      omega
    · intro u
      have hr := (hrel u u.2).2
      simp only
      linear_combination -hr
  · rcases hv with rfl | rfl
    ·
      have hkc := hi hik rfl
      refine ⟨(fun u : Sg => ((matrixAtSlot s (x u) 0 0 : ℤ) : ℂ)) - (fun u : Sg => ((matrixAtSlot s (x u) 1 0 : ℤ) : ℂ) * τ u k),
        (fun u : Sg => ((matrixAtSlot s (x u) 1 1 : ℤ) : ℂ) * τ u k) - (fun u : Sg => ((matrixAtSlot s (x u) 0 1 : ℤ) : ℂ)),
        0, Submodule.sub_mem _ (ent 0 0) (entt 1 0 k hkc),
        Submodule.sub_mem _ (entt 1 1 k hkc) (ent 0 1), Submodule.zero_mem _, ?_, ?_⟩
      · intro u h0
        simp only [Pi.sub_apply] at h0
        have h' : ((-matrixAtSlot s (x u) 1 0 : ℤ) : ℂ) * τ u k + ((matrixAtSlot s (x u) 0 0 : ℤ) : ℂ) = 0 := by
          push_cast
          linear_combination h0
        obtain ⟨hc, ha⟩ := lin_zero _ _ _ (him u u.2).2 h'
        have hdet := (hrel u u.2).1
        rw [Matrix.det_fin_two] at hdet
        have hc' : matrixAtSlot s (x u) 1 0 = 0 := by omega
        rw [ha, hc'] at hdet
        simp at hdet
      · intro u
        have hr := (hrel u u.2).2
        simp only [Pi.sub_apply, Pi.zero_apply, add_zero]
        linear_combination τ u v * hr
    ·
      have hic := hk hik rfl
      refine ⟨(fun u : Sg => ((matrixAtSlot s (x u) 1 0 : ℤ) : ℂ) * τ u i) + (fun u : Sg => ((matrixAtSlot s (x u) 1 1 : ℤ) : ℂ)),
        (fun u : Sg => ((matrixAtSlot s (x u) 0 0 : ℤ) : ℂ) * τ u i) + (fun u : Sg => ((matrixAtSlot s (x u) 0 1 : ℤ) : ℂ)),
        0, Submodule.add_mem _ (entt 1 0 i hic) (ent 1 1),
        Submodule.add_mem _ (entt 0 0 i hic) (ent 0 1), Submodule.zero_mem _, ?_, ?_⟩
      · intro u h0
        simp only [Pi.add_apply] at h0
        obtain ⟨hc, hd⟩ := lin_zero _ _ _ (him u u.2).1 h0
        have hdet := (hrel u u.2).1
        rw [Matrix.det_fin_two, hc, hd] at hdet
        simp at hdet
      · intro u
        have hr := (hrel u u.2).2
        simp only [Pi.add_apply, Pi.zero_apply, add_zero]
        linear_combination -(τ u v) * hr

end ZilberPinkModularCurves.H
