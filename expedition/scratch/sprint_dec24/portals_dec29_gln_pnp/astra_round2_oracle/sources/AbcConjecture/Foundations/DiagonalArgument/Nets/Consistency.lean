module

public import AbcConjecture.Foundations.DiagonalArgument.Nets.CoverCalculus
public import AbcConjecture.Preliminaries.Tensor.SpectralPoints.BitonicSortingNetwork

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {ι K : Type} [Fintype K] {n : ℕ}

def kv (u : Fin n ⊕ K → F) : ℕ := nv fun i => u (.inl i)
def pk (s : Prop) (u v : Fin n ⊕ K → F) := if s ↔ kv u < kv v then u else v
def cd (u : Fin n ⊕ K → F) := toLex (kv u, Fintype.equivFin _ u)
lemma cd_eq_cd_iff {u v : Fin n ⊕ K → F} : cd u = cd v ↔ u = v :=
  ⟨fun h => by simpa [cd] using congrArg (fun a => (ofLex a).2) h, congrArg _⟩
lemma cmpStep_cd_eq_cd_pk {u} (l : Bits u × Fin u) (it : Bits u → Fin n ⊕ K → F)
    (h : ∀ p, kv (it p) = kv (it (p + l.1)) → it p = it (p + l.1)) :
    cmpStep l (fun p => cd (it p)) = fun p => cd (pk (p l.2 = 0) (it p) (it (p + l.1))) := by
  ext1 p
  have := h p
  simp only [cmpStep, pk]
  rcases lt_trichotomy (kv (it p)) (kv (it (p + l.1))) with k | k | k
  · have : cd (it p) ≤ cd (it (p + l.1)) := Prod.Lex.toLex_le_toLex.2 (.inl k)
    by_cases e : p l.2 = 0 <;> simp [*]
  · simp [← this k]
  · have : cd (it (p + l.1)) ≤ cd (it p) := Prod.Lex.toLex_le_toLex.2 (.inl k)
    have k' : ¬ kv (it p) < kv (it (p + l.1)) := k.not_gt
    by_cases e : p l.2 = 0 <;> simp [-not_lt, *]

lemma eq_ind {a : F} {p : Prop} : a = ind p ↔ (a = 1 ↔ p) :=
  ⟨fun h => by by_cases p <;> simp [*], fun h => by rw [← h, ind_one]⟩

lemma plainNet_pk {b : (ι → F) → F} {u v o : (ι → F) → Fin n ⊕ K → F} (hb : Lit b) (hu : ∀ k, Lit (u · k))
    (hv : ∀ k, Lit (v · k)) (ho : ∀ k, Lit (o · k)) : IsPlainNet (13 * (n + card K + 1)) fun x =>
      ind ((kv (u x) = kv (v x) → u x = v x) ∧ o x = pk (b x = 0) (u x) (v x)) := by
  have w : ∀ t, Lit fun x : ι ⊕ Fin 4 → F => x (.inr t) := fun t => Lit.var _
  have c := fun (c : F) t => Diagonal.NetAux.cmp_aux n (fun i => (hu (.inl i)).ren Sum.inl)
    (fun i => (hv (.inl i)).ren Sum.inl) (Lit.const c) (w t)
  refine isPlainNet_mono (plainNet_elim_forced (plainNet_and (plainNet_and (c 0 0) (plainNet_and (c 1 1) (plainNet_and
    (isPlainNet_one_ind (w 0) (w 1) (w 2) fun a b c => c = 1 ↔ a ≠ 1 ∧ b = 1)
    (isPlainNet_one_ind (w 0) (hb.ren Sum.inl) (w 3) fun a b c => c = 1 ↔ (b = 0 ↔ a = 1)))))
    (isPlainNet_forall fun k => plainNet_and
      (isPlainNet_one_ind (w 2) ((hu k).ren Sum.inl) ((hv k).ren Sum.inl) fun a b c => a = 1 → b = c) (plainNet_and
      (isPlainNet_one_ind (w 3) ((ho k).ren Sum.inl) ((hu k).ren Sum.inl) fun a b c => a = 1 → b = c)
      (isPlainNet_one_ind (w 3) ((ho k).ren Sum.inl) ((hv k).ren Sum.inl) fun a b c => a ≠ 1 → b = c))))
    (fun x => ![ind (kv (u x) < kv (v x)), ind (kv (u x) ≤ kv (v x)), ind (kv (u x) = kv (v x)),
      ind (b x = 0 ↔ kv (u x) < kv (v x))]) fun x a => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff (g := ![_, _, _, _]), Fin.forall_fin_succ, pk]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, eq_ind, IsEmpty.forall_iff, and_true,
    zero_ne_one, and_false, or_false]
  change ((_ ↔ kv (u x) < kv (v x)) ∧ (_ ↔ kv (u x) < kv (v x) ∨ kv (u x) = kv (v x)) ∧ _ ∧
    (_ ↔ (b x = 0 ↔ _))) ∧ (∀ j, (_ → u x j = v x j) ∧ (_ → o x j = u x j) ∧ (_ → o x j = v x j)) ↔
    ((a 0 = 1 ↔ _) ∧ (a 1 = 1 ↔ _) ∧ (a 2 = 1 ↔ _) ∧ (a 3 = 1 ↔ _)) ∧ _
  generalize kv (u x) = A, kv (v x) = B
  refine (and_congr_left' (by grind)).trans (and_congr_right fun h => ?_)
  simp only [h.2.2.1, h.2.2.2, ne_eq, funext_iff, ite_apply]
  grind

lemma cons_aux {T σ : ℕ} (ly : List (Bits (T + σ) × Fin (T + σ))) : ∀ {ι : Type} (ad : Fin T → ι)
    (it : (ι → F) → Bits σ → Fin n ⊕ K → F), (∀ q k, Lit (it · q k)) → ∃ Θ : (Bits T → ι → F) → WeightRing,
    HasCoverNet (ly.length * (2 ^ σ * (14 * (n + card K + 1)) + 1)) Θ ∧ ∀ x, (∀ g i, x g (ad i) = g i) →
      Θ x = ind (Pass (fun a => (ofLex a).1) ly fun p =>
        cd (it (x fun i => p (i.castAdd σ)) fun i => p (i.natAdd T))) := by
  induction ly with
  | nil => exact fun _ _ _ => ⟨_, rc'.loc plainNet_one, fun x _ => by simp [Pass]⟩
  | cons l ls ih =>
    intro ι ad it hi
    obtain ⟨Θ, h1, h2⟩ := ih (ι := ι ⊕ Option (Bits σ × (Fin n ⊕ K))) (fun i => .inl (ad i))
      (fun x q k => x (.inr (some (q, k)))) fun _ _ => Lit.var _
    let a : Bits T := fun i => l.1 (i.castAdd σ)
    let a' : Bits σ := fun i => l.1 (i.natAdd T)
    have z : Lit fun x : Bits T × (ι ⊕ Option (Bits σ × (Fin n ⊕ K))) → F => x (0, .inr none) := Lit.var _
    refine ⟨_, rc_congr (rc_sum (rc_mul (rc_of (plainNet_and (isPlainNet_one_ind z z z fun a _ _ => a = 0)
      (isPlainNet_forall fun q : Bits σ => plainNet_pk (b := fun x => Fin.append (fun i => x (0, .inl (ad i))) q l.2) ?_
      (fun k => (hi q k).ren fun i => (0, .inl i)) (fun k => (hi (q + a') k).ren fun i => (a, .inl i))
      fun k => Lit.var (0, .inr (some (q, k)))))) h1)) ?_ fun _ => rfl, fun x hx => ?_⟩
    · induction l.2 using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
      exacts [Lit.var _, z.map fun _ => _]
    · have : 0 < 2 ^ σ := by positivity
      simp; nlinarith
    have h3 := fun b : Bits T → Option (Bits σ × (Fin n ⊕ K)) → F =>
      h2 (fun g => Sum.elim (x g) (b g)) hx
    simp only [h3, prod_ind, ind_mul, add_zero, Sum.elim_inl, Sum.elim_inr, hx, Pass, cd_eq_cd_iff]
    have ap : ∀ p : Bits (T + σ), Fin.append (fun i => p (i.castAdd σ)) (fun i => p (i.natAdd T)) = p :=
      fun p => Fin.append_castAdd_natAdd
    refine Diagonal.NetAux.sum_ind (fun g o => o.elim 0 fun o =>
      pk (Fin.append g o.1 l.2 = 0) (it (x g) o.1) (it (x (g + a)) (o.1 + a')) o.2) fun b =>
      ⟨fun ⟨k1, k2⟩ => ?_, fun ⟨k1, k2, k3⟩ => ?_⟩
    · have k3 := fun p : Bits (T + σ) => (k1 fun i => p (i.castAdd σ)).2 fun i => p (i.natAdd T)
      refine ⟨funext₂ fun g o => ?_, fun p => (k3 p).1, ?_⟩
      · rcases o with _ | ⟨q, k⟩
        exacts [(k1 g).1, congrFun ((k1 g).2 q).2 k]
      · rw [cmpStep_cd_eq_cd_pk l _ fun p => (k3 p).1]
        convert k2 using 3 with p
        rw [(k3 p).2, ap]; rfl
    · subst k1
      refine ⟨fun g => ⟨rfl, fun q => ⟨?_, rfl⟩⟩, ?_⟩
      · have := k2 (Fin.append g q)
        simp only [Pi.add_apply, Fin.append_left, Fin.append_right] at this
        exact this
      · rw [cmpStep_cd_eq_cd_pk l _ k2] at k3
        convert k3 using 3 with p
        simp only [Option.elim, ap]; rfl

theorem consistencyCoverNet_holds : ConsistencyCoverNet := fun ι J Kt Kv _ _ _ σ T ad tag val hJ ht hv => by
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨_, rc'.loc plainNet_one, fun x _ => by simp⟩
  have hp : 0 < card J := Fintype.card_pos
  obtain ⟨τ, h1, h2, h3⟩ : ∃ τ ≤ σ, card J ≤ 2 ^ τ ∧ 2 ^ τ ≤ 2 * card J := by
    refine ⟨Nat.clog 2 (card J), Nat.clog_le_of_le_pow hJ, Nat.le_pow_clog one_lt_two _, ?_⟩
    rcases (by omega : card J = 1 ∨ 1 < card J) with h | h
    · simp [h]
    · have := Nat.pow_pred_clog_lt_self one_lt_two h
      have k := Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two h)
      rw [← k, pow_succ]; omega
  obtain ⟨e⟩ : Nonempty (J ↪ Bits τ) := Function.Embedding.nonempty_of_card_le (by simpa using h2)
  obtain ⟨d, hd⟩ : ∃ d : Bits τ → J, d.Surjective := ⟨_, Function.invFun_surjective e.injective⟩
  obtain ⟨ly, hl, hs⟩ := BitonicSorter.sorter (T + τ)
  let q := (Fintype.equivFin Kt).symm
  obtain ⟨Θ, k1, k2⟩ := cons_aux ly ad (fun x p => Sum.elim (fun i => tag x (d p) (q i)) (val x (d p)))
    (by rintro p (k | k); exacts [ht _ _, hv _ _])
  refine ⟨Θ, rc'.mono k1 ?_, fun x hx => (k2 x hx).trans (ind_congr ?_)⟩
  · rw [mul_comm]
    refine Nat.mul_le_mul ?_ (hl.trans (Nat.pow_le_pow_left (by omega) 2))
    nlinarith [Nat.mul_le_mul_right (card Kt + card Kv + 1) h3,
      Nat.mul_pos hp (by omega : 0 < card Kt + card Kv + 1)]
  rw [hs _ _ _ Prod.Lex.monotone_fst_ofLex]
  simp only [cd_eq_cd_iff]
  simp only [cd, ofLex_toLex, kv, Sum.elim_inl, Comp.binaryValue_injective.eq_iff, hd.forall]
  have : ∀ u v : Kt → F, (fun i => u (q i)) = (fun i => v (q i)) ↔ u = v := fun u v => by
    simp only [funext_iff, q.surjective.forall]
  simp only [this]
  refine ⟨fun H g j g' j' h => ?_, fun H p p' h => by rw [h, H _ _ _ _ h]⟩
  have := H (Fin.append g j) (Fin.append g' j')
  simp only [Fin.append_left, Fin.append_right] at this
  exact funext fun k => congrFun (this h) (.inr k)

theorem consistencyPlainNet_of_sorting : ConsistencyPlainNet := fun ι J Kt Kv _ _ _ σ tag val hJ ht hv => by
  obtain ⟨Θ, h1, h2⟩ := consistencyCoverNet_holds ι J Kt Kv σ 0 nofun tag val hJ ht hv
  refine plainNet_congr (isPlainNet_mono (plainNet_rename (isPlainNet_of_coverNet h1) Prod.snd) (by simp)) fun x => ?_
  rw [h2 _ nofun]; simp

end
end AbcFoundations.Diagonal
