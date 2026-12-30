module

public import AbcConjecture.Foundations.DiagonalArgument.Nets.Consistency

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

lemma isPlainNet_add (n : ℕ) : ∀ {ι : Type} {a b c : (ι → F) → Fin n → F} {ci : (ι → F) → F}, (∀ i, Lit (a · i)) →
    (∀ i, Lit (b · i)) → (∀ i, Lit (c · i)) → Lit ci →
    IsPlainNet (6 * n + 1) fun x => ind (nv (c x) = nv (a x) + nv (b x) + (ci x).val) := by
  induction n with
  | zero => exact fun _ _ _ hi => plainNet_congr (isPlainNet_one_ind hi hi hi fun o _ _ => 0 = o.val) fun x => by simp [binaryValue_eq_sum]
  | succ n ih =>
    intro ι a b c ci ha hb hc hi
    have v : ∀ t, Lit fun x : ι ⊕ Bool → F => x (.inr t) := fun t => Lit.var _
    refine isPlainNet_mono (plainNet_elim_forced (plainNet_and (plainNet_and
      (isPlainNet_one_ind (v false) ((ha 0).ren Sum.inl) ((hb 0).ren Sum.inl) fun e p q => e = p + q) (plainNet_and
      (isPlainNet_one_ind (v false) (v true) ((ha 0).ren Sum.inl) fun e c i => e = 0 → c = i) (plainNet_and
      (isPlainNet_one_ind (v false) (v true) (hi.ren Sum.inl) fun e c q => e = 1 → c = q)
      (isPlainNet_one_ind (v false) ((hc 0).ren Sum.inl) (hi.ren Sum.inl) fun e c q => c = e + q))))
      (ih (fun i => (ha i.succ).ren Sum.inl) (fun i => (hb i.succ).ren Sum.inl)
        (fun i => (hc i.succ).ren Sum.inl) (v true)))
      (fun x t => cond t (if a x 0 = b x 0 then a x 0 else ci x) (a x 0 + b x 0)) fun x u => ?_)
      (by simp; omega)
    have e : ∀ c : Fin (n + 1) → F, nv c = (c 0).val + 2 * nv fun i => c i.succ := fun c => by
      simp only [binaryValue_eq_sum, Fin.sum_univ_succ, mul_sum, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero, mul_one]
      congr 1; exact sum_congr rfl fun i _ => by ring
    simp only [Sum.elim_inl, Sum.elim_inr, e (a x), e (b x), e (c x), funext_iff, Bool.forall_bool, cond]
    generalize (nv fun i => a x i.succ) = A, (nv fun i => b x i.succ) = B, (nv fun i => c x i.succ) = C,
      a x 0 = p, b x 0 = q, c x 0 = r, ci x = i, u false = y, u true = z
    have k : ∀ p q r i y z : F, y = p + q ∧ (y = 0 → z = p) ∧ (y = 1 → z = i) ∧ r = y + i ↔
      (y = p + q ∧ z = if p = q then p else i) ∧ r.val + 2 * z.val = p.val + q.val + i.val := by decide
    have k2 : ∀ p q i : F, (if p = q then p else i).val = (p.val + q.val + i.val) / 2 := by decide
    rw [k, and_assoc]
    refine and_congr_right fun h => ?_
    have := ZMod.val_lt r
    rw [h.2, k2]; omega

def ct {J : Type} [Fintype J] (S : J → Prop) (t : ℕ) : ℕ := #{j | S j ∧ (Fintype.equivFin J j : ℕ) < t}
lemma ct_card_eq_card_filter {J : Type} [Fintype J] (S : J → Prop) : ct S (card J) = #{j | S j} := by simp [ct]
lemma plainNet_running_counts {ι J : Type} [Fintype J] [Nonempty ι] {w : ℕ} {act : (ι → F) → J → F}
    {r : (ι → F) → Fin (card J + 1) → Fin w → F} (ha : ∀ j, Lit (act · j)) (hr : ∀ t k, Lit (r · t k)) :
    IsPlainNet ((card J + 1) * (6 * w + 1)) fun x =>
      ind (∀ t, nv (r x t) = ct (act x · = 1) t) := by
  let e := Fintype.equivFin J
  have z : ∀ i : Fin w, Lit fun _ : ι → F => (0 : Fin w → F) i := fun _ => Lit.const _
  refine plainNet_congr (isPlainNet_mono (plainNet_and (isPlainNet_add w z z (hr 0) (Lit.const 0)) (isPlainNet_forall fun t : Fin (card J) =>
    isPlainNet_add w (hr t.castSucc) z (hr t.succ) (ha (e.symm t)))) (by simp [add_mul, add_comm])) fun x => ind_congr ?_
  have k : ∀ t : Fin (card J), ct (act x · = 1) (t + 1) =
      ct (act x · = 1) t + (act x (e.symm t)).val := fun t => by
    have : (act x (e.symm t)).val = ∑ j, if j = e.symm t then (if act x j = 1 then 1 else 0) else 0 := by
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (act x (e.symm t)) with c | c <;> simp [c, ZMod.val_one]
    simp only [this, ct, card_filter, ← sum_add_distrib, Equiv.eq_symm_apply, Fin.ext_iff]
    exact sum_congr rfl fun j _ => by grind
  have z0 : nv (0 : Fin w → F) = 0 := by simp [binaryValue_eq_sum]
  simp only [z0, ZMod.val_zero, add_zero]
  refine ⟨fun h => ⟨by simp [h, ct], fun t => by rw [h, h]; exact k t⟩, fun h t => ?_⟩
  induction t using Fin.induction with
  | zero => simp [h.1, ct]
  | succ t ih => rw [h.2, ih]; exact (k t).symm

theorem pack_pc' : Pack := fun ι J Kv _ _ σ n act val out hJ ha hv ho => by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact plainNet_congr plainNet_one fun x => by simp
  let e := Fintype.equivFin J
  let B := Fin (card J + 1) × Fin (σ + 1) ⊕ Fin n
  have w : ∀ t, Lit fun x : ι ⊕ B → F => x (.inr t) := fun t => Lit.var _
  have hlt : ∀ m ≤ card J + n, nv (vn (σ + 1) m) = m := fun m hm => nv_vn_of_lt_two_pow (by rw [pow_succ]; omega)
  have hc : ∀ (p : J → Prop) t, ct p t ≤ card J + n := fun p t => (card_le_univ _).trans (by omega)
  refine isPlainNet_mono (plainNet_elim_forced (plainNet_and (plainNet_and (plainNet_running_counts (fun j => (ha j).ren Sum.inl) fun t k => w (.inl (t, k)))
    (isPlainNet_forall fun i : Fin n => Diagonal.NetAux.cmp_aux (σ + 1) (fun k => Lit.const (vn (σ + 1) i k))
      (fun k => w (.inl (.last _, k))) (Lit.const 0) (w (.inr i)))) (plainNet_and
    (isPlainNet_forall fun i : Fin n × Kv => isPlainNet_one_ind (w (.inr i.1)) ((ho i.1 i.2).ren Sum.inl) (Lit.const 0)
      fun a b _ => a ≠ 1 → b = 0)
    (consistencyPlainNet_of_sorting _ (J ⊕ Fin n) (Bool × Fin (σ + 1)) Kv σ
      (fun x j k => j.elim (fun j => cond k.1 (x (.inr (.inl ((e j).castSucc, k.2))))
        (if act (fun i => x (.inl i)) j = 1 then 0 else vn (σ + 1) (e j + 1) k.2))
        fun i : Fin n => cond k.1 (vn (σ + 1) i k.2) 0)
      (fun x j => j.elim (val fun i => x (.inl i)) (out fun i => x (.inl i))) (by simpa using hJ) ?_ ?_)))
    (fun x => Sum.elim (fun p => vn (σ + 1) (ct (act x · = 1) p.1) p.2)
      fun i => ind (i < ct (act x · = 1) (card J))) fun x b => ?_) ?_
  · rintro (j | j) ⟨_ | _, k⟩
    exacts [((ha j).ren Sum.inl).map fun c => if c = 1 then 0 else _, w _, Lit.const _, Lit.const _]
  · rintro (j | j) k
    exacts [(hv j k).ren Sum.inl, (ho j k).ren Sum.inl]
  swap
  · simp only [B, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    generalize card J = m, card Kv = k
    have a1 : (m + n) * (k + σ + 1) * 1 ≤ (m + n) * (k + σ + 1) * (σ + 1) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    have a2 : (m + n) * (2 * (σ + 1) + k + 1) * (σ + 1) ^ 2 ≤ (m + n) * (3 * (k + σ + 1)) * (σ + 1) ^ 2 := by
      gcongr; omega
    nlinarith [Nat.zero_le (m * k), Nat.zero_le (n * k), Nat.zero_le (m * σ), Nat.le_mul_of_pos_left σ hn]
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false]
  refine (and_congr_left' ⟨fun h => funext ?_, ?_⟩).trans (and_congr_right ?_)
  · rintro (⟨t, k⟩ | i)
    · exact congrFun (binaryValue_injective ((h.1 t).trans (hlt _ (hc _ _)).symm)) k
    · have := h.2 i
      rw [h.1, hlt _ (by omega)] at this
      exact eq_ind.2 this
  · rintro rfl
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine ⟨fun t => hlt (ct (act x · = 1) t) (hc _ _), fun i => ?_⟩
    rw [hlt _ (hc _ _), hlt _ (by omega), ← eq_ind]; rfl
  rintro rfl
  have hv : ∀ a ≤ card J + n, ∀ b ≤ card J + n, (∀ k, vn (σ + 1) a k = vn (σ + 1) b k) → a = b :=
    fun a h b h' H => by rw [← hlt a h, funext H, hlt b h']
  have h0 : ∀ j, ¬ ∀ k, vn (σ + 1) (e j + 1) k = 0 := fun j H => by
    have := hlt (e j + 1) (by omega)
    rw [funext H] at this; simp [binaryValue_eq_sum] at this
  have hr : ∀ j, ct (act x · = 1) (e j) = rk (act x · = 1) j := fun j => rfl
  have hr' : ∀ j, rk (act x · = 1) j ≤ card J + n := fun j => hr j ▸ hc _ _
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, funext_iff (α := Bool × _), Prod.forall,
    Bool.forall_bool, cond, Fin.val_castSucc, hr, ne_eq, eq_ind.1 rfl]
  refine ⟨fun h i => ?_, fun h => ⟨fun i k hi => ?_, ?_⟩⟩
  · by_cases hi : i < ct (act x · = 1) (card J)
    · obtain ⟨j, h1, h2⟩ := rk_surj (S := (act x · = 1)) (hi.trans_eq (ct_card_eq_card_filter _))
      rw [← h2, pack_rk (S := (act x · = 1)) h1]
      exact ((h.2.1 j).2 i (by simp [h1, h2])).symm
    · rw [pack_zero ((ct_card_eq_card_filter _).ge.trans (not_lt.1 hi))]; exact funext fun k => h.1 i k hi
  · rw [h, pack_zero ((ct_card_eq_card_filter _).ge.trans (not_lt.1 hi))]; rfl
  have k : ∀ j (i : Fin n), (∀ k, (if act x j = 1 then 0 else vn (σ + 1) (e j + 1) k) = 0) →
      (∀ k, vn (σ + 1) (rk (act x · = 1) j) k = vn (σ + 1) i k) → val x j = out x i := fun j i a b => by
    by_cases hj : act x j = 1
    · rw [h, ← hv _ (hr' _) _ (by omega) b, pack_rk (S := (act x · = 1)) hj]
    · exact absurd (by simpa [hj] using a) (h0 j)
  refine ⟨fun j => ⟨fun j' H => congrArg (val x) (?_ : j = j'), fun i H => k j i H.1 H.2⟩, fun i =>
    ⟨fun j H => (k j i (fun k => (H.1 k).symm) fun k => (H.2 k).symm).symm,
      fun i' H => congrArg _ (Fin.ext (hv _ (by omega) _ (by omega) H.2))⟩⟩
  by_cases a : act x j = 1 <;> by_cases a' : act x j' = 1 <;> simp only [a, a', if_true, if_false] at H
  · exact rk_inj (S := (act x · = 1)) a a' (hv _ (hr' _) _ (hr' _) H.2)
  · exact absurd (fun k => (H.1 k).symm) (h0 _)
  · exact absurd H.1 (h0 _)
  · exact e.injective (Fin.ext (by have := hv _ (by omega) _ (by omega) H.1; omega))

lemma sum_cons {J ι A V : Type} [Fintype J] [Fintype A] [Fintype V] (nm : J → ι ⊕ A)
    (h : ∀ a, ∃ j, nm j = .inr a) (x : ι → V) (G : (J → V) → WeightRing) :
    ∑ u : J → V, ind ((∀ j j', nm j = nm j' → u j = u j') ∧ ∀ j i, nm j = .inl i → u j = x i) * G u =
      ∑ a : A → V, G fun j => Sum.elim x a (nm j) := by
  choose s hs using h
  refine (Fintype.sum_of_injective (fun a j => Sum.elim x a (nm j)) (fun a b e => funext fun i => by
    simpa [hs] using congrFun e (s i)) _ _ (fun u hu => ?_) fun a => ?_).symm
  · by_contra hne
    have := ind_ne (left_ne_zero_of_mul hne)
    refine hu ⟨fun a => u (s a), funext fun j => ?_⟩
    dsimp only
    rcases e : nm j with i | a
    exacts [(this.2 j i e).symm, this.1 _ _ (by rw [hs, e])]
  · rw [ind_congr (iff_true_intro ⟨fun j j' e => by simp [e], fun j i e => by simp [e]⟩)]; simp

private lemma exists_small_factors_of_plainNet {ι : Type} {s : ℕ} {Φ : (ι → F) → WeightRing} (h : IsTableFreeNet s Φ) :
    ∃ (A C : Type) (_ : Fintype A) (_ : Fintype C) (arg : C → Fin 3 → ι ⊕ A) (rel : C → (Fin 3 → F) → SignType),
      card A ≤ s ∧ card C ≤ s ∧
      ∀ x, Φ x = ∑ a : A → F, ∏ c, ((rel c fun t => Sum.elim x a (arg c t) : SignType) : WeightRing) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨A, C, _, _, fun c t => arg c (.inl t), fun c => (rel c).elim id fun k => k.1.elim, h1, h2,
    fun x => (h3 x).trans (sum_congr rfl fun a _ => prod_congr rfl fun c _ => ?_)⟩
  dsimp only
  rcases rel c with r | k
  exacts [rfl, k.1.elim]

private lemma plainNet_normal_form {ι S : Type} [Fintype S] {s : ℕ} {Φ : (ι → F) → WeightRing} (h : IsTableFreeNet s Φ) (hS : s + 1 ≤ card S) :
    ∃ (A : Type) (_ : Fintype A) (nm : S × Option (Fin 3) → ι ⊕ A) (rel : S → (Fin 3 → F) → SignType),
      card A ≤ s + 1 ∧ (∀ a, ∃ j, nm j = .inr a) ∧
      ∀ x, Φ x = ∑ a : A → F, ∏ c, ((rel c fun t => Sum.elim x a (nm (c, t)) : SignType) : WeightRing) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := exists_small_factors_of_plainNet h
  obtain ⟨e⟩ : Nonempty (A ⊕ Unit ↪ S) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨f⟩ : Nonempty (Option C ↪ S) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  let d := Function.invFun f
  have hd : ∀ c, d (f c) = c := Function.leftInverse_invFun f.injective
  refine ⟨A ⊕ Unit, inferInstance, fun j => j.2.elim (.inr (Function.invFun e j.1)) fun t =>
    (d j.1).elim (.inr (.inr ())) fun c => (arg c t).map id .inl,
    fun c v => if c ∈ Set.range f then (d c).elim (if v 0 = 0 then 1 else 0) (rel · v) else 1, by simpa,
    fun a => ⟨(e a, none), congrArg _ (Function.leftInverse_invFun e.injective a)⟩, fun x => ?_⟩
  rw [h3, sum_sum_pi]
  refine sum_congr rfl fun a _ => ?_
  refine (sum_ind' (0 : Unit → F) fun _ => _).symm.trans (sum_congr rfl fun u _ => ?_)
  rw [← Fintype.prod_of_injective f f.injective _ _ (fun c hc => by simp only [hc, ite_false, SignType.coe_one])
    fun c => rfl, Fintype.prod_option]
  simp only [Set.mem_range_self, ite_true, hd, Option.elim, Sum.elim_inr, funext_iff, Unique.forall_iff]
  refine congrArg₂ _ (by by_cases q : u () = 0 <;> simp [q])
    (prod_congr rfl fun c _ => congrArg _ (congrArg _ (funext fun t => ?_)))
  cases arg c t <;> rfl

theorem univ_rc' : Univ := fun P _ T s σ hσ hK => by
  let S := Fin (s + 1) × Option (Fin 3)
  let D := Fin T ⊕ Fin (s + 1) × (Fin 3 → F) × SignType ⊕ (S ⊕ P) × Fin (σ + T)
  have cS : card S = (s + 1) * 4 := by simp [S]
  have c3 : card SignType = 3 := rfl
  obtain ⟨Θ, h1, h2⟩ := consistencyCoverNet_holds ((D ⊕ P) ⊕ S) (S ⊕ P) (Fin (σ + T)) Unit (σ + 2) T (fun i => .inl (.inl (.inl i)))
    (fun x j k => x (.inl (.inl (.inr (.inr (j, k)))))) (fun x j _ => x (j.elim .inr fun p => .inl (.inr p)))
    (by rw [Fintype.card_sum, cS, pow_add]; omega) (fun _ _ => Lit.var _) fun _ _ => Lit.var _
  refine ⟨D, inferInstance, _, ?_, rc'.mono (rc_sum (rc_mul h1 (rc'.loc (isPlainNet_prod fun c : Fin (s + 1) =>
    isPlainNet_prod fun v : (Fin 3 → F) × SignType => isPlainNet_ite_one₂ (.var (.inl (.inl (.inr (.inl (c, v))))))
      (Sum.elim (fun t => .inr (c, some t)) fun _ => .inr (c, none))
      (.inl fun y => if y = v.1 then v.2 else 1))))) ?_, fun Φ h => ?_⟩
  · simp [D, cS, c3]
    nlinarith [Nat.zero_le (s * σ), Nat.zero_le (s * T), Nat.zero_le (card P * σ), Nat.zero_le (card P * T),
      Nat.mul_le_mul_left (s + 1) hK]
  · simp only [Fintype.card_sum, cS, c3, Fintype.card_fin, Fintype.card_unit, Fintype.card_fun, ZMod.card,
      Fintype.card_prod]
    have a1 : ((s + 1) * 4 + card P) * (σ + T + 1 + 1) * (σ + 2 + T + 1) ^ 2 ≤
      (4 * (s + card P + 1)) * (2 * (σ + T + 1)) * (3 * (σ + T + 1)) ^ 2 := by gcongr ?_ * ?_ * ?_ ^ 2 <;> omega
    have a2 : (s + card P + 1) * 1 ≤ (s + card P + 1) * (σ + T + 1) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    nlinarith [Nat.zero_le (card P)]
  have hT : 0 < 2 ^ T := by positivity
  obtain ⟨A, _, nm, rel, k1, k2, k3⟩ := plainNet_normal_form (S := Bits T × Fin (s + 1)) h (by simp; nlinarith)
  clear h
  obtain ⟨cd⟩ : Nonempty ((Bits T × P) ⊕ A ↪ Bits (σ + T)) := Function.Embedding.nonempty_of_card_le (by
    simp [pow_add]; nlinarith [Nat.mul_le_mul_right (2 ^ T) (by omega : s + card P + 1 ≤ 2 ^ σ)])
  refine ⟨fun g => Sum.elim g (Sum.elim (fun p => ind (rel (g, p.1) p.2.1 = p.2.2)) fun p =>
    cd (p.1.elim (fun j => nm ((g, j.1), j.2)) fun q => .inl (g, q)) p.2), fun x => ?_⟩
  rw [k3, ← sum_cons nm k2 _ fun u => ∏ c, ((rel c fun t => u (c, t) : SignType) : WeightRing)]
  refine Fintype.sum_equiv ⟨fun u j => u j.1.1 (j.1.2, j.2), fun u g j => u ((g, j.1), j.2),
    fun _ => rfl, fun _ => rfl⟩ _ _ fun u => ?_
  rw [h2 _ fun _ _ => rfl, Fintype.prod_prod_type]
  refine congrArg₂ _ (ind_congr ?_) (prod_congr rfl fun g _ => prod_congr rfl fun c _ => by
    simp [Fintype.prod_prod_type, eq_ind.1 rfl, Fac.ev, apply_ite (SignType.cast : SignType → WeightRing)])
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, funext_iff (α := Unit), forall_const, Equiv.coe_fn_mk]
  simp only [cd.injective.eq_iff, S, Prod.forall, Sum.inl.injEq, Prod.mk.injEq]
  grind
theorem ite_plainNet : Ite := ite_pc'
theorem consistencyPlainNet_holds : ConsistencyPlainNet := consistencyPlainNet_of_sorting
theorem pack_plainNet : Pack := pack_pc'
theorem univ_rc : Univ := univ_rc'
theorem rc : CoverNetCalculus := rc'

end
end AbcFoundations.Diagonal
