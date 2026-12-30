module

public import AbcConjecture.Foundations.DiagonalArgument.Nets.Calculus
import AbcConjecture.Foundations.DiagonalArgument.Nets.Calculus.Factors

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
def Ite : Prop := ∀ (ι : Type) (s : ℕ) (Φ : (ι → F) → WeightRing) (b : (ι → F) → F), Lit b → IsPlainNet s Φ →
  IsPlainNet (10 * s) fun x => if b x = 1 then Φ x else 1
def ConsistencyPlainNet : Prop := ∀ (ι J Kt Kv : Type) [Fintype J] [Fintype Kt] [Fintype Kv] (σ : ℕ)
  (tag : (ι → F) → J → Kt → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, Lit (tag · j k)) → (∀ j k, Lit (val · j k)) →
  IsPlainNet (1000 * card J * (card Kt + card Kv + 1) * (σ + 1) ^ 2) fun x =>
    ind (∀ j j', tag x j = tag x j' → val x j = val x j')
def ConsistencyCoverNet : Prop := ∀ (ι J Kt Kv : Type) [Fintype J] [Fintype Kt] [Fintype Kv] (σ T : ℕ) (ad : Fin T → ι)
  (tag : (ι → F) → J → Kt → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, Lit (tag · j k)) → (∀ j k, Lit (val · j k)) → ∃ Θ : (Bits T → ι → F) → WeightRing,
  HasCoverNet (1000 * card J * (card Kt + card Kv + 1) * (σ + T + 1) ^ 2) Θ ∧ ∀ x, (∀ g i, x g (ad i) = g i) →
    Θ x = ind (∀ g j g' j', tag (x g) j = tag (x g') j' → val (x g) j = val (x g') j')
def Pack : Prop := ∀ (ι J Kv : Type) [Fintype J] [Fintype Kv] (σ n : ℕ) (act : (ι → F) → J → F)
  (val : (ι → F) → J → Kv → F) (out : (ι → F) → Fin n → Kv → F), card J + n ≤ 2 ^ σ →
  (∀ j, Lit (act · j)) → (∀ j k, Lit (val · j k)) → (∀ j k, Lit (out · j k)) →
  IsPlainNet (10 ^ 5 * (card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2) fun x =>
    ind (∀ i : Fin n, out x i = pack (act x · = 1) (val x) i)
def Univ : Prop := ∀ (P : Type) [Fintype P] (T s σ : ℕ), s + card P + T < 2 ^ σ → 3 ≤ T →
  ∃ (D : Type) (_ : Fintype D) (Θ : (Bits T → D ⊕ P → F) → WeightRing),
    card D ≤ 100 * (s + card P + 1) * (σ + T + 1) ∧ HasCoverNet (10 ^ 6 * (s + card P + 1) * (σ + T + 1) ^ 3) Θ ∧
    ∀ Φ : (Bits T × P → F) → WeightRing, IsTableFreeNet (s * 2 ^ T) Φ → ∃ d : Bits T → D → F,
      ∀ x : Bits T → P → F, Θ (fun g => Sum.elim (d g) (x g)) = Φ fun p => x p.1 p.2
structure CoverNetCalculus : Prop where
  mono : ∀ {T ι s s'} {Θ : (Bits T → ι → F) → WeightRing}, HasCoverNet s Θ → s ≤ s' → HasCoverNet s' Θ
  loc : ∀ {T ι s} {Φ : (ι → F) → WeightRing}, IsPlainNet s Φ → HasCoverNet s fun x : Bits T → ι → F => ∏ g, Φ (x g)
  mul : ∀ {T ι s s'} {Θ Θ' : (Bits T → ι → F) → WeightRing}, HasCoverNet s Θ → HasCoverNet s' Θ' → HasCoverNet (s + s') fun x => Θ x * Θ' x
  add : ∀ {T ι s s'} {Θ Θ' : (Bits T → ι → F) → WeightRing}, HasCoverNet s Θ → HasCoverNet s' Θ' →
    HasCoverNet (10 * (s + s') + T + 1) fun x => Θ x + Θ' x
  sum : ∀ {T ι B s} [Fintype B] {Θ : (Bits T → ι ⊕ B → F) → WeightRing}, HasCoverNet s Θ →
    HasCoverNet (card B + s) fun x => ∑ b : Bits T → B → F, Θ fun g => Sum.elim (x g) (b g)
  comp : ∀ {T ι κ s} {Θ : (Bits T → ι → F) → WeightRing} {f : (κ → F) → ι → F}, HasCoverNet s Θ → (∀ i, Lit (f · i)) →
    HasCoverNet s fun x => Θ fun g => f (x g)
  pc : ∀ {T ι s} {Θ : (Bits T → ι → F) → WeightRing}, HasCoverNet s Θ →
    IsPlainNet (2 ^ T * s) fun x : Bits T × ι → F => Θ fun g i => x (g, i)

variable {ι κ : Type} {s s' T : ℕ}

lemma plainNet_one : IsPlainNet s fun _ : ι → F => 1 :=
  (IsPlainNet.prod' (J := Empty) (s := fun _ => 0) (Φ := fun _ _ => 0) nofun).mono (by simp) fun _ => by simp

lemma any_aux (n : ℕ) : ∀ {ι : Type} (a : (ι → F) → Fin n → F) (o : (ι → F) → F) (f : (Fin n → F) → WeightRing),
    (∀ y, IsSignOrZero (f y)) → (∀ i, Lit (a · i)) → Lit o →
    ∃ s, s + 4 ≤ 5 * 2 ^ n ∧ IsPlainNet s fun x => if o x = 1 then f (a x) else 1 := by
  induction n with
  | zero =>
    intro ι a o f hf _ ho
    exact ⟨1, by simp, plainNet_congr (IsPlainNet.val ho ho ho (fun u _ _ => if u = 1 then f 0 else 1)
      fun _ _ _ => (hf 0).ite .one) fun x => by rw [Subsingleton.elim (a x) 0]⟩
  | succ n ih =>
    intro ι a o f hf ha ho
    have v : ∀ t, Lit fun x : ι ⊕ F → F => x (.inr t) := fun t => Lit.var _
    have k := fun c : F => ih (fun x i => a (fun j => x (.inl j)) i.succ) _
      (fun y => f (Fin.cons c y)) (fun _ => hf _) (fun i => (ha _).ren Sum.inl) (v c)
    obtain ⟨s0, h0, k0⟩ := k 0
    obtain ⟨s1, h1, k1⟩ := k 1
    refine ⟨_, ?_, plainNet_congr (isPlainNet_sum ((isPlainNet_forall fun c => isPlainNet_one_ind ((ha 0).ren Sum.inl) (ho.ren Sum.inl) (v c)
      fun p q r => r = if p = c then q else 0).mul (k0.mul k1))) fun x => ?_⟩
    · simp; omega
    · simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff]
      rw [show f (a x) = f (Fin.cons (a x 0) fun i => a x i.succ) from congrArg f (Fin.cons_self_tail _).symm]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (a x 0) with c | c <;> simp [c]
theorem isPlainNet_of_isSignOrZero (ι : Type) [Fintype ι] (Φ : (ι → F) → WeightRing) (hΦ : ∀ x, IsSignOrZero (Φ x) := by sg_tac) :
    IsPlainNet (8 * 2 ^ card ι) Φ := by
  obtain ⟨s, h, k⟩ := any_aux (card ι) (ι := ι ⊕ Unit) (fun x i => x (.inl ((Fintype.equivFin ι).symm i)))
    (fun x => x (.inr ())) (fun y => Φ fun i => y (Fintype.equivFin ι i)) (fun _ => hΦ _) (fun _ => Lit.var _)
    (Lit.var _)
  refine plainNet_congr (isPlainNet_mono (isPlainNet_sum ((isPlainNet_one_ind (Lit.var (.inr ())) (Lit.var (.inr ())) (Lit.var (.inr ()))
    fun u _ _ => u = 1).mul k)) (by simp; omega)) fun x => ?_
  simpa [funext_iff, Unique.forall_iff] using (sum_ind' (1 : Unit → F) fun b => if b () = 1 then Φ x else 1).symm
private lemma plainNet_factor (arg : Ar → ι) (rel : Fac) : IsPlainNet 1 fun x => rel.ev fun t => x (arg t) :=
  plainNet_iff_exists_sum_prod.2 ⟨Empty, Unit, inferInstance, inferInstance, fun _ t => .inl (arg t), fun _ => rel, by simp, by simp,
    fun x => by simp⟩
private lemma cond_small {b : (ι → F) → F} (hb : Lit b) (arg : Fin 3 → ι) (rel : (Fin 3 → F) → SignType) :
    IsPlainNet 8 fun x => if b x = 1 then (rel fun t => x (arg t) : SignType) else 1 := by
  have v : ∀ t, Lit fun x : ι ⊕ F → F => x (.inr t) := fun t => Lit.var _
  have w : ∀ t, Lit fun x : ι ⊕ F → F => x (.inl (arg t)) := fun t => Lit.var _
  have k := fun c => IsPlainNet.val (v c) (w 1) (w 2) fun y p q => if y = 1 then (rel ![c, p, q] : SignType) else 1
  refine plainNet_congr (isPlainNet_mono (isPlainNet_sum ((isPlainNet_forall fun c => isPlainNet_one_ind (w 0) (hb.ren Sum.inl) (v c)
    fun p q r => r = if p = c then q else 0).mul ((k 0).mul (k 1)))) (by simp)) fun x => ?_
  have e : (fun t => x (arg t)) = ![x (arg 0), x (arg 1), x (arg 2)] := by
    ext t; fin_cases t <;> rfl
  simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff, e]
  rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (x (arg 0)) with c | c <;> simp [c]
lemma isPlainNet_ite_one₂ {b : (ι → F) → F} (hb : Lit b) (arg : Ar → ι) (rel : Fac) :
    IsPlainNet 8 fun x => if b x = 1 then rel.ev fun t => x (arg t) else 1 := by
  rcases rel with rel | ⟨t, gate, lit⟩
  · exact cond_small hb (fun t => arg (.inl t)) rel
  have v : Lit fun x : ι ⊕ Unit → F => x (.inr ()) := Lit.var _
  refine plainNet_congr (isPlainNet_mono (isPlainNet_sum ((isPlainNet_one_ind (hb.ren Sum.inl) (Lit.var (.inl (arg (.inl 0)))) v
    fun p q r => r = if p = 1 then gate q else 0).mul
    (plainNet_factor (Sum.elim (fun _ => .inr ()) fun k => .inl (arg (.inr k))) (.inr (t, id, lit))))) (by simp)) fun x => ?_
  have e : ∀ (c : F) (G : F → WeightRing), ∑ u : Unit → F, ind (u () = c) * G (u ()) = G c := fun c G => by
    simpa [funext_iff, Unique.forall_iff] using sum_ind' (fun _ : Unit => c) fun u => G (u ())
  refine Eq.trans ?_ (e (if b x = 1 then gate (x (arg (.inl 0))) else 0) fun u =>
    if u = 1 then mono (Val.var t) (Val.φ t fun k => lit k (x (arg (.inr k)))) else 1).symm
  by_cases h : b x = 1 <;> simp [h, Fac.ev]
theorem ite_pc' : Ite := fun ι s Φ b hb h => by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := plainNet_iff_exists_sum_prod.1 h
  refine plainNet_congr (isPlainNet_mono (isPlainNet_sum ((isPlainNet_prod fun c => isPlainNet_ite_one₂ (hb.ren Sum.inl) (arg c) (rel c)).mul
    (isPlainNet_forall fun a : A => isPlainNet_one_ind (hb.ren Sum.inl) (Lit.var (.inr a)) (Lit.var (.inr a))
      fun c p _ => c ≠ 1 → p = 0))) (by omega)) fun x => ?_
  by_cases hx : b x = 1
  · simp [hx, h3]
  · simpa [hx, funext_iff] using (sum_ind' (K := WeightRing) (0 : A → F) fun _ => 1).symm

lemma sum_sum_fun {X A B : Type} [Fintype X] [Fintype A] [Fintype B] (f : (X → A ⊕ B → F) → WeightRing) :
    ∑ u, f u = ∑ a : X → A → F, ∑ b : X → B → F, f fun g => Sum.elim (a g) (b g) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun a => (fun x l => a x (.inl l), fun x l => a x (.inr l)),
    fun p x => Sum.elim (p.1 x) (p.2 x), fun a => by ext x (l | l) <;> rfl, fun _ => rfl⟩ _ _
    fun a => by congr 1; ext x (l | l) <;> rfl

variable {Θ Θ' : (Bits T → ι → F) → WeightRing}
lemma rc_congr (h : HasCoverNet s Θ) (hs : s ≤ s') (e : ∀ x, Θ' x = Θ x) : HasCoverNet s' Θ' := by
  obtain ⟨A, C, a, c, d, f, g, i, j⟩ := h
  exact ⟨A, C, a, c, d, f, g.trans hs, i.trans hs, fun x => (e x).trans (j x)⟩
lemma rc_of {Ψ : (Bits T × ι → F) → WeightRing} (h : IsPlainNet s Ψ) :
    HasCoverNet s fun x => ∏ g, Ψ fun p => x (g + p.1) p.2 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := plainNet_iff_exists_sum_prod.1 h
  refine ⟨A, C, _, _, fun c t => (arg c t).elim (fun p => (p.1, .inl p.2)) fun a => (0, .inr a), rel,
    h1, h2, fun x => ?_⟩
  simp only [h3, ← sum_pi_prod]
  congr! with u _ g _ c _ t
  cases arg c t <;> simp
lemma rc_sum {B : Type} [Fintype B] {Θ : (Bits T → ι ⊕ B → F) → WeightRing} (h : HasCoverNet s Θ) :
    HasCoverNet (card B + s) fun x => ∑ b : Bits T → B → F, Θ fun g => Sum.elim (x g) (b g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => ((arg c t).1, Equiv.sumAssoc _ _ _ (arg c t).2), rel,
    by simpa using h1, by omega, fun x => ?_⟩
  simp only [h3, sum_sum_fun]
  congr! with b _ u _ g _ c _ t
  rcases (arg c t).2 with (_ | _) | _ <;> rfl
lemma rc_mul (h : HasCoverNet s Θ) (h' : HasCoverNet s' Θ') : HasCoverNet (s + s') fun x => Θ x * Θ' x := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  obtain ⟨A', C', _, _, arg', rel', k1, k2, k3⟩ := h'
  refine ⟨A ⊕ A', C ⊕ C', inferInstance, inferInstance, Sum.elim
    (fun c t => ((arg c t).1, (arg c t).2.map id .inl)) fun c t => ((arg' c t).1, (arg' c t).2.map id .inr),
    Sum.elim rel rel', by simp; omega, by simp; omega, fun x => ?_⟩
  simp only [h3, k3, sum_sum_fun, sum_mul_sum, Fintype.prod_sum_type, prod_mul_distrib, Sum.elim_inl,
    Sum.elim_inr]
  congr! with b _ u _ g _ c _ t g _ c _ t
  · cases (arg c t).2 <;> rfl
  · cases (arg' c t).2 <;> rfl
lemma rc_comp {f : (κ → F) → ι → F} (h : HasCoverNet s Θ) (hf : ∀ i, Lit (f · i)) :
    HasCoverNet s fun x => Θ fun g => f (x g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ e using hf
  refine ⟨A, C, _, _, fun c t => ((arg c t).1, (arg c t).2.map r id),
    fun c => (rel c).sub fun t => Sum.elim φ (fun _ => id) (arg c t).2, h1, h2, fun x => (h3 _).trans ?_⟩
  simp only [Fac.ev_sub]
  refine sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
    congrArg _ (funext fun t => ?_)
  cases (arg c t).2
  exacts [e _ _, rfl]
lemma isPlainNet_of_coverNet (h : HasCoverNet s Θ) : IsPlainNet (2 ^ T * s) fun x : Bits T × ι → F => Θ fun g i => x (g, i) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine plainNet_iff_exists_sum_prod.2 ⟨Bits T × A, Bits T × C, inferInstance, inferInstance, fun c t =>
    (arg c.2 t).2.map (c.1 + (arg c.2 t).1, ·) (c.1 + (arg c.2 t).1, ·), fun c => rel c.2,
    by simpa using h1, by simpa using h2, fun x => ?_⟩
  rw [h3, ← (Equiv.curry _ _ F).sum_comp]
  simp only [Fintype.prod_prod_type]
  congr! with u _ g _ c _ t
  cases (arg c t).2 <;> rfl
lemma rc_ite (h : HasCoverNet s Θ) (b : ι) (v : F) : ∃ Θ' : (Bits T → ι → F) → WeightRing, HasCoverNet (10 * s) Θ' ∧
    ∀ x c, (∀ g, x g b = c) → Θ' x = if c = v then Θ x else 1 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  have hb : Lit fun x : Bits T × (ι ⊕ A) → F => ind (x (0, .inl b) = v) :=
    (Lit.var _).map fun c => ind (c = v)
  refine ⟨_, rc_congr (rc_sum (rc_of ((isPlainNet_prod fun c => isPlainNet_ite_one₂ hb (arg c) (rel c)).mul
    (isPlainNet_forall fun a : A => isPlainNet_one_ind hb (Lit.var (0, .inr a)) hb fun c p _ => c ≠ 1 → p = 0))))
    (by omega) fun _ => rfl, fun x c hc => ?_⟩
  by_cases hx : c = v
  · simp [hx, h3, hc]
  · simpa [hx, hc, funext_iff, prod_ind] using (sum_ind' (K := WeightRing) (0 : Bits T → A → F) fun _ => 1)
lemma const_of {b : Bits T → F} (h : ∀ g i, b (g + Pi.single i 1) = b g) (g) : b g = b 0 := by
  have : ∀ S : Finset (Fin T), b (∑ i ∈ S, Pi.single i (g i)) = b 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [sum_insert ha, add_comm, ← ih]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (g a) with c | c <;> simp [c, h]
  simpa [univ_sum_single] using this univ
lemma rc_add (h : HasCoverNet s Θ) (h' : HasCoverNet s' Θ') : HasCoverNet (10 * (s + s') + T + 1) fun x => Θ x + Θ' x := by
  obtain ⟨A, a1, a2⟩ := rc_ite (rc_comp (f := fun (x : ι ⊕ Unit → F) i => x (.inl i)) h
    fun _ => Lit.var _) (.inr ()) 0
  obtain ⟨B, b1, b2⟩ := rc_ite (rc_comp (f := fun (x : ι ⊕ Unit → F) i => x (.inl i)) h'
    fun _ => Lit.var _) (.inr ()) 1
  refine rc_congr (rc_sum (rc_mul (rc_of (isPlainNet_forall fun i : Fin T => isPlainNet_one_ind (Lit.var (Pi.single i 1, .inr ()))
    (Lit.var (0, .inr ())) (Lit.var (0, .inr ())) fun p q _ => p = q)) (rc_mul a1 b1))) (by simp; omega)
    fun x => ?_
  rw [← Fintype.sum_of_injective (fun (c : F) _ _ => c) (fun a b h => congrFun₂ h 0 ())
    (fun c => (if c = 0 then Θ x else 1) * if c = 1 then Θ' x else 1) _ (fun u hu => ?_) fun c => ?_]
  · rw [show (univ : Finset F) = {0, 1} from rfl]; simp
  · by_contra hne
    rw [prod_ind] at hne
    have := ind_ne (left_ne_zero_of_mul hne)
    exact hu ⟨u 0 (), funext₂ fun g _ => (const_of (b := (u · ())) (by simpa using this) g).symm⟩
  · rw [a2 _ c fun _ => rfl, b2 _ c fun _ => rfl]; simp

theorem rc' : CoverNetCalculus := ⟨fun h hs => rc_congr h hs fun _ => rfl,
  fun h => rc_congr (rc_of (plainNet_rename h (0, ·))) le_rfl fun _ => by simp, rc_mul, rc_add, rc_sum, rc_comp, isPlainNet_of_coverNet⟩
lemma HasCoverNet.lift' {V V' : Val} (h : V.ValuesSubset V') {Θ : (Bits T → ι → F) → WeightRing} (H : @HasCoverNet V _ _ s Θ) :
    @HasCoverNet V' _ _ s Θ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose rel' r e using fun c => Fac.exists_lift h (rel c)
  refine ⟨A, C, _, _, fun c t => arg c (r c t), rel', h1, h2, fun x => (h3 x).trans ?_⟩
  exact sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ => (e c _).symm
lemma HasCoverNet.lift (H : @HasCoverNet Val.nil _ _ s Θ) : HasCoverNet s Θ := HasCoverNet.lift' (Val.nil_le _) H
end
end AbcFoundations.Diagonal
