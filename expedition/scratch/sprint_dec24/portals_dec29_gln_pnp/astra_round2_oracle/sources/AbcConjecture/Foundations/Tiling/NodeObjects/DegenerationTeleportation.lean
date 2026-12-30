module

public import AbcConjecture.Foundations.Tiling.NodeObjects.List

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.NodeObjects
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : NodeObjectPoint P B G)

def adjoin {E : V ⊕ Unit → Type} (y : ∀ v, E (.inl v)) (c : E (.inr ())) : ∀ p, E p
  | .inl v => y v
  | .inr () => c

theorem sum_adjoin {R : Type} [CommSemiring R] {E : V ⊕ Unit → Type} [∀ p, Fintype (E p)] (L : ∀ p, E p → R)
    (c : E (.inr ())) (h1 : L (.inr ()) c = 1) (h0 : ∀ b, b ≠ c → L (.inr ()) b = 0) (H : (∀ p, E p) → R) :
    ∑ y : ∀ p, E p, (∏ p, L p (y p)) * H y = ∑ y : ∀ v, E (.inl v), (∏ v, L (.inl v) (y v)) * H (adjoin y c) := by
  classical
  have inj : Function.Injective fun y : ∀ v, E (.inl v) => adjoin y c := fun y y' h =>
    funext fun v => congrFun h (.inl v)
  symm
  refine sum_of_injOn (fun y => adjoin y c) inj.injOn (fun _ _ => mem_univ _) (fun y _ hy => ?_) fun y _ => ?_
  · have : y (.inr ()) ≠ c := fun h => hy ⟨fun v => y (.inl v), mem_coe.2 (mem_univ _), by
      funext p; rcases p with v | ⟨⟨⟩⟩; exacts [rfl, h.symm]⟩
    rw [prod_eq_zero (mem_univ (Sum.inr ())) (h0 _ this), zero_mul]
  · rw [Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit), show L (.inr default) (adjoin y c _) = 1 from h1,
      mul_one]
    rfl

def flat (T : Fam B Z W V X) (x : ∀ p, legs X (fun _ : Unit => (B → Z) × (B → W)) p) : ℚ :=
  T (x (.inr ())).1 (x (.inr ())).2 fun v => x (.inl v)

open Classical in
def flatTables {Y : V → Type} (Λ : Type) (A : ∀ v, X v → Y v → Polynomial ℚ) :
    ∀ p, legs X (fun _ : Unit => Λ) p → legs Y (fun _ : Unit => Λ) p → Polynomial ℚ
  | .inl v => A v
  | .inr _ => fun a b => Polynomial.C (if b = a then 1 else 0)

theorem degen (hG : 0 < G) [Nonempty V] {Y : V → Type} [∀ v, Fintype (Y v)] {A : ∀ v, X v → Y v → Polynomial ℚ}
    {e : ℕ} {S : Fam B Z W V X} {T : Fam B Z W V Y} (h : ∀ z w, IsDegen A e (S z w) (T z w)) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  by_cases h0 : S = 0
  · rw [h0, ψ.zero]; exact nonneg ..
  have hd : IsDegen (flatTables ((B → Z) × (B → W)) A) e (flat S) (flat T) := fun x i hi => by
    rw [sum_adjoin (fun p => flatTables _ A p (x p)) (x (.inr ())) (by simp [flatTables])
      fun b hb => by simp [flatTables, hb]]
    exact h (x (.inr ())).1 (x (.inr ())).2 (fun v => x (.inl v)) i hi
  obtain ⟨D, hD⟩ := IsDegen.tensorPow_degeneration_eq_sum (flatTables ((B → Z) × (B → W)) A) e (.inl (Classical.arbitrary V))
  refine le_of_log D hG.le fun n => ?_
  obtain ⟨L, hL, hrel⟩ := hD n
  have hid := fun j => hL j (.inr ()) Sum.inr_ne_inl (fun a b => if b = a then 1 else 0)
    fun _ _ => congrArg Polynomial.C (ite_iff Iff.rfl)
  have key : S.pw n = ∑ j, fun z w => tensorImage (fun v => L j (.inl v)) (T.pw n z w) := by
    funext z w x
    have := congrFun (hrel _ _ hd) (adjoin x fun i => (fun b => z b i, fun b => w b i))
    simp only [Finset.sum_apply] at this ⊢
    refine this.trans (sum_congr rfl fun j _ => ?_)
    refine sum_adjoin (fun p => L j p (adjoin (E := fun p => Fin n → _) x _ p))
      (fun i => (fun b => z b i, fun b => w b i)) ?_ (fun b hb => ?_) _
    · rw [hid]; exact prod_eq_one fun i _ => ite_eq_left rfl
    · rw [hid]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have h1 : S.pw n ≠ 0 := prodF_ne_zero (T := fun _ => S) fun _ => h0
  rw [← pow, ← pow, key]
  refine (sum_le ψ hG _ y (fun j hj => ψ.res y ⟨_, fun _ _ _ => rfl⟩ hj) (key ▸ h1)).trans_eq ?_
  rw [Fintype.card_fin]

variable {F : PFun P}

theorem val_product_tensor_eq_add (hF : ψ.Extends F id id) {Y : V → Type} [∀ v, Fintype (Y v)] {T : Fam B Z W V X} (hT : T ≠ 0)
    {U : (∀ v, Y v) → ℚ} (hU : U ≠ 0) (y : V → P) :
    ψ.val (fun z w => kr (T z w) U : Fam B Z W V _) y = ψ.val T y + F.val (at' U y) := by
  have e : ψ.val (Fam.ofTen B U) y = F.val (at' U y) := hF U y
  rw [← e, ← ψ.mul y hT (ofTen_ne_zero.2 hU)]
  exact img_eq ψ (Img.reads (Equiv.prodPUnit _).symm (fun w => (w, ())) (g := id) (fun v _ _ h => h v rfl)
    fun _ _ _ => rfl) (Img.reads (Equiv.prodPUnit _) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)

def oneList (m : ℕ) [NeZero m] (b b' : B) : Finset (Fin m) := if b' = b then univ else {0}

theorem oneList_nonempty (m : ℕ) [NeZero m] (b b' : B) : (oneList m b b').Nonempty := by
  unfold oneList; split_ifs <;> simp

theorem val_hold (m : ℕ) [NeZero m] (b : B) (pos : A → P) :
    ψ.val (lab (fun _ : A => b) (oneList m b)) pos = ψ.I b pos * Real.log m := by
  rw [val_listFamily_eq_sum_mul_log_card ψ _ pos (oneList_nonempty m b), sum_eq_single b (fun b' _ h => by simp [oneList, h]) (by simp)]
  congr 1
  · exact I_comp_eq ψ b pos (f := Subtype.val) fun a => ⟨⟨a, rfl⟩, rfl⟩
  · simp [oneList]

theorem mem_and_eq_of_listFamily_ne_zero {node : A → B} {Mb : B → Finset M} {z w x} (h : lab node Mb z w x ≠ 0) :
    (∀ b, z b ∈ Mb b) ∧ ∀ a, x a = z (node a) := by
  by_contra hn
  exact h (ite_eq_right hn)

theorem tell_ineq (hG : 0 < G) (hF : ψ.Extends F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) (m : ℕ)
    [NeZero m] : ψ.I b (fun o : Option A => o.elim q pos) * Real.log m + F.g pos * Real.log m ≤
      ψ.I b pos * Real.log m +
        F.g (fun o : Option A => o.elim q pos) * Real.log (2 * Fintype.card A * m + 1 : ℕ) := by
  classical
  let y : Option A → P := fun o => o.elim q pos
  let S : Finset (Option A) := univ.map Function.Embedding.some
  have hS : ∀ {p : Option A → Prop}, (∀ u ∈ S, p u) ↔ ∀ a, p (some a) := by simp [S]
  let T : Fam B (Fin m) Unit (Option A) fun _ => Fin m := fun z w x =>
    lab (fun _ : A => b) (oneList m b) z w fun a => x (some a)
  have hT : Img T y (lab (fun _ : A => b) (oneList m b)) pos :=
    Img.reads (.refl _) id (Reads.of_map (h := some) (fun _ => rfl) fun _ => id) fun _ _ _ => rfl
  have hT0 : T ≠ 0 := by
    obtain ⟨z, w, x, hx⟩ := fam_ne_zero.1 (listFamily_ne_zero (fun _ : A => b) (oneList_nonempty m b))
    exact fam_ne_zero.2 ⟨z, w, fun o => o.elim 0 x, hx⟩
  obtain ⟨L, e, -, hrel⟩ := tell_relation (X := fun _ : Option A => Fin m) m S (by simp [S]) none (by simp [S])
    fun _ => id
  have mid := degen ψ hG (S := fun z w => labelExtension₂ S none (fun _ => id) (T z w)) (fun z w => hrel (T z w)
    fun x hx => hS.2 fun u => hS.2 fun v => by
      have := (mem_and_eq_of_listFamily_ne_zero hx).2
      exact (this u).trans (this v).symm) y
  rw [val_product_tensor_eq_add ψ hF hT0 (unitOn_ne_zero _), F.unitOn_eq, Fintype.card_fin, card_map, card_univ,
    F.g_congr (y' := y) (by ext p; simp [S, y, Option.exists])] at mid
  have low : Img (fun z w => kr (lab (fun _ : Option A => b) (oneList m b) z w) (unitOn (A := Fin m) S)) y
      (fun z w => labelExtension₂ S none (fun _ => id) (T z w)) y := by
    refine Img.reads (.refl _) id (Reads.of_map (h := id) (fun _ => rfl)
      fun o (a : Fin m × Fin m) => o.elim (0, a.1) fun _ => a) fun z w x => ?_
    simp only [kr, labelExtension₂, T, lab, unitOn, hS, Option.forall, Option.elim, id, Equiv.refl_apply, ← ite_and]
    refine (ite_iff_and ?_).symm
    refine ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h3, ?_, h4⟩, h2⟩,
      fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨fun a => (h3 a).trans h2.symm, h4⟩, h1, h3⟩⟩
    obtain ⟨a⟩ := ‹Nonempty A›
    exact (h1 a).symm.trans (h4 a)
  have low' := img_le ψ low
  rw [val_product_tensor_eq_add ψ hF (listFamily_ne_zero _ (oneList_nonempty m b)) (unitOn_ne_zero _), val_hold, F.unitOn_eq,
    Fintype.card_fin, F.g_congr (y' := pos) (by ext p; simp [S, y])] at low'
  have up := img_le ψ hT
  rw [val_hold] at up
  linarith

theorem I_tell (hG : 0 < G) (hF : ψ.Extends F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) := by
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine le_of_mul_le_mul_right (le_of_const (C := F.g (fun o : Option A => o.elim q pos) *
    Real.log (2 * Fintype.card A + 1)) fun n => ?_) l2
  have h := tell_ineq ψ hG hF b pos q (2 ^ n)
  have h1 : Real.log (2 * Fintype.card A * 2 ^ n + 1 : ℕ) ≤ Real.log (2 * Fintype.card A + 1) + n * Real.log 2 := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
    push_cast; linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (F.g_nonneg fun o : Option A => o.elim q pos)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h
  linarith

theorem move (hF : ψ.Extends F id id) [Nonempty M] (T : Fam B Z W V fun _ => M) (y : V → P) (v : V) (q : P) :
    ψ.val T (Function.update y v q) ≤ ψ.val T y + F.d (y v) q * Real.log (Fintype.card M) := by
  classical
  by_cases h0 : T = 0
  · rw [h0, ψ.zero, ψ.zero, zero_add]
    exact mul_nonneg (F.d_nonneg ..) (Real.log_natCast_nonneg _)
  obtain ⟨a₀⟩ := ‹Nonempty M›
  let y' : Option V → P := fun o => o.elim q y
  let H : (B → Z) → (B → W) → M → (Option V → M) → ℚ := fun z w a x =>
    T z w (Function.update (fun u => x (some u)) v a)
  obtain ⟨L, -, hrel⟩ := transfer_relation (X := fun _ : Option V => M) (some v) none (Option.some_ne_none v) a₀
  have i1 : Img T (Function.update y v q) (fun z w => attachIndex none (H z w)) y' := by
    refine Img.reads (.refl _) id (g := fun x o => o.elim (a₀, x v) fun u => (Function.update x v a₀ u, a₀))
      (fun o x x' h => ?_) fun z w x => by simp [attachIndex, H]
    rcases o with _ | u
    · simp only [Option.elim, h v (Function.update_self ..)]
    · by_cases hu : u = v
      · simp [hu]
      · simp only [Option.elim, Function.update_of_ne hu, h u (Function.update_of_ne hu ..)]
  have i2 : Img (fun z w => attachIndex (some v) (H z w) : Fam B Z W _ _) y' T y := by
    refine Img.reads (.refl _) id (Reads.of_map (h := some) (fun _ => rfl)
      fun u (a : M × M) => if u = v then a.2 else a.1) fun z w x => ?_
    refine congrArg (T z w) (funext fun u => ?_)
    by_cases hu : u = v <;> simp [hu]
  have i3 : Img (fun z w => attachIndex none (H z w) : Fam B Z W _ _) y'
      (fun z w => kr (attachIndex (some v) (H z w)) (unitOn (A := M) {some v, none})) y' :=
    Img.of_res ⟨_, fun z w => congrFun (hrel (H z w))⟩
  have h1 : (fun z w => attachIndex (some v) (H z w) : Fam B Z W _ _) ≠ 0 := fun h => (i1.trans i3).ne_zero h0 (by
    funext z w x; simp only [kr, congrFun (congrFun h z) w, Pi.zero_apply, zero_mul])
  have := img_le ψ (i1.trans i3)
  rw [val_product_tensor_eq_add ψ hF h1 (unitOn_ne_zero _), F.unitOn_pair] at this
  exact this.trans (add_le_add_left (img_le ψ i2) _)

theorem move_all (hF : ψ.Extends F id id) [Nonempty M] (T : Fam B Z W V fun _ => M) (y y' : V → P) :
    ψ.val T y' ≤ ψ.val T y + (∑ v, F.d (y v) (y' v)) * Real.log (Fintype.card M) := by
  have key : ∀ s : Finset V, ψ.val T (s.piecewise y' y) ≤
      ψ.val T y + (∑ v ∈ s, F.d (y v) (y' v)) * Real.log (Fintype.card M) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s hv ih =>
      have := move ψ hF T (s.piecewise y' y) v (y' v)
      rw [piecewise_eq_of_notMem _ _ _ hv] at this
      rw [piecewise_insert, sum_insert hv]
      linarith
  simpa using key univ

theorem I_move (hF : ψ.Extends F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) := by
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have := move_all ψ hF (Fam.bitAt b A) pos pos'
  rw [Fintype.card_bool, Nat.cast_ofNat] at this
  rw [NodeObjectPoint.I, NodeObjectPoint.I, div_le_iff₀ l2, add_mul, div_mul_cancel₀ _ l2.ne']
  exact this

end AbcFoundations.Tiling.NodeObjects
