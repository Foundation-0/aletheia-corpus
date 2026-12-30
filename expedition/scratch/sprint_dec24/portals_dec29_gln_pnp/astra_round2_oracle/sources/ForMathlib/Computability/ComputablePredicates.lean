import ForMathlib.Computability.PrimitiveRecursiveCubes

namespace ComputabilityAndHeights.ComputableClosure

attribute [fun_prop] Computable

variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

@[fun_prop] theorem id' : Computable fun a : α => a := Computable.id

@[fun_prop] theorem const (s : σ) : Computable fun _ : α => s := Computable.const s

@[fun_prop] theorem comp {f : β → σ} {g : α → β} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f (g a) := hf.comp hg

@[fun_prop] theorem pair {f : α → β} {g : α → γ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => (f a, g a) := hf.pair hg

@[fun_prop] theorem fst {f : α → β × γ} (hf : Computable f) : Computable fun a => (f a).1 :=
  Computable.fst.comp hf

@[fun_prop] theorem snd {f : α → β × γ} (hf : Computable f) : Computable fun a => (f a).2 :=
  Computable.snd.comp hf

@[fun_prop] theorem finApply {n : ℕ} (i : Fin n) : Computable fun f : Fin n → σ => f i :=
  (PrimitiveRecursiveCubes.app Primrec.id i).to_comp

theorem two {f : β → γ → σ} (h : Primrec₂ f) {g : α → β} {k : α → γ} (hg : Computable g)
    (hk : Computable k) : Computable fun a => f (g a) (k a) := h.to_comp.comp hg hk

@[fun_prop] theorem finPi {n : ℕ} {f : α → Fin n → σ} (hf : ∀ i, Computable fun a => f a i) :
    Computable fun a i => f a i := by
  induction n with
  | zero => exact (Computable.const default).of_eq fun _ => Subsingleton.elim _ _
  | succ n ih =>
    have h := (PrimitiveRecursiveCubes.cons (α := σ × (Fin n → σ)) Primrec.fst Primrec.snd).to_comp.comp
      ((hf 0).pair (ih fun i => hf i.succ))
    exact h.of_eq fun a => Fin.cons_self_tail (f a)

section Nat
variable {f g : α → ℕ} (hf : Computable f) (hg : Computable g)
include hf

@[fun_prop] theorem succ : Computable fun a => (f a).succ := Computable.succ.comp hf
@[fun_prop] theorem range : Computable fun a => List.range (f a) :=
  Primrec.list_range.to_comp.comp hf
@[fun_prop] theorem natCast : Computable fun a => (f a : ℤ) := PrimitiveRecursiveCubes.natCast.to_comp.comp hf
@[fun_prop] theorem computable_integerList : Computable fun a => PrimitiveRecursiveCubes.integerList (f a) := PrimitiveRecursiveCubes.intList_primrec.to_comp.comp hf
@[fun_prop] theorem unpair : Computable fun a => (f a).unpair := Computable.unpair.comp hf

@[fun_prop] theorem factorial : Computable fun a => (f a).factorial :=
  (Computable.nat_rec hf (Computable.const 1) (h := fun _ x => (x.1 + 1) * x.2)
    (two Primrec.nat_mul (succ (fst Computable.snd)) (snd Computable.snd))).of_eq fun a => by
    induction f a with
    | zero => rfl
    | succ n ih => simp [Nat.factorial, ← ih]

include hg
@[fun_prop] theorem add : Computable fun a => f a + g a := two Primrec.nat_add hf hg
@[fun_prop] theorem sub : Computable fun a => f a - g a := two Primrec.nat_sub hf hg
@[fun_prop] theorem mul : Computable fun a => f a * g a := two Primrec.nat_mul hf hg
@[fun_prop] theorem div : Computable fun a => f a / g a := two Primrec.nat_div hf hg
@[fun_prop] theorem mod : Computable fun a => f a % g a := two Primrec.nat_mod hf hg
@[fun_prop] theorem max : Computable fun a => max (f a) (g a) := two Primrec.nat_max hf hg
@[fun_prop] theorem min : Computable fun a => min (f a) (g a) := two Primrec.nat_min hf hg
@[fun_prop] theorem natPair : Computable fun a => Nat.pair (f a) (g a) :=
  two Primrec₂.natPair hf hg
@[fun_prop] theorem pow : Computable fun a => f a ^ g a :=
  two (Primrec₂.unpaired'.1 Nat.Primrec.pow) hf hg
@[fun_prop] theorem gcd : Computable fun a => Nat.gcd (f a) (g a) :=
  (PrimitiveRecursiveCubes.natGcd Primrec.fst Primrec.snd).to_comp.comp (hf.pair hg)

end Nat

section Int
variable {f g : α → ℤ} (hf : Computable f) (hg : Computable g)
include hf

@[fun_prop] theorem intNeg : Computable fun a => -f a := (PrimitiveRecursiveCubes.neg Primrec.id).to_comp.comp hf
@[fun_prop] theorem natAbs : Computable fun a => (f a).natAbs :=
  (PrimitiveRecursiveCubes.natAbs Primrec.id).to_comp.comp hf
@[fun_prop] theorem toNat : Computable fun a => (f a).toNat := PrimitiveRecursiveCubes.pos.to_comp.comp hf
@[fun_prop] theorem intPow {n : α → ℕ} (hn : Computable n) : Computable fun a => f a ^ n a :=
  (PrimitiveRecursiveCubes.pow Primrec.fst Primrec.snd).to_comp.comp (hf.pair hn)

include hg
@[fun_prop] theorem intAdd : Computable fun a => f a + g a :=
  (PrimitiveRecursiveCubes.add Primrec.fst Primrec.snd).to_comp.comp (hf.pair hg)
@[fun_prop] theorem intSub : Computable fun a => f a - g a :=
  (PrimitiveRecursiveCubes.sub Primrec.fst Primrec.snd).to_comp.comp (hf.pair hg)
@[fun_prop] theorem intMul : Computable fun a => f a * g a :=
  (PrimitiveRecursiveCubes.mul Primrec.fst Primrec.snd).to_comp.comp (hf.pair hg)

end Int

@[fun_prop] theorem encode {f : α → β} (hf : Computable f) :
    Computable fun a => Encodable.encode (f a) := Computable.encode.comp hf

@[fun_prop] theorem cond {c : α → Bool} {f g : α → σ} (hc : Computable c) (hf : Computable f)
    (hg : Computable g) : Computable fun a => cond (c a) (f a) (g a) := hc.cond hf hg

theorem ite {c : α → Prop} [DecidablePred c] {f g : α → σ} (hc : ComputablePred c)
    (hf : Computable f) (hg : Computable g) : Computable fun a => if c a then f a else g a := by
  simpa [Bool.cond_decide] using hc.decide.cond hf hg

@[fun_prop] theorem iterate {h : α → σ → σ} {n : α → ℕ} {g : α → σ}
    (hh : Computable fun x : α × σ => h x.1 x.2) (hn : Computable n) (hg : Computable g) :
    Computable fun a => (h a)^[n a] (g a) :=
  (Computable.nat_rec hn hg (h := fun a x => h a x.2)
    (hh.comp (Computable.fst.pair (snd Computable.snd)))).of_eq fun a => by
    induction n a with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ← ih]

section List
variable {f g : α → List β} (hf : Computable f)
include hf

@[fun_prop] theorem cons {x : α → β} (hx : Computable x) : Computable fun a => x a :: f a :=
  Computable.list_cons.comp hx hf
@[fun_prop] theorem append (hg : Computable g) : Computable fun a => f a ++ g a :=
  Computable.list_append.comp hf hg
@[fun_prop] theorem length : Computable fun a => (f a).length := Computable.list_length.comp hf
@[fun_prop] theorem reverse : Computable fun a => (f a).reverse := Computable.list_reverse.comp hf
@[fun_prop] theorem tail : Computable fun a => (f a).tail := Primrec.list_tail.to_comp.comp hf

@[fun_prop] theorem getD {n : α → ℕ} {d : α → β} (hn : Computable n) (hd : Computable d) :
    Computable fun a => (f a).getD (n a) (d a) :=
  (Computable.option_getD (Computable.list_getElem?.comp hf hn) hd).of_eq fun a => by simp

@[fun_prop] theorem idxOf [DecidableEq β] {x : α → β} (hx : Computable x) :
    Computable fun a => (f a).idxOf (x a) := two Primrec.list_idxOf hx hf

@[fun_prop] theorem foldl {h : α → σ → β → σ} {s : α → σ}
    (hh : Computable fun x : α × σ × β => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldl (h a) (s a) := by
  have h1 : Computable₂ fun (a : α) (x : ℕ × σ) =>
      (Option.casesOn (f a)[x.1]? x.2 (h a x.2) : σ) :=
    Computable.option_casesOn (o := fun y : α × ℕ × σ => (f y.1)[y.2.1]?)
      (Computable.list_getElem?.comp (hf.comp Computable.fst) (fst Computable.snd))
      (snd Computable.snd)
      (hh.comp ((fst Computable.fst).pair ((snd (snd Computable.fst)).pair Computable.snd)))
  refine (Computable.nat_rec (length hf) hs h1).of_eq fun a => ?_
  suffices ∀ n, Nat.rec (motive := fun _ => σ) (s a)
      (fun y IH => (Option.casesOn (f a)[y]? IH (h a IH) : σ)) n =
      ((f a).take n).foldl (h a) (s a) by simpa using this (f a).length
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.take_add_one, List.foldl_append, ← ih]
    cases h2 : (f a)[n]? <;> simp [h2]

@[fun_prop] theorem foldr {h : α → β → σ → σ} {s : α → σ}
    (hh : Computable fun x : α × β × σ => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldr (h a) (s a) :=
  (foldl (reverse hf) (h := fun a x y => h a y x)
    (hh.comp (Computable.fst.pair ((snd Computable.snd).pair (fst Computable.snd)))) hs).of_eq
    fun a => by simp [List.foldl_reverse]

@[fun_prop] theorem map {h : α → β → σ} (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).map (h a) :=
  (foldr hf (h := fun a b l => h a b :: l) (s := fun _ => [])
    (cons (snd Computable.snd) (hh.comp (Computable.fst.pair (fst Computable.snd))))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

@[fun_prop] theorem flatMap {h : α → β → List σ} (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).flatMap (h a) :=
  (foldr hf (h := fun a b l => h a b ++ l) (s := fun _ => [])
    (append (hh.comp (Computable.fst.pair (fst Computable.snd))) (snd Computable.snd))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

@[fun_prop] theorem filter {h : α → β → Bool} (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).filter (h a) :=
  (foldr hf (h := fun a b l => bif h a b then b :: l else l) (s := fun _ => [])
    (cond (hh.comp (Computable.fst.pair (fst Computable.snd)))
      (cons (snd Computable.snd) (fst Computable.snd)) (snd Computable.snd))
    (Computable.const _)).of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons b l ih => cases h2 : h a b <;> simp [h2, ← ih]

@[fun_prop] theorem sublists : Computable fun a => (f a).sublists' :=
  (foldr hf (h := fun _ b (l : List (List β)) => l ++ l.map fun x => b :: x) (s := fun _ => [[]])
    (by fun_prop) (Computable.const _)).of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons b l ih => simp [List.sublists'_cons, ← ih]

end List

@[fun_prop] theorem natSum {f : α → List ℕ} (hf : Computable f) : Computable fun a => (f a).sum :=
  (foldr hf (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction f a <;> simp [*]

@[fun_prop] theorem intSum {f : α → List ℤ} (hf : Computable f) : Computable fun a => (f a).sum :=
  (foldr hf (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction f a <;> simp [*]

@[fun_prop] theorem replicate {n : α → ℕ} {x : α → β} (hn : Computable n) (hx : Computable x) :
    Computable fun a => List.replicate (n a) (x a) :=
  (map (range hn) (h := fun a _ => x a) (by fun_prop)).of_eq fun a => by simp

section Pred
variable {p q : α → Prop}

theorem pcomp {p : β → Prop} (hp : ComputablePred p) {g : α → β} (hg : Computable g) :
    ComputablePred fun a => p (g a) := by
  classical
  exact (hp.decide.comp hg).computablePred

theorem computablePred_and (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a => p a ∧ q a := by
  classical
  exact Computable.computablePred ((two Primrec.and hp.decide hq.decide).of_eq fun a => by simp)

theorem computablePred_or₂ (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a => p a ∨ q a :=
  (computablePred_and hp.not hq.not).not.of_eq fun _ => by tauto

theorem computablePred_imp (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a => p a → q a :=
  (computablePred_and hp hq.not).not.of_eq fun _ => by tauto

theorem computablePred_iff (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a => p a ↔ q a :=
  (computablePred_and (computablePred_imp hp hq) (computablePred_imp hq hp)).of_eq fun _ => by tauto

theorem peq {f g : α → β} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a = g a :=
  pcomp (PrimrecPred.computablePred (Primrec.eq (α := β))) (hf.pair hg)

theorem ple {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a ≤ g a :=
  pcomp (PrimrecPred.computablePred Primrec.nat_le) (hf.pair hg)

theorem computablePred_lt₂ {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a < g a := ple (succ hf) hg

theorem computablePred_dvd₂ {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a ∣ g a :=
  (peq (mod hg hf) (const 0)).of_eq fun _ => (Nat.dvd_iff_mod_eq_zero ..).symm

theorem computablePred_int_dvd {f g : α → ℤ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a ∣ g a :=
  (computablePred_dvd₂ (natAbs hf) (natAbs hg)).of_eq fun _ => Int.natAbs_dvd_natAbs

theorem computablePred_forall_mem_list {r : α → β → Prop} (hr : ComputablePred fun x : α × β => r x.1 x.2) {l : α → List β}
    (hl : Computable l) : ComputablePred fun a => ∀ b ∈ l a, r a b := by
  classical
  exact (peq (filter hl (h := fun a b => decide (r a b)) hr.decide) hl).of_eq fun a => by simp

theorem computablePred_exists_mem₂ {r : α → β → Prop} (hr : ComputablePred fun x : α × β => r x.1 x.2) {l : α → List β}
    (hl : Computable l) : ComputablePred fun a => ∃ b ∈ l a, r a b :=
  (computablePred_forall_mem_list (r := fun a b => ¬ r a b) hr.not hl).not.of_eq fun _ => by simp

theorem computablePred_mem_list {x : α → β} {l : α → List β} (hx : Computable x) (hl : Computable l) :
    ComputablePred fun a => x a ∈ l a :=
  (computablePred_exists_mem₂ (r := fun a b => b = x a) (peq (by fun_prop) (by fun_prop)) hl).of_eq fun _ => by simp

theorem computablePred_forall_finite₂ {ι : Type} [Finite ι] {r : ι → α → Prop} (hr : ∀ i, ComputablePred (r i)) :
    ComputablePred fun a => ∀ i, r i a := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ComputablePred fun a => ∀ i ∈ s, r i a from
    (this Finset.univ).of_eq fun _ => by simp
  intro s
  induction s using Finset.induction_on with
  | empty => exact (peq (const 0) (const 0)).of_eq fun _ => by simp
  | insert i s _ ih => exact (computablePred_and (hr i) ih).of_eq fun _ => by simp

theorem pprime {f : α → ℕ} (hf : Computable f) : ComputablePred fun a => (f a).Prime :=
  (computablePred_and (ple (const 2) hf) (computablePred_forall_mem_list (r := fun a m => m ∣ f a → m = 1)
    (computablePred_imp (computablePred_dvd₂ (by fun_prop) (by fun_prop)) (peq (by fun_prop) (by fun_prop))) (range hf))).of_eq
    fun _ => by simp [Nat.prime_def_lt]

end Pred

example (R : ℕ → List β) (hR : Computable R) (d : β) :
    Computable fun x : (ℕ × ℕ) × List β × (Fin 2 → Fin 2 → ℤ × ℤ) =>
      ((R (x.1.1 + 2)).map fun z => (z, x.2.1.getD x.1.2 d, (x.2.2 0 1).1 * 2),
        fun i j : Fin 2 => x.2.2 j i, [x.1.1, x.1.2.factorial]) := by
  fun_prop

end ComputabilityAndHeights.ComputableClosure
