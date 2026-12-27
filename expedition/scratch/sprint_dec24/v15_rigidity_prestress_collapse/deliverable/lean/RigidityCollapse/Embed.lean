import RigidityCollapse.Local
import RigidityCollapse.Global
/-
Certificates are made of fractions, frameworks have real coordinates. An embedding of the rationals into an
ordered field carries every certificate along, and every ordered field has one.
-/
open Lean.Grind Std
set_option linter.unusedSectionVars false

namespace RigidityCollapse

/-- An embedding of the rationals that respects arithmetic and order. -/
structure Emb {K : Type} [Field K] [LE K] [LT K] (φ : Rat → K) : Prop where
  add : ∀ a b, φ (a + b) = φ a + φ b
  mul : ∀ a b, φ (a * b) = φ a * φ b
  one : φ 1 = 1
  pos : ∀ a, 0 < a → 0 < φ a

theorem apply_if {K : Type} (φ : Rat → K) (c : Prop) [Decidable c] (a b : Rat) :
    φ (if c then a else b) = if c then φ a else φ b := by split <;> rfl

namespace Emb
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {φ : Rat → K} (E : Emb φ)
include E

theorem zero : φ 0 = 0 := by have := E.add 0 0; rw [Rat.add_zero] at this; grind
theorem neg (a : Rat) : φ (-a) = -φ a := by
  have := E.add a (-a); rw [Rat.add_neg_cancel, E.zero] at this; grind
theorem sub (a b : Rat) : φ (a - b) = φ a - φ b := by rw [Rat.sub_eq_add_neg, E.add, E.neg]; grind
theorem lt {a b : Rat} (h : a < b) : φ a < φ b := by
  have := E.pos (b - a) (by grind); rw [E.sub] at this; grind
theorem le {a b : Rat} (h : a ≤ b) : φ a ≤ φ b := by
  by_cases e : a = b
  · rw [e]; exact Std.le_refl _
  · have := E.lt (show a < b by grind); grind
theorem ne {a : Rat} (h : a ≠ 0) : φ a ≠ 0 := by
  rcases lt_or_le 0 a with p | p
  · have := E.pos a p; grind
  · have := E.pos (-a) (by grind); rw [E.neg] at this; grind
theorem inj {a b : Rat} (h : φ a = φ b) : a = b :=
  Classical.byContradiction fun n => E.ne (show a - b ≠ 0 by grind) (by rw [E.sub, h]; grind)

theorem delta (c : Prop) [Decidable c] : φ (if c then 1 else 0) = if c then 1 else 0 := by
  rw [apply_if φ, E.one, E.zero]

variable {α β : Type} [Enum α] [Enum β]

theorem sum (f : α → Rat) : φ (sum f) = RigidityCollapse.sum fun a => φ (f a) := by
  show φ (lsum Enum.elems f) = lsum Enum.elems fun a => φ (f a)
  generalize (Enum.elems : List α) = l
  induction l with
  | nil => exact E.zero
  | cons a l ih => simp only [lsum, E.add, ih]

theorem dot (u v : α → Rat) : φ (dot u v) = RigidityCollapse.dot (fun a => φ (u a)) fun a => φ (v a) := by
  unfold RigidityCollapse.dot; rw [E.sum]; exact sum_congr fun a => E.mul _ _

theorem app (A : β → α → Rat) (v : α → Rat) (r : β) :
    φ (app A v r) = RigidityCollapse.app (fun r a => φ (A r a)) (fun a => φ (v a)) r := E.dot _ _

variable {V ε δ : Type} [Enum V] [DecidableEq V] [Enum ε] [Enum δ]

theorem diff (G : Graph V ε) (v : V × δ → Rat) (e : ε) :
    (fun c => φ (diff G v e c)) = RigidityCollapse.diff G (fun x => φ (v x)) e := funext fun _ => E.sub _ _

theorem rig (G : Graph V ε) (p : V × δ → Rat) :
    (fun e x => φ (rig G p e x)) = RigidityCollapse.rig G fun x => φ (p x) := funext fun e => funext fun x => by
  unfold RigidityCollapse.rig
  rw [E.mul, E.sub, E.delta, E.delta, ← E.diff]

theorem motion {G : Graph V ε} {p v : V × δ → Rat} (h : Motion G p v) :
    Motion G (fun x => φ (p x)) fun x => φ (v x) := fun e => by
  rw [← E.rig, ← E.app, h e, E.zero]

theorem stress {G : Graph V ε} {p : V × δ → Rat} {w : ε → Rat} (h : Stress G p w) :
    Stress G (fun x => φ (p x)) fun e => φ (w e) := fun x => by
  have := Emb.app E (tr (RigidityCollapse.rig G p)) w x
  rw [show RigidityCollapse.app (tr (RigidityCollapse.rig G p)) w x = 0 from h x, E.zero] at this
  rw [← E.rig]; exact this.symm

theorem bilin (G : Graph V ε) (w : ε → Rat) (u v : V × δ → Rat) : φ (bilin G w u v)
    = RigidityCollapse.bilin G (fun e => φ (w e)) (fun x => φ (u x)) fun x => φ (v x) := by
  unfold RigidityCollapse.bilin; rw [E.sum]
  exact sum_congr fun e => by rw [E.mul, E.dot, E.diff, E.diff]

theorem triv {d : Nat} (p : V × Fin d → Rat) (k : Pair d) :
    (fun x => φ (triv p k x)) = RigidityCollapse.triv (fun x => φ (p x)) k := funext fun x => by
  unfold RigidityCollapse.triv
  rw [apply_if φ, apply_if φ, E.sub, apply_if φ, apply_if φ, E.one, E.zero]

theorem ldl {n : Nat} {H L : Fin n → Fin n → Rat} {D : Fin n → Rat} (h : LDL H L D) :
    LDL (fun i j => φ (H i j)) (fun i j => φ (L i j)) fun k => φ (D k) where
  one i := by rw [h.one, E.one]
  lower i k l := by rw [h.lower i k l, E.zero]
  prod i j := by rw [h.prod, E.sum]; exact sum_congr fun k => by rw [E.mul, E.mul]

end Emb

theorem emb_id : Emb fun q : Rat => q := ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ h => h⟩

section OfRat
attribute [local instance] Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- The fraction `q` read in `K`. -/
def ofRat (q : Rat) : K := ((q.num : Int) : K) * ((q.den : Int) : K)⁻¹

theorem int_pos {z : Int} (h : 0 < z) : (0 : K) < ((z : Int) : K) := by
  rcases lt_or_le (0 : K) ((z : Int) : K) with k | k
  · exact k
  · rw [← Ring.intCast_zero] at k
    have := OrderedRing.le_of_intCast_le_intCast (R := K) z 0 k
    omega

theorem ofRat_mkRat (n : Int) {d : Nat} (hd : d ≠ 0) :
    ofRat (mkRat n d) = ((n : Int) : K) * ((d : Int) : K)⁻¹ := by
  have e := (Rat.mkRat_eq_iff (mkRat n d).den_nz hd).1 (Rat.mkRat_self (mkRat n d))
  have e' := congrArg (fun z : Int => (z : K)) e
  simp only [Ring.intCast_mul] at e'
  have p := int_pos (K := K) (show (0 : Int) < (d : Int) by omega)
  have q := int_pos (K := K) (show (0 : Int) < ((mkRat n d).den : Int) by have := (mkRat n d).den_pos; omega)
  unfold ofRat
  generalize (((mkRat n d).num : Int) : K) = a at *
  generalize (((mkRat n d).den : Int) : K) = b at *
  generalize ((d : Int) : K) = c at *
  generalize ((n : Int) : K) = z at *
  have : b ≠ 0 := by grind
  have : c ≠ 0 := by grind
  grind

/-- **Every ordered field contains the rationals**, so statements about all embeddings are never empty. -/
theorem emb_ofRat : Emb (ofRat : Rat → K) where
  add a b := by
    have ha := a.den_nz; have hb := b.den_nz
    have p := int_pos (K := K) (show (0 : Int) < (a.den : Int) by omega)
    have q := int_pos (K := K) (show (0 : Int) < (b.den : Int) by omega)
    rw [Rat.add_def', ofRat_mkRat _ (Nat.mul_ne_zero ha hb), Int.natCast_mul, Ring.intCast_mul, Ring.intCast_add,
      Ring.intCast_mul, Ring.intCast_mul]
    unfold ofRat
    generalize ((a.den : Int) : K) = c at *
    generalize ((b.den : Int) : K) = d at *
    have : c ≠ 0 := by grind
    have : d ≠ 0 := by grind
    grind
  mul a b := by
    have ha := a.den_nz; have hb := b.den_nz
    have p := int_pos (K := K) (show (0 : Int) < (a.den : Int) by omega)
    have q := int_pos (K := K) (show (0 : Int) < (b.den : Int) by omega)
    rw [Rat.mul_def', ofRat_mkRat _ (Nat.mul_ne_zero ha hb), Int.natCast_mul, Ring.intCast_mul, Ring.intCast_mul]
    unfold ofRat
    generalize ((a.den : Int) : K) = c at *
    generalize ((b.den : Int) : K) = d at *
    have : c ≠ 0 := by grind
    have : d ≠ 0 := by grind
    grind
  one := by
    show ((1 : Int) : K) * ((1 : Int) : K)⁻¹ = 1
    rw [Ring.intCast_one]; grind
  pos a h := mul_pos
    (int_pos (by have := Rat.num_nonneg.2 (Std.le_of_lt h); have := mt Rat.num_eq_zero.1 (show a ≠ 0 by grind); omega))
    (inv_pos (int_pos (by have := a.den_pos; omega)))

end OfRat

/-! ### What a rigidity certificate says -/

section Proofs
variable {V ε : Type} [Enum V] [DecidableEq V] [Enum ε] [DecidableEq ε] {d : Nat} {μ ν : Type} [Enum μ] [Enum ν]
  [DecidableEq μ] [DecidableEq ν]

/-- The identities behind a rigidity certificate: flexes `f` and self-stresses `z` with dual vectors, and a matrix `X`
such that `X R` and `R X` differ from the identity by the listed vectors only. -/
structure RigidityProof {K : Type} [Field K] (G : Graph V ε) (p : V × Fin d → K) (f : μ → V × Fin d → K)
    (z : ν → ε → K) (f' : Pair d ⊕ μ → V × Fin d → K) (z' : ν → ε → K) (X : V × Fin d → ε → K) : Prop where
  flex : ∀ i, Motion G p (f i)
  stress : ∀ j, Stress G p (z j)
  dual : ∀ i j, dot (f' i) (Sum.elim (triv p) f j) = if j = i then 1 else 0
  dual' : ∀ i j, dot (z' i) (z j) = if j = i then 1 else 0
  complete : ∀ x y, (sum fun e => X x e * rig G p e y) + (sum fun i => Sum.elim (triv p) f i x * f' i y)
    = if y = x then 1 else 0
  complete' : ∀ e e', (sum fun x => X x e * rig G p e' x) + (sum fun j => z j e * z' j e') = if e' = e then 1 else 0

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem RigidityProof.map {φ : Rat → K} (E : Emb φ) {G : Graph V ε} {p : V × Fin d → Rat}
    {f : μ → V × Fin d → Rat} {z : ν → ε → Rat} {f' : Pair d ⊕ μ → V × Fin d → Rat} {z' : ν → ε → Rat}
    {X : V × Fin d → ε → Rat} (h : RigidityProof G p f z f' z' X) :
    RigidityProof G (fun x => φ (p x)) (fun i x => φ (f i x)) (fun j e => φ (z j e)) (fun i x => φ (f' i x))
      (fun j e => φ (z' j e)) fun x e => φ (X x e) := by
  have el : ∀ i, Sum.elim (triv fun x => φ (p x)) (fun i x => φ (f i x)) i
      = fun x => φ (Sum.elim (triv p) f i x) := by
    rintro (k | i)
    · exact (E.triv p k).symm
    · rfl
  refine ⟨fun i => E.motion (h.flex i), fun j => E.stress (h.stress j), fun i j => ?_, fun i j => ?_, fun x y => ?_,
    fun e e' => ?_⟩
  · rw [el, ← E.dot, h.dual, E.delta]
  · rw [← E.dot, h.dual', E.delta]
  · rw [← E.delta, ← h.complete, E.add, E.sum, E.sum, ← E.rig]
    refine congr (congrArg _ (sum_congr fun e => (E.mul _ _).symm)) (sum_congr fun i => ?_)
    rw [el, E.mul]
  · rw [← E.delta, ← h.complete', E.add, E.sum, E.sum, ← E.rig]
    exact congr (congrArg _ (sum_congr fun e => (E.mul _ _).symm)) (sum_congr fun i => (E.mul _ _).symm)

variable {G : Graph V ε} {p : V × Fin d → K} {f : μ → V × Fin d → K} {z : ν → ε → K}
  {f' : Pair d ⊕ μ → V × Fin d → K} {z' : ν → ε → K} {X : V × Fin d → ε → K} (h : RigidityProof G p f z f' z' X)
include h

/-- The listed motions are a basis of all first-order motions. -/
theorem RigidityProof.motions : DualBasis (Motion G p) (Sum.elim (triv p) f) f' := by
  refine ⟨?_, h.dual, fun v hv x => ?_⟩
  · rintro (k | i)
    · exact triv_motion G (triv_mem p k)
    · exact h.flex i
  · rw [resolve (h.complete x) v, sum_eq_zero fun e => by rw [show dot (rig G p e) v = 0 from hv e]; grind]
    rw [sum_congr (g := fun i => dot (f' i) v * Sum.elim (triv p) f i x) fun i => by grind]; grind

/-- The listed self-stresses are a basis of all self-stresses. -/
theorem RigidityProof.stresses : DualBasis (Stress G p) z z' := by
  refine ⟨h.stress, h.dual', fun s hs e => ?_⟩
  rw [resolve (A := tr (rig G p)) (c := fun x => X x e) (h.complete' e) s, sum_eq_zero fun x => by
    rw [show dot (tr (rig G p) x) s = 0 from hs x]; grind]
  rw [sum_congr (g := fun j => dot (z' j) s * z j e) fun j => by grind]; grind

theorem RigidityProof.faithful : Faithful p := by
  intro t W s e
  have all : ∀ k : Pair d, (fun x : Fin d × Fin d => if x.1 = x.2 then t x.1 else W x.1 x.2) k.1 = 0 := by
    intro k
    have i := h.motions.basis.indep
      (Sum.elim (fun k => (fun x : Fin d × Fin d => if x.1 = x.2 then t x.1 else W x.1 x.2) k.1) fun _ => 0)
      (fun x => by
        rw [sum_sum]; simp only [Sum.elim]
        rw [sum_eq_zero (f := fun i => 0 * f i x) fun i => by grind,
          triv_comb p (fun x : Fin d × Fin d => if x.1 = x.2 then t x.1 else W x.1 x.2) x.1 x.2]
        have := e x.1 x.2
        simp only [ite_true]
        rw [sum_congr (g := fun b => W x.2 b * p (x.1, b)) fun b => by
          by_cases h1 : x.2 < b
          · have : x.2 ≠ b := by omega
            simp only [h1, this, ite_true, ite_false]
          · by_cases h2 : b < x.2
            · have : b ≠ x.2 := by omega
              simp only [h1, h2, this, ite_true, ite_false]; rw [s x.2 b]
            · have : x.2 = b := by omega
              subst this
              have := s x.2 x.2
              simp only [h1, ite_false]; rw [show W x.2 x.2 = 0 by grind]]
        grind) (.inl k)
    exact i
  refine ⟨fun c => ?_, fun a b => ?_⟩
  · simpa using all ⟨(c, c), Nat.le_refl _⟩
  · by_cases ab : a = b
    · subst ab; have := s a a; grind
    · by_cases l : a ≤ b
      · simpa [ab] using all ⟨(a, b), l⟩
      · have ba : ¬ b = a := fun e => ab e.symm
        have : W b a = 0 := by simpa [ba] using all ⟨(b, a), by simp; omega⟩
        rw [s a b, this]; grind

/-- **Exact numbers of flexes and self-stresses.** -/
theorem RigidityProof.count : Flexes G p (card μ) ∧ Stresses G p (card ν) :=
  ⟨⟨_, _, (triv_basis h.faithful).dim, h.motions.basis.dim, card_sum _ _⟩, h.stresses.basis.dim⟩

end Proofs
end RigidityCollapse
