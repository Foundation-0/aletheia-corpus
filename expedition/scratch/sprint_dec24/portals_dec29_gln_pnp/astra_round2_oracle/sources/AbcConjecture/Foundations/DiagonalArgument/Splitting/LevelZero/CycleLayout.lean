module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.LevelZero.OperationAlphabet
public import Mathlib.GroupTheory.Perm.Cycle.Basic

@[expose] public section

namespace AbcFoundations.Diagonal.Splitting
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma cyc (α : Type) [Fintype α] : ∃ c : Equiv.Perm α, ∀ (β : Type) (f : α → β), (∀ a, f a = f (c a)) →
    ∀ a b, f a = f b := by
  obtain ⟨c, h, -⟩ := (univ : Finset α).exists_cycleOn
  refine ⟨c, fun β f hf a b => ?_⟩
  obtain ⟨n, -, rfl⟩ := h.exists_pow_eq (mem_univ a) (mem_univ b)
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ← hf, ih]

lemma cyc_fibre {Y Z : Type} [Fintype Y] (v : Y → Z) : ∃ σ : Equiv.Perm Y, (∀ p, v (σ p) = v p) ∧
    ∀ (β : Type) (w : Y → β), (∀ p, w p = w (σ p)) → ∀ p q, v q = v p → w p = w q := by
  choose c hc using fun z => cyc {p // v p = z}
  refine ⟨(Equiv.sigmaFiberEquiv v).permCongr (Equiv.Perm.sigmaCongrRight c), fun p => (c (v p) ⟨p, rfl⟩).2,
    fun β w h p q e => hc (v p) _ (fun q => w q) (fun ⟨q, e⟩ => ?_) ⟨p, rfl⟩ ⟨q, e⟩⟩
  generalize v p = z at e
  subst e
  exact h q

abbrev CopyCycleNode (C A Pl U : Type) := C × A ⊕ Option (Pl ⊕ U)

namespace CopyCycleNode
variable {C A Pl U : Type} {T T' l : ℕ} (ε : Bits T' × Bits l ≃+ Bits T) (arg : C → A → Bits T × (Pl ⊕ U))

def vr : CopyCycleNode C A Pl U → Option (Pl ⊕ U) := Sum.elim (fun p => some (arg p.1 p.2).2) id
def off : CopyCycleNode C A Pl U → Bits T' := Sum.elim (fun p => (ε.symm (arg p.1 p.2).1).1) 0
def rot (ρ : Equiv.Perm A) : Equiv.Perm (CopyCycleNode C A Pl U) := ((Equiv.refl C).prodCongr ρ).sumCongr (.refl _)
def st : CopyCycleNode C A Pl U × Bits T' → Option A → Option (Option (Pl × Bits T'))
  | (.inl _, _), _ => some none
  | (.inr (some (.inl o)), g), none => some (some (o, g))
  | (.inr (some (.inr _)), _), none => some none
  | (.inr none, _), none => none
  | (.inr _, _), some _ => none

lemma st_unique (o : Pl × Bits T') :
    ∃! p : (CopyCycleNode C A Pl U × Bits T') × Option A, st p.1 p.2 = some (some o) := by
  refine ⟨((.inr (some (.inl o.1)), o.2), none), rfl, ?_⟩
  rintro ⟨⟨c | _ | p | p, g⟩, _ | i⟩ <;> simp [st]
  rintro rfl
  simp

variable (x : Pl × Bits T' → BitWord l)
def wd (u : Bits T → U → F) : Option (Pl ⊕ U) → Bits T' → BitWord l
  | none, _ => 0
  | some (.inl o), g => x (o, g)
  | some (.inr j), g => fun q => u (ε (g, q)) j
def own (u : Bits T → U → F) (p : CopyCycleNode C A Pl U) (g : Bits T') : BitWord l := wd ε x u (vr arg p) (g + off ε arg p)
def cycleCellAssignment (u : Bits T → U → F) : CopyCycleNode C A Pl U × Bits T' → Option A → BitWord l
  | (p, g), none => own ε arg x u p g
  | (.inl c, g), some r => own ε arg x u (.inl (c.1, r)) g
  | (.inr _, _), some _ => 0

structure Cons (σ : Equiv.Perm (CopyCycleNode C A Pl U)) (ρ : Equiv.Perm A) (a : CopyCycleNode C A Pl U × Bits T' → Option A → BitWord l) :
    Prop where
  sat : ∀ v i, Sat x (st v i) (a v i)
  own : ∀ c t g, a (.inl (c, t), g) (some t) = a (.inl (c, t), g) none
  var : ∀ p g, a (p, g) none = a (σ p, g + (off ε arg p - off ε arg (σ p))) none
  fac : ∀ p g r, a (p, g) (some r) = a (rot ρ p, g) (some r)

variable {σ : Equiv.Perm (CopyCycleNode C A Pl U)} {ρ : Equiv.Perm A}
lemma assignment_injective : (cycleCellAssignment ε arg x).Injective := fun u u' e => by
  ext G j
  simpa [cycleCellAssignment, own, wd, vr, off] using congrFun₃ e (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2

lemma consistent_assignment (s1 : ∀ p, vr arg (σ p) = vr arg p) (u : Bits T → U → F) : Cons ε arg x σ ρ (cycleCellAssignment ε arg x u) where
  sat := by rintro ⟨c | _ | p | p, g⟩ (_ | i) <;> simp [st, Sat, cycleCellAssignment, own, wd, vr, off]
  own c t g := rfl
  var p g := by simp only [cycleCellAssignment, own, s1, add_assoc, sub_add_cancel]
  fac := by rintro (c | c) g r <;> rfl

variable {ε arg x} in
lemma Cons.eq_assignment {a} (h : Cons ε arg x σ ρ a)
    (s2 : ∀ (β : Type) (w : CopyCycleNode C A Pl U → β), (∀ p, w p = w (σ p)) → ∀ p q, vr arg q = vr arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : A → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t') :
    a = cycleCellAssignment ε arg x fun G j => a (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2 := by
  generalize hu : (fun G j => a (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2) = u
  have k : ∀ p g, a (p, g) none = CopyCycleNode.own ε arg x u p g := fun p g => by
    have e1 := s2 _ (fun q => a (q, g + off ε arg p - off ε arg q) none)
      (fun q => by rw [h.var]; congr 2; abel) p (.inr (vr arg p)) rfl
    simp only [add_sub_cancel_right, show off ε arg (.inr (vr arg p)) = 0 from rfl, sub_zero] at e1
    have e2 := h.sat (.inr (vr arg p), g + off ε arg p) none
    rw [e1, CopyCycleNode.own]
    generalize vr arg p = v at e2 ⊢
    rcases v with _ | o | j
    exacts [e2, e2, by ext q; simp [wd, ← hu]]
  ext1 ⟨p, g⟩
  ext1 i
  rcases i with _ | r
  · exact k p g
  rcases p with ⟨c, t⟩ | v
  · exact (r2 _ (fun t => a (.inl (c, t), g) (some r)) (fun t => h.fac _ g r) t r).trans ((h.own c r g).trans (k _ g))
  · have := h.sat (.inr v, g) (some r)
    rcases v with _ | o | j <;> exact this

variable [Fintype C] [Fintype A] [Fintype Pl] [Fintype U]
lemma sum_cons (s1 : ∀ p, vr arg (σ p) = vr arg p)
    (s2 : ∀ (β : Type) (w : CopyCycleNode C A Pl U → β), (∀ p, w p = w (σ p)) → ∀ p q, vr arg q = vr arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : A → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t')
    (Φ : (CopyCycleNode C A Pl U × Bits T' → Option A → BitWord l) → WeightRing) :
    ∑ u, Φ (cycleCellAssignment ε arg x u) = ∑ a, ind (Cons ε arg x σ ρ a) * Φ a :=
  Fintype.sum_of_injective _ (assignment_injective ε arg x) _ _
    (fun a ha => by rw [ind_neg fun h => ha ⟨_, (h.eq_assignment s2 r2).symm⟩, zero_mul])
    fun u => by rw [ind_pos (consistent_assignment ε arg x s1 u), one_mul]

lemma prod_factors_assignment (φ : C → (A → F) → WeightRing) (t₀ : A) (u : Bits T → U → F) :
    ∏ g, ∏ c, ∏ q, φ c (fun r => cycleCellAssignment ε arg x u (.inl (c, t₀), g) (some r) (q + (ε.symm (arg c r).1).2)) =
      ∏ G, ∏ c, φ c fun r => Sum.elim (fun o => x (o, (ε.symm (G + (arg c r).1)).1) (ε.symm (G + (arg c r).1)).2)
        (u (G + (arg c r).1)) (arg c r).2 := by
  rw [← ε.toEquiv.prod_comp, Fintype.prod_prod_type]
  refine prod_congr rfl fun g _ => prod_comm.trans ?_
  refine prod_congr rfl fun q _ => prod_congr rfl fun c _ => congrArg _ (funext fun r => ?_)
  have : ε (g + (ε.symm (arg c r).1).1, q + (ε.symm (arg c r).1).2) = ε (g, q) + (arg c r).1 := by
    rw [← Prod.mk_add_mk, map_add, ε.apply_symm_apply]
  rcases e : (arg c r).2 with o | o <;> simp [cycleCellAssignment, own, wd, vr, off, e, this]

end CopyCycleNode
end
end AbcFoundations.Diagonal.Splitting
