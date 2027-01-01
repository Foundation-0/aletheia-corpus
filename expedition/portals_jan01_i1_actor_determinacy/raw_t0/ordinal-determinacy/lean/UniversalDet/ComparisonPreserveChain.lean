import UniversalDet.ComparisonPreserveRaw

/-!
# From raw quotient data to a chain of club tests

The quotient data distinguish the order, the generic, name evaluation
and membership of the specific ground codes. No stationarity transfer is
a field of Quotient or Presents. The constructor discharges that field
of ClubChain using the proof with dense decisions.
-/

namespace UniversalDet.Comparison.Preserve

noncomputable section
universe u w

variable {P : Type u} [Preorder P]

structure Quotient (P : Type u) [Preorder P] where
  code : P ↪ Z
  oldSets : Set (Set P)
  G : Set P
  g : Z
  eval : Z → Z → Z
  check : Z → Z
  closed : CountablyClosed P
  gen : MeetsGround oldSets G
  reads : Reads eval
  chk : ∀ z : Z, eval g (check z) = z
  cg : CodesFilter code G g

/-- S is a ground set for the support. W is a sufficiently high ground
rank used in computing the hull. For each operation we need a checked
name, the standard decision properties and the two ground codes (the
finite-input operation of the selector and the monitor on the poset). -/
def Quotient.Presents (Q : Quotient P) (before after : Set (Ops Z))
    (s : Set Z) (test : Set Z → Prop) : Prop :=
  ∃ (S W : Z), s = (S : Set Z) ∧ (∀ q, Q.code q ∈ W) ∧ S ⊆ W ∧
    ∀ o ∈ after, ∃ p ∈ Q.G, ∃ τ : Z,
      CheckedRows Q.check τ ∧ Interprets S (Q.eval Q.g τ) o ∧
      Decides p s (rows Q.code Q.check S τ) ∧
      Coded before Q.code (rows Q.code Q.check S τ) s (W : Set Z) p ∧
      monitor (rows Q.code Q.check S τ) s test p ∈ Q.oldSets

theorem Quotient.preserve (Q : Quotient P) {before after : Set (Ops Z)}
    {s : Set Z} {test : Set Z → Prop} (h : Q.Presents before after s test)
    (st : StationaryUsing before s test) : StationaryUsing after s test := by
  obtain ⟨S, W, rfl, hw, hs, names⟩ := h
  exact stationary_from_raw Q.closed (W := (W : Set Z)) hw hs st Q.gen Q.reads Q.chk Q.cg names

/-- Use actual set-sized orders. A comparison at an equal stage requires
no quotient or new name. -/
def fromQuotients {δ : Type w} [LinearOrder δ]
    (ops : δ → Set (Ops Z)) (old : δ → Set Z → (Set Z → Prop) → Prop)
    (growing : Monotone ops)
    (data : ∀ t b, t < b → ∃ (R : Z) (ord : Preorder R) (Q : @Quotient R ord),
      ∀ s test, old t s test → @Quotient.Presents R ord Q (ops t) (ops b) s test) :
    ClubChain Z δ where
  ops := ops
  old := old
  growing := growing
  preserve := by
    intro t b s test hle ht hst
    rcases hle.eq_or_lt with rfl | hlt
    · exact hst
    obtain ⟨R, ord, Q, hQ⟩ := data t b hlt
    exact @Quotient.preserve R ord Q _ _ _ _ (hQ s test ht) hst

end
end UniversalDet.Comparison.Preserve
