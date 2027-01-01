import V3Main.CohenHered
open UniversalDet ZFSet Search.Code Measure Forcing TA Limit.Packing
open CanonicalContinuum UniversalDet.Foundations V3Invariant
namespace CheckInvariant
variable {W M V Y K A B D X : Z} {Ω : Cardinal.{0}} {δ κ : UniversalDet.Ord}
local notation "Λ" => δ.toZFSet

example (j : Integration.Joint Ω D K W) (v : Geology.Ground W X)
    (s : Geology.Ground X Y) (φ : Form (Fin 0)) :
    (Form.sat (J X) (Berkeley.N X).predicate φ Fin.elim0 ↔
      Form.sat (J Y) (Berkeley.N Y).predicate φ Fin.elim0) ∧
    ModelsZF (J X) ∧ DC (J X) ∧ Weak.Universal (J X) ∧ Boundary.OrdinalUA (J X) :=
  let h := on_pair j v
  ⟨h.agrees s φ,h.canonical_zf,h.canonical_dc,h.canonical_ta,h.comparison.2.1⟩

example (j : Integration.Joint Ω D K W) (v : Geology.Ground W X)
    (a : IsPayoff (J X) V3Invariant.Two A) (s : Geology.Ground X Y) :
    (∃! B, ∃ T U, Signs X V3Invariant.Two T U A ∧ V3Invariant.Covers Y V3Invariant.Two T U ∧
      B = projection Y V3Invariant.Two T) ∧
    ∀ ⦃B⦄, V3Invariant.Interprets X A Y B → IsPayoff (J Y) V3Invariant.Two B ∧
      (∀ x ∈ X, x ∈ B ↔ x ∈ A) ∧ I X A = I Y B ∧
      ∀ ⦃V⦄, Geology.Ground Y V → ∀ C, V3Invariant.Interprets X A V C ↔ V3Invariant.Interprets Y B V C :=
  (on_pair j v).interprets a s

example (j : Integration.Joint Ω D K W) (v : Geology.Ground W X)
    (a : IsPayoff (J X) V3Invariant.Two A) (s : Geology.Ground X Y)
    (b : V3Invariant.Interprets X A Y B) (l : Boundary.OmegaOne X Λ) (r : Boundary.OmegaOne Y Λ) :
    ModelsZFC (I X A) ∧ (∀ x ∈ X, x.IsOrdinal → x ∈ I X A) ∧
    ModelsZFC (Hod X A) ∧ Cutoffs.Measurable (Hod X A) δ ∧
    rankIn (Hod X A) δ = rankIn (I X A) δ ∧ Elem (rankIn (I X A) δ) (I X A) id ∧
    (∃ η, Next (Hod X A) δ η ∧ Next (I X A) δ η) ∧
    Hered (Hod X A) Λ = Hered (I X A) Λ ∧ Hered (Hod X A) Λ = Hered (Hod Y B) Λ ∧
    ∃ η, Next (Hod X A) δ η ∧ Next (Hod Y B) δ η := by
  have h := on_pair j v
  obtain ⟨m,e,d,u,p,t⟩ := h.first a l
  exact ⟨(h.inner a).1,(h.inner a).2.2.1,h.hod _ a.1,m,e,d,u,p,t s b r⟩

example (j : Integration.Joint Ω D K W) (v : Geology.Ground W X)
    (a : IsPayoff (J X) V3Invariant.Two A) (s : Geology.Ground X Y)
    (S : Z) (i : S ∈ I X A) (p : κ.toZFSet ∈ Y)
    (n : Order.IsSuccLimit κ) (u : ¬ Omega.CofOmega Y κ) :
    ∃ C, Omega.Club Y κ C ∧ (C ⊆ S ∨ ∀ α ∈ C, α ∉ S) :=
  (on_pair j v).dichotomy a S i s κ p n u

example (j : Integration.Joint Ω D K W) (v : Geology.Ground W X)
    (a : IsPayoff (J X) V3Invariant.Two A) (u : Omega.Big X κ) :
    let M := I X A
    Elem (rankIn M κ) M id ∧ Ordinal.omega0 < κ ∧ CardinalIn M κ ∧
    ∀ F ∈ M, IsFunc (Ramsey.finiteSubsets κ.toZFSet) V3Invariant.Two F →
      ∃ H ∈ M, H ⊆ κ.toZFSet ∧ Cutoffs.OrderType M H κ.toZFSet ∧ Ramsey.ConstantPerArity H F :=
  (on_pair j v).ramsey a u

example (j : Integration.Joint Ω D K W) (v : Geology.Ground W X)
    (l : Boundary.OmegaOne X Λ) :
    I X ∅ ⊂ Ghod X ∧
    ((¬ ∃ α, Cutoffs.Measurable (I X ∅) α) ↔ ∀ α < δ, ¬Cutoffs.Measurable (HOD (J X)) α) :=
  let h := on_pair j v
  ⟨V3Main.strict_on_pair j v,(V3Transfer.first_measurable_candidate h.model h.canonical_ta l).2.2.2⟩

end CheckInvariant
