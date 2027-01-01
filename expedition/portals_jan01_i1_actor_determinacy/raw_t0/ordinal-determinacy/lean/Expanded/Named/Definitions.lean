import Expanded.Named.Uniform
import UniversalDet.DefEquivalence

/-! Finite parameters for a family as a set or for its membership test.
Both presentations are with respect to the same ambient universe W. -/
namespace UniversalDet.Expanded.Named
noncomputable section
open ZFSet Forcing Iteration TA Comparison.Hull MitchellChoice
variable {D M W I B U A i : Z} {κ : Ord}

def Defines (D W B : Z) : Prop :=
  B ∈ W ∧ ∃ (n : ℕ) (φ : Form (Option (Fin n))) (v : Fin n → Z),
    InModel D v ∧ ∀ X ∈ W, Holds W φ (bindVar X v) ↔ X = B

theorem named (d : Defines D W B) : NamedFamily D W B := by
  obtain ⟨hb,n,φ,v,hv,e⟩ := d
  exact ⟨n,memberOf φ,v,hv,fun _ _ => (memberOf_iff φ v hb e).symm⟩

theorem defined (m : ModelsZF W) (hb : B ∈ W) (d : NamedFamily D W B) :
    Defines D W B := by
  obtain ⟨n,φ,v,hv,e⟩ := d
  let θ := rename (Option.map (some : Fin n → Option (Fin n))) φ
  let p : Form (Option (Option (Fin n))) := .mem none (some none)
  refine ⟨hb,n,.all (.conj (.imp p θ) (.imp θ p)),v,hv,?_⟩
  intro X hx
  have hit (Y) (hy : Y ∈ W) :
      Holds W θ (bindVar Y (bindVar X v)) ↔ Y ∈ B := by
    unfold θ Holds
    rw [sat_rename,bind_comp]
    exact (e Y hy).symm
  unfold Holds
  rw [Form.sat_all]
  have corr (Y) (hy : Y ∈ W) :
      (Form.conj (.imp p θ) (.imp θ p)).sat W (fun _ => False) (bindVar Y (bindVar X v)) ↔
        (Y ∈ X ↔ Y ∈ B) := by
    rw [Form.sat,Form.sat_imp,Form.sat_imp,← iff_iff_implies_and_implies]
    exact iff_congr Iff.rfl (hit Y hy)
  constructor
  · intro h
    ext Y
    exact ⟨fun t => ((corr Y (m.trans _ hx t)).mp (h _ (m.trans _ hx t))).mp t,
      fun t => ((corr Y (m.trans _ hb t)).mp (h _ (m.trans _ hb t))).mpr t⟩
  rintro rfl Y hy
  exact (corr Y hy).mpr Iff.rfl

theorem named_iff (m : ModelsZF W) (hb : B ∈ W) :
    NamedFamily D W B ↔ Defines D W B :=
  ⟨defined m hb,named⟩

theorem defines_mono (sub : D ⊆ M) (d : Defines D W B) : Defines M W B := by
  obtain ⟨hb,n,φ,v,hv,e⟩ := d
  exact ⟨hb,n,φ,v,fun i => sub (hv i),e⟩

theorem ordinal (ords : ∀ i ∈ W, i.IsOrdinal → i ∈ D) (h : OD W B) :
    Defines D W B := by
  obtain ⟨hb,n,φ,v,hv,o,e⟩ := h
  exact ⟨hb,n,φ,v,fun i => ords (v i) (hv i) (o i),e⟩

theorem singleton_named (d : Defines D W U) : NamedFamily D W {U} := by
  obtain ⟨_,n,φ,v,hv,e⟩ := d
  exact ⟨n,φ,v,hv,fun X h => mem_singleton.trans (e X h).symm⟩

def Applies (M W I A : Z) : Prop :=
  ∀ B, B.Nonempty → Defines M W B → (∀ U ∈ B, Uniform W I U) → Patterns W I A B

theorem patterns (m : ModelsZF W) (c : CardinalIn W κ)
    (big : Ordinal.omega0 < κ) (reg : RegularBound W κ)
    (all : ∀ B ∈ W, B.Nonempty → NamedFamily M W B →
      TailFamily W κ.toZFSet B → Patterns W κ.toZFSet A B) :
    Applies M W κ.toZFSet A :=
  fun B ne d u => all B d.1 ne (named d) ((family_iff m c big.le reg d.1).mp u)

theorem applies_mono (sub : D ⊆ M) (a : Applies M W I A) : Applies D W I A :=
  fun B ne d => a B ne (defines_mono sub d)

theorem no_uniform (m : ModelsZF W) (hi : I ∈ W) (ne : I.Nonempty) (a : Applies D W I A)
    (u : Uniform W I U) : ¬ Defines D W U := by
  intro d
  have hs : ({U} : Z) ∈ W := by simpa using m.pair _ u.1 _ u.1
  have p := (a _ ⟨U,mem_singleton.mpr rfl⟩ (defined m hs (singleton_named d))
    fun X h => (mem_singleton.mp h).symm ▸ u).1
  obtain ⟨X,hx,t⟩ := p ∅ (mem_powers.mpr ⟨m.empty,fun _ h => (notMem_empty _ h).elim⟩)
  obtain ⟨Y,hy,r⟩ := p I (mem_powers.mpr ⟨hi,fun _ h => h⟩)
  obtain rfl := mem_singleton.mp hx
  obtain rfl := mem_singleton.mp hy
  obtain ⟨i,h⟩ := ne
  exact notMem_empty _ ((t i h).mpr ((r i h).mp h))

end
end UniversalDet.Expanded.Named
