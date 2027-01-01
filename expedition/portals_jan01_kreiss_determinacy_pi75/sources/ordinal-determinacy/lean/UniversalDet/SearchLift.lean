import UniversalDet.SearchForcing

/-!
# The actual lifted truth test (2.1)

The sentence tested by the Lévy collapse is a formula in the pure language.
The play supplied to it is the coordinatewise image under the ground table.
The old list and generated-filter arguments apply only to lists coded by
sets in the target of the chosen stationary-tower embedding.
-/

namespace UniversalDet.Search.Code
noncomputable section

/-- Uniform first-order definitions of an inner model and its predicate. -/
structure Language where
  inside : Form (Fin 1)
  flagged : Form (Fin 1)

structure Describes (L : Language) (V : Z) (N : Expanded) : Prop where
  sub : N.carrier ⊆ V
  inside : ∀ a ∈ V, Holds V L.inside (fun _ => a) ↔ a ∈ N.carrier
  flagged : ∀ a ∈ V, Holds V L.flagged (fun _ => a) ↔ N.predicate a

namespace Language
variable {α : Type}
def restrict (L : Language) {α : Type} : Form α → Form α
  | .eq i k => .eq i k
  | .mem i k => .mem i k
  | .pred i => rename (fun _ => i) L.flagged
  | .neg p => .neg (L.restrict p)
  | .conj p q => .conj (L.restrict p) (L.restrict q)
  | .ex p => .ex (.conj (rename (fun _ => none) L.inside) (L.restrict p))

theorem holds_restrict {L : Language} {V : Z} {N : Expanded} (h : Describes L V N)
    (p : Form α) (v : α → Z) (hv : InModel V v) :
    Holds V (L.restrict p) v ↔ p.sat N.carrier N.predicate v := by
  induction p with
  | eq => rfl
  | mem => rfl
  | pred i =>
    unfold Holds
    rw [restrict,sat_rename]
    exact h.flagged _ (hv i)
  | neg p ih => exact not_congr (ih v hv)
  | conj p q ih ik => exact and_congr (ih v hv) (ik v hv)
  | ex p ih =>
    unfold Holds
    rw [restrict,Form.sat,Form.sat]
    apply exists_congr
    intro a
    constructor
    · rintro ⟨ha,hmem,hp⟩
      rw [sat_rename] at hmem
      have vi : InModel V (bindVar a v) := by
        rintro (_|k)
        · exact ha
        · exact hv k
      exact ⟨(h.inside a ha).mp hmem,(ih _ vi).mp hp⟩
    · rintro ⟨ha,hp⟩
      have av := h.sub ha
      have vi : InModel V (bindVar a v) := by
        rintro (_|k)
        · exact av
        · exact hv k
      exact ⟨av,(sat_rename _ _ _ _ _).mpr ((h.inside a av).mpr ha),(ih _ vi).mpr hp⟩

def formula (L : Language) (ψ : Form (Fin 2)) : Form (Fin 2) :=
  .conj (rename (fun _ => 0) L.inside) (L.restrict ψ)

theorem test_iff {L : Language} {V : Z} {N : Expanded} (h : Describes L V N)
    (ψ : Form (Fin 2)) {z S : Z} (hz : z ∈ V) (hs : S ∈ V) :
    Holds V (L.formula ψ) (twoVars z S) ↔ TestIn N S z ψ := by
  have hv : InModel V (twoVars z S) := by
    intro k
    fin_cases k
    · exact hz
    · exact hs
  unfold Holds
  rw [formula,Form.sat,sat_rename]
  exact and_congr (h.inside z hz) (holds_restrict h ψ _ hv)
end Language

variable {M : Z} {c : Parameters} {w : Ground M c} {δ : Ord} {ι : Type*}
  {images : ι → Image M}

/-- The ordinal-set parameter and the images of the ground letters are
fixed as the tower generic varies. -/
structure Params (M : Z) (c : Parameters) (images : ι → Image M) where
  ψ : Form (Fin 2)
  parameter : Z
  fixed : Z
  old : fixed ∈ M
  same : ∀ k, (images k).map parameter = fixed
  letters : LetterImages M (c 1) images

namespace Params
variable (a : Params M c images)

def input (x : Play (El (c 1))) : Z :=
  seqZ (fun n => a.letters.map (x n).val)

theorem input_old {V : Z} (base : M ⊆ V) (v : ModelsZF V)
    (h : Ground M c) (x : Play (El (c 1))) (hx : playZ x ∈ V) :
    a.input x ∈ V := by
  let f := a.letters.map
  let graph := graphOn (c 1) f
  have hg : graph ∈ V := base a.letters.graph
  let bounds := ZFSet.sUnion (ZFSet.sUnion graph)
  have hB : bounds ∈ V := v.union _ (v.union _ hg)
  have hb (n) : f (x n).val ∈ bounds := by
    have hp : ZFSet.pair (x n).val (f (x n).val) ∈ graph :=
      pair_graphOn.mpr ⟨(x n).property,rfl⟩
    exact ZFSet.mem_sUnion.mpr ⟨{(x n).val,f (x n).val},
      ZFSet.mem_sUnion.mpr ⟨_,hp,ZFSet.mem_pair.mpr (.inr rfl)⟩,ZFSet.mem_pair.mpr (.inr rfl)⟩
  exact map_seq v (base h.hw) (base (h.inside 1)) hB hg (fun n => (x n).val)
    (fun n => (x n).property) hb hx

theorem input_eq (h : Ground M c) (k : ι) (x : Play (El (c 1))) :
    a.input x =
      playZ (liftLetter (images k).elem h.model.trans h.inside 1 ∘ x) := by
  apply congrArg seqZ
  exact funext (fun n => (a.letters.common k _ (x n).property).symm)

/-- The collapse assertion over the small extension, stated using its actual
set-forcing truth relation for the indicated checked arguments. -/
def phi (d : NameData w δ) (L : Language) (F : LevyTruth δ) : Phi c :=
  fun r g x => ∀ G : Generic (tbl w) r g,
    F.top (d.evaluate r g G).extension (L.formula a.ψ) (twoVars (a.input x) a.fixed)

/-- The soundness part of the small order's forcing theorem, specialized to
verdict rows. No transfer to the tower or its canonical model is included. -/
def VerdictSound (d : NameData w δ) (L : Language) (F : LevyTruth δ) : Prop :=
  ∀ r t, (tbl w).valid r t → ∀ g (G : Generic (tbl w) r g),
    ∀ p ∈ g, ∀ s, (tbl w).verdict r t p s → ∀ y,
      (d.evaluate r g G).val t.val = playZ y →
      (F.top (d.evaluate r g G).extension (L.formula a.ψ) (twoVars (a.input y) a.fixed) ↔
        s = true)

theorem sound {d : NameData w δ} {L : Language} {F : LevyTruth δ}
    (hs : a.VerdictSound d L F) : Sound (tbl w) (a.phi d L F) := by
  intro r t ht g G p hp s hv
  obtain ⟨y,hy⟩ := d.plays r t ht g G
  refine ⟨y,?_,?_,?_⟩
  · intro q hq n z hz
    have he := d.read r t ht g G q hq n z hz
    rw [hy] at he
    exact Subtype.ext ((at_nat y n).mp he)
  · intro h
    exact (hs r t ht g G p hp s hv y hy).mp (h G)
  · intro h G'
    exact (hs r t ht g G' p hp s hv y hy).mpr h

/-- Lift the verdict on every needed play, including those added by the small
order. The argument never forms an elementary image of an added sequence. -/
theorem lifted (d : NameData w δ) (L : Language) (F : LevyTruth δ)
    (hδ : δ.toZFSet ∈ M) (absorb : SmallAbsorption M δ) (N : Z → Expanded) (code : OrdCode M (c 0))
    (defn : Defined (N M) (c 14) a.parameter a.ψ)
    (k : ι) (D : Comparison w (images k) N)
    (mapN : ExpandedMap (N M) (N (images k).target) (images k).map)
    (full : FullCollapse M δ D.collapse)
    (descr : Describes L D.collapse (N D.collapse)) :
    Lifted w (images k) (a.phi d L F) := by
  intro r p hp G x _ hx
  let g := generated (tbl w) r p
  let E := d.evaluate r g G
  have hxE : playZ x ∈ E.extension := d.input_in_extension G hx
  obtain ⟨t,ht,_⟩ := hx
  let R := d.order r t ht
  have collapse := absorb R.P R.R R.poset R.smallP R.smallR _ (R.generic G)
    _ _ E.relation _ full (D.generated_in_collapse code r p hp)
  have hz := a.input_old E.base E.model w x hxE
  have hv : InModel E.extension (twoVars (a.input x) a.fixed) := by
    intro i
    fin_cases i
    · exact hz
    · exact E.base a.old
  have direct : a.phi d L F r g x ↔
      Holds D.collapse (L.formula a.ψ) (twoVars (a.input x) a.fixed) := by
    have h := F.homogeneous E.extension D.collapse E.model (E.base hδ) collapse (L.formula a.ψ) _ hv
    exact ⟨fun h' => h.mp (h' G),fun h' _ => h.mpr h'⟩
  have newdef := defn.move mapN
  rw [D.targetEq,D.collapseEq,a.same k] at newdef
  have ht := D.transitive
  rw [D.collapseEq] at ht
  have hz' : a.input x ∈ D.collapse := by
    exact collapse.1 hz
  refine direct.trans ((Language.test_iff descr a.ψ hz' (D.baseH a.old)).trans ?_)
  rw [newdef.test ht, a.input_eq w k]
  exact Iff.rfl

end Params
end
end UniversalDet.Search.Code
