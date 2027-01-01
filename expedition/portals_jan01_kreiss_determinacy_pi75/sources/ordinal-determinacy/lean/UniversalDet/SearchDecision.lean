import UniversalDet.SearchTables

/-! From the ordinary forcing theorem to decision truth for the coded
tables. This is where the raw evaluation on every set is used. -/
namespace UniversalDet.Search.Code.Small
noncomputable section
open ZFSet Iteration
local notation "P₂" => ZFSet.pair
variable {M P R o Y B g t : Z} {δ : Ord} {ι : Type*} {images : ι → Image M}

namespace Order
variable (a : Order M P R o Y) (b : Test M Y δ) (hB : B ∈ M)
    (hP : P.rank < δ) (hR : R.rank < δ) (preserve : ExtendsZF M P R)

include a in
theorem read_env (ht : t ∈ M) (n : ℕ) (y : El Y) :
    InModel M ![t,check o (natZ n),check o y.val] := by
  intro i
  fin_cases i
  · exact ht
  · exact Forcing.check_mem a.m a.top_mem (natZ_mem a.m _)
  · exact Forcing.check_mem a.m a.top_mem (a.m.trans _ a.inside y.property)

include a in
theorem read_iff_holds (gen : Forcing.Generic M P R g)
    (m : ModelsZF (Forcing.extension M g)) (ht : t ∈ M) (n : ℕ) (y : El Y) :
    Holds (Forcing.extension M g) readForm (val g ∘ ![t,check o (natZ n),check o y.val]) ↔
      P₂ (natZ n) y.val ∈ val g t := by
  have eq : val g ∘ ![t,check o (natZ n),check o y.val] = ![val g t,natZ n,y.val] := by
    funext i
    fin_cases i
    · rfl
    · exact val_check (a.top.member gen) _
    · exact val_check (a.top.member gen) _
  rw [eq]
  exact Form.sat_link m.trans _ _ 1 2 0 ((Forcing.eval_extension M g _).mpr ⟨t,ht,rfl⟩)

include hP hR in
theorem to_generic {r : El a.support} {k : Set (El a.support)}
    (G : Generic (tbl (a.ground b hB)) r k) :
    Forcing.Generic M P R (filterZ k) :=
  (a.small b hB hP hR r).generic G

def eval (hP : P.rank < δ) (hR : R.rank < δ) (preserve : ExtendsZF M P R)
    (r : El a.support) (k : Set (El a.support)) (G : Generic (tbl (a.ground b hB)) r k) :
    Eval (a.ground b hB) r k where
  extension := Forcing.extension M (filterZ k)
  model := preserve _ (a.to_generic b hB hP hR G)
  base := a.inclusion (a.to_generic b hB hP hR G)
  val := val (filterZ k)
  relation := (valuation_iff a.m.trans).mpr (Forcing.eval_extension _ _)

def nameData (hP : P.rank < δ) (hR : R.rank < δ) (preserve : ExtendsZF M P R) :
    NameData (a.ground b hB) δ where
  order := fun r _ _ => a.small b hB hP hR r
  evaluate := a.eval b hB hP hR preserve
  plays := by
    intro r t ht k G
    have gen := a.to_generic b hB hP hR G
    exact a.names_are_plays gen (preserve _ gen) ((a.valid b hB _ _).mp ht)
  read := by
    intro r t ht k G p hp n y h
    have gen := a.to_generic b hB hP hR G
    have ht' := a.m.trans _ a.names_mem ((a.valid b hB _ _).mp ht)
    have member : p.val ∈ filterZ k := (filterZ_mem k p.property).mpr hp
    have test := ((a.read_at b hB r t p n y).mp h).2.2
    exact (a.read_iff_holds gen (preserve _ gen) ht' n y).mp
      (a.base.sound gen member _ _ (a.read_env ht' n y) test)

theorem realized (gen : Forcing.Generic M P R g) (x : Play (El Y))
    (h : old (Forcing.extension M g) x) :
    Realized (a.nameData b hB hP hR preserve) x := by
  obtain ⟨t,ht,e⟩ := a.has_name gen (preserve _ gen) x h
  let r : El a.support := ⟨o,a.points a.top.1⟩
  refine ⟨r,⟨t,a.names_sub ht⟩,(a.valid b hB _ _).mpr ht,_,a.generic b hB r gen,?_⟩
  change val (filterZ (a.traceG g)) t = playZ x
  rw [a.trace_eq gen,e]

end Order

/-- Fixed canonical data, prior to the choice of the tower generic. -/
structure Binding (M Y : Z) (δ : Ord) (images : ι → Image M) where
  L : Language
  ψ : Form (Fin 2)
  S : Z
  U : Z
  inside : U ∈ M
  same : ∀ k, (images k).map S = U
  large : δ.toZFSet ∈ M
  letters : LetterImages M Y images

namespace Binding
variable (b : Binding M Y δ images) (a : Order M P R o Y) (hB : B ∈ M)
    (hP : P.rank < δ) (hR : R.rank < δ) (preserve : ExtendsZF M P R)

def test : Test M Y δ :=
  ⟨b.letters.map,b.letters.graph,b.U,b.inside,b.large,b.L.formula b.ψ⟩

def params (B : Z) : Params M (a.data b.test B) images :=
  ⟨b.ψ,b.S,b.U,b.inside,b.same,b.letters⟩

theorem truth : DecisionTruth (b.params a B) (a.nameData b.test hB hP hR preserve)
    b.L (Collapse.truth δ) := by
  constructor
  · intro r t ht k G p hp s h x e
    have gen := a.to_generic b.test hB hP hR G
    have m := preserve _ gen
    have mem : p.val ∈ filterZ k := (filterZ_mem k p.property).mpr hp
    have ht' := a.m.trans _ a.names_mem ((a.valid b.test hB _ _).mp ht)
    have force := ((a.verdict_at b.test hB r t p s).mp h).2.2
    have hx : playZ x ∈ Forcing.extension M (filterZ k) :=
      (Forcing.eval_extension _ _ _).mpr ⟨_,ht',e⟩
    have hi := (b.params a B).input_old (a.inclusion gen) m (a.ground b.test hB) x hx
    exact (b.test.correct a gen m x ht' e hi s).mp
      (a.base.sound gen mem _ _ (b.test.inside a ht') force)
  · intro r t ht k G x e s h
    have gen := a.to_generic b.test hB hP hR G
    have m := preserve _ gen
    have hn := (a.valid b.test hB _ _).mp ht
    have ht' := a.m.trans _ a.names_mem hn
    have hx : playZ x ∈ Forcing.extension M (filterZ k) :=
      (Forcing.eval_extension _ _ _).mpr ⟨_,ht',e⟩
    have hi := (b.params a B).input_old (a.inclusion gen) m (a.ground b.test hB) x hx
    obtain ⟨p,hp,force⟩ := (a.base.truth gen _ _ (b.test.inside a ht')).mp
      ((b.test.correct a gen m x ht' e hi s).mpr h)
    have hc := gen.cond _ hp
    exact ⟨⟨_,a.points hc⟩,(filterZ_mem _ (a.points hc)).mp hp,
      (a.verdict_at b.test hB _ _ _ _).mpr ⟨hn,hc,force⟩⟩
  · intro r t ht k G x e n
    have gen := a.to_generic b.test hB hP hR G
    have hn := (a.valid b.test hB _ _).mp ht
    have ht' := a.m.trans _ a.names_mem hn
    have entry : P₂ (natZ n) (x n).val ∈ val (filterZ k) t.val := by
      change val (filterZ k) t.val = playZ x at e
      rw [e]
      exact (at_nat _ _).mpr rfl
    obtain ⟨p,hp,force⟩ := (a.base.truth gen _ _ (a.read_env ht' n (x n))).mp
      ((a.read_iff_holds gen (preserve _ gen) ht' n (x n)).mpr entry)
    have hc := gen.cond _ hp
    exact ⟨⟨_,a.points hc⟩,(filterZ_mem _ (a.points hc)).mp hp,
      (a.read_at b.test hB _ _ _ _ _).mpr ⟨hn,hc,force⟩⟩

end Binding
end
end UniversalDet.Search.Code.Small
