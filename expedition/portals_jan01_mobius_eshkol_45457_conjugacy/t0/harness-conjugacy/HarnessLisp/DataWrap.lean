import HarnessLisp.DataTotal

/-! A data computation can emulate a second machine while translating
    its argument and return value. The description of the translation is
    supplied by the parameter after the computation has been chosen. -/
namespace HarnessLisp.DataWrap
open DataFlow DataRoute RichTree RichTree.X

abbrev Map := X → X → X
variable {i o : Map}

/-- z = ((headers, foreign program), (snapshot, local argument)). -/
def prep (i : Map) (z : X) :=
  cell (r (l z)) (cell (l (r z)) (i (l (l z)) (r (r z))))

theorem prep_ok (hi : Uniform i) : Total (prep i) := by
  have p := (Total.pair (Total.fst.comp .fst) (Total.snd.comp .snd)).comp hi
  exact .pair (.comp .fst .snd) (.pair (.comp .snd .fst) p)

/-- z = (headers, (foreign return value, final snapshot)). -/
def result (o : Map) (z : X) := o (l z) (l (r z))

theorem result_ok (ho : Uniform o) : Total (result o) := by
  have p := (Total.pair .fst (Total.snd.comp .fst)).comp ho
  exact p

/-- The partial projection rejects a malformed return rather than
    silently treating it as an empty return and empty snapshot. -/
def wrap (H : X → X → Prop) (i o : Map) (input output : X) :=
  ∃ z, (∃ a b, l (l input) = a ∧ (∃ w, prep i input = w ∧ H w b) ∧ cell a b = z) ∧
    ∃ c d, result o z = c ∧ (∃ w, r z = w ∧ Flow.Step .snd .snd w d) ∧ cell c d = output

theorem program {H} (h : Program H) (hi : Uniform i) (ho : Uniform o) :
    Program (wrap H i o) :=
  .comp (.pair (.total (.comp .fst .fst)) (.comp (.total (prep_ok hi)) h))
    (.pair (.total (result_ok ho)) (.comp (.total .snd) (.base .snd)))

theorem action (H : X → X → Prop) (i o : Map) (d p s x y t : X) :
    Action (wrap H i o) (cell d p) s x y t ↔
      ∃ z, Action H p s (i d x) z t ∧ o d z = y := by
  constructor
  · rintro ⟨_,⟨_,b,rfl,⟨_,rfl,k⟩,rfl⟩,_,v,rfl,⟨_,rfl,h⟩,eq⟩
    change Flow.Step .snd .snd b v at h
    cases h
    obtain ⟨e,rfl⟩ := X.cell.inj eq
    exact ⟨_,k,e⟩
  · rintro ⟨z,k,rfl⟩
    exact ⟨_,⟨d,cell z t,rfl,⟨_,rfl,k⟩,rfl⟩,_,t,rfl,⟨_,rfl,.snd⟩,rfl⟩

def Hosts (R : Run) (B : Field) :=
  ∀ H, Program H → ∃ k, ∀ s p x y t, R s (B.pack k p) x y t ↔ Action H p s x y t

/-- Obtain a header before d is chosen. In particular, neither the
    desired index nor an already matching program translation is input. -/
theorem header {R S : Run} {B : Field} (host : Hosts S B) (eff : Effective R)
    (hi : Uniform i) (ho : Uniform o) :
    ∃ k, ∀ d p s x y t, S s (push B k d p) x y t ↔
      ∃ z, R s p (i d x) z t ∧ o d z = y := by
  obtain ⟨H,h,e⟩ := eff
  obtain ⟨k,f⟩ := host _ (program h hi ho)
  refine ⟨k,fun d p s x y t => ?_⟩
  rw [push,f,action]
  simp only [e]

end HarnessLisp.DataWrap
