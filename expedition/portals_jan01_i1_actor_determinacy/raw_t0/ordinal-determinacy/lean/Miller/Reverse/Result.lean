import Miller.Reverse.Read

/-! Miller's converse in transitive-set semantics. The top condition
forces existence of a member of the atom selected by the generic. The
maximum principle gives a single name working at all atoms. -/
namespace UniversalDet.Miller.Reverse
noncomputable section
open ZFSet Forcing Iteration TA Search.Code MitchellChoice
variable {M A G g x y p q t : Z}

/-- For a candidate y, the formula says that there is an x in the family
and in the generic with y in x. -/
def pick : Form (Option (Fin 2)) :=
  .ex (.conj (.mem none (some (some 0)))
    (.conj (.mem none (some (some 1))) (.mem (some none) none)))

def names (A G : Z) : Fin 2 → Z := ![check A A,G]

theorem grounded (m : ModelsZF M) (ha : A ∈ M) (hG : G ∈ M) :
    InModel M (names A G) := by
  intro i
  fin_cases i
  · exact check_mem m ha ha
  exact hG

theorem offered (m : ModelsZF M) (ha : A ∈ M) (ne : A.Nonempty)
    (live : ∀ x ∈ A, x.Nonempty) (hG : G ∈ M)
    (read : ∀ g, Generic M (conditions A) (order A) g → val g G = g) :
    forces M (conditions A) (order A) A (.ex pick) (names A G) := by
  have b := basic m ha
  intro q _ k bad
  obtain ⟨x,hx,hq⟩ := through ne (b.left (b.set_le.mp k))
  have gen := generic M hx
  have u := (b.set_truth gen (eval_extension _ _) (.neg (.ex pick)) (names A G)
    (grounded m ha hG)).mpr ⟨q,hq,bad⟩
  have ht : A ∈ ({x,A} : Z) := mem_pair.mpr (.inr rfl)
  obtain ⟨y,hy⟩ := live _ hx
  change ¬ ∃ y ∈ extension M {x,A}, ∃ z ∈ extension M {x,A},
    z ∈ val {x,A} (check A A) ∧ z ∈ val {x,A} G ∧ y ∈ z at u
  rw [val_check ht,read _ gen] at u
  exact u ⟨y,b.ground gen (m.trans _ (m.trans _ ha hx) hy),
    x,b.ground gen (m.trans _ ha hx),hx,mem_pair.mpr (.inl rfl),hy⟩

theorem selected (m : ModelsZF M) (ha : A ∈ M) (hG : G ∈ M) (ht : t ∈ M)
    (read : ∀ g, Generic M (conditions A) (order A) g → val g G = g)
    (works : forces M (conditions A) (order A) A pick (bindVar t (names A G))) (hx : x ∈ A) :
    val {x,A} t ∈ x := by
  have a : A ∈ ({x,A} : Z) := mem_pair.mpr (.inr rfl)
  have gen := generic M hx
  have u := (basic m ha).sound gen a pick _ ((grounded m ha hG).cons ht) works
  change ∃ z ∈ extension M {x,A}, z ∈ val {x,A} (check A A) ∧
    z ∈ val {x,A} G ∧ val {x,A} t ∈ z at u
  rw [val_check a,read _ gen] at u
  obtain ⟨z,_,hz,h,p⟩ := u
  exact at_atom hz h ▸ p

/-- The explicit atom filters suffice. No countability hypothesis on M
is needed for the forcing argument. -/
theorem choice_direct (m : ModelsZF M) (h : Miller.Maximum M) : ChoiceIn M := by
  intro A ha live
  by_cases ne : A.Nonempty
  · obtain ⟨G,hG,read⟩ := uniformGeneric (basic m ha) (top A)
    obtain ⟨t,ht,works⟩ := h _ _ (basic m ha) A (top A).1 2 pick (names A G)
      (grounded m ha hG) (offered m ha ne live hG read)
    have pickAt (x : Z) (hx : x ∈ A) : val {x,A} t ∈ x :=
      selected m ha hG ht read works hx
    refine ⟨_,readings m ha ht,Boundary.graph_fn (fun x hx =>
      mem_sUnion_of_mem (pickAt x hx) hx),?_⟩
    intro x hx y p
    exact (pair_graphOn.mp p).2.symm ▸ pickAt x hx
  exact ⟨∅,m.empty,⟨fun _ k => (notMem_empty _ k).elim,fun x hx => (ne ⟨x,hx⟩).elim⟩,
    fun x hx => (ne ⟨x,hx⟩).elim⟩

theorem choice (m : ModelsZF M) (_count : (M : Set Z).Countable)
    (h : Miller.Maximum M) : ChoiceIn M :=
  choice_direct m h

example {W : Z} : ModelsZF W → Miller.Maximum W →
    ∀ B ∈ W, (∀ X ∈ B, X.Nonempty) → ∃ f ∈ W, IsFunc B (⋃₀ B) f ∧
      ∀ X ∈ B, ∀ y, pair X y ∈ f → y ∈ X :=
  choice_direct

example {W : Z} : ModelsZF W → (W : Set Z).Countable → Miller.Maximum W → ChoiceIn W :=
  choice

end
end UniversalDet.Miller.Reverse
