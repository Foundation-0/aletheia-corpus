import VerificationMaster.Sound

namespace VerificationMaster.SC
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Measure TA Boundary
variable {M I U J W F A B X Y R x y H T D S : Z} {δ κ η α β : Ord} {p : Z → Z → Prop}


variable {K L : Z} {j : Z → Z}

/-- The seed belongs to the image support and all tested subsets have
their actual image membership computed by U. -/
def Derived (M I U : Z) (j : Z → Z) (S : Z) :=
  ∀ A, A ∈ U ↔ A ∈ powers M I ∧ S ∈ j A

theorem seedTest (m : ModelsZF M) (dm : D ∈ M) (d : D.IsTransitive) (t : X.IsTransitive)
    (e : Elementary (fun _ => False) D X j) (f : Full M D)
    (l : L ∈ D) (k : K ∈ D) (i : I ∈ D) (u : U ∈ D)
    (fix : ∀ b ∈ K, j b = b ∧ ∀ a ∈ b, j a = a)
    (r : Derived M I U j (im L j)) (s : im L j ∈ j I) : Test D K L I U := by
  let S := im L j
  have v := fun {A} (a : A ∈ U) => ((r _).mp a).2
  have y {J F : Z} (hj : J ∈ D) (hf : F ∈ D) (b : IsFunc J U F)
      (x) (p : x ∈ J) (B) (w : pair (j x) B ∈ j F) : S ∈ B := by
    have h : IsFunc (j J) (j U) (j F) := by
      have hv : InModel D ![J,U,F] := by intro i; fin_cases i; exact hj; exact u; exact hf
      exact ((Expressible.mapping 0 1 2).transfer e d t _ hv).mp b
    have xD := d _ hj p
    have A := value b p
    have q : pair x (ev F x) ∈ F := Boundary.entry b p
    have a := d _ hf q
    have p' := (e.mem a hf).mp q
    rw [e.ordered d t xD (d _ u A) a] at p'
    have z := (UniversalDet.isFunc_iff.mp h).2.1 p' w
    exact z ▸ v A
  refine ⟨(r _).mpr ⟨mem_powers.mpr ⟨m.trans _ dm i,fun _ p => p⟩,s⟩,
    fun _ a => (mem_powers.mp ((r _).mp a).1).2,?_,?_,?_,?_,?_⟩
  · intro A a b
    by_cases h : S ∈ j A
    · exact .inl ((r _).mpr ⟨mem_powers.mpr ⟨m.trans _ dm a,b⟩,h⟩)
    have w : I \ A ∈ powers M I :=
      mem_powers.mpr ⟨m.difference (m.trans _ dm i) (m.trans _ dm a),fun _ b => (mem_sdiff.mp b).1⟩
    have c : Expressible (fun _ (v : Fin 3 → Z) =>
        ∀ x ∈ v 0, x ∉ v 1 → x ∈ v 2) := by firstOrder
    have b' : InModel D ![I,A,I \ A] := by intro l; fin_cases l; exact i; exact a; exact f _ i w
    have z : S ∈ j (I \ A) :=
      (c.transfer e d t _ b').mp (fun _ l n => mem_sdiff.mpr ⟨l,n⟩) S s h
    exact .inr ⟨_,(r _).mpr ⟨w,z⟩,fun _ a => (mem_sdiff.mp a).2⟩
  · intro A a B b C c
    have h : Expressible (fun _ (v : Fin 3 → Z) =>
        ∃ x ∈ v 0, x ∈ v 1 ∧ x ∈ v 2) := by firstOrder
    have hv : InModel D ![A,B,C] := by intro i; fin_cases i; exact d _ u a; exact d _ u b; exact d _ u c
    exact (h.transfer e d t _ hv).mpr ⟨S,v a,v b,v c⟩
  · intro x p A a
    have h : Expressible (fun _ (v : Fin 2 → Z) => ∃ s ∈ v 0, v 1 ∈ s) := by firstOrder
    have hv : InModel D ![A,x] := by intro i; fin_cases i; exact d _ u a; exact d _ l p
    exact (h.transfer e d t _ hv).mpr ⟨S,v a,im_iff.mpr ⟨x,p,rfl⟩⟩
  · intro b c F hf q A a
    have h : Expressible (fun _ (v : Fin 4 → Z) =>
        ∃ s ∈ v 0, ∀ x ∈ v 1, ∀ B ∈ v 2, pair x B ∈ v 3 → s ∈ B) := by firstOrder
    have hv : InModel D ![A,b,U,F] := by intro i; fin_cases i; exact d _ u a; exact d _ k c; exact u; exact hf
    refine (h.transfer e d t _ hv).mpr ⟨S,v a,?_⟩
    intro x p B _ z
    change x ∈ j b at p
    rw [(fix b c).1] at p
    exact y (d _ k c) hf q _ p _ (by rw [(fix b c).2 _ p]; exact z)
  intro F hf q A a
  have h : Expressible (fun _ (v : Fin 3 → Z) =>
      ∃ s ∈ v 0, ∀ x ∈ s, ∀ B ∈ v 1, pair x B ∈ v 2 → s ∈ B) := by firstOrder
  have hv : InModel D ![A,U,F] := by intro i; fin_cases i; exact d _ u a; exact u; exact hf
  refine (h.transfer e d t _ hv).mpr ⟨S,v a,?_⟩
  intro x p B _ z
  obtain ⟨x,a,rfl⟩ := im_iff.mp p
  exact y l hf q _ a _ z

end
end VerificationMaster.SC
