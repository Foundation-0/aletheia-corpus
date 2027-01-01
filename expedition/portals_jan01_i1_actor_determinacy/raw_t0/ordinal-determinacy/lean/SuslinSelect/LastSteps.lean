import SuslinSelect.BaseSteps

namespace VerificationMaster.SuslinSelect
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Pullback Classical
variable {D I K U P A B C H X Y R S T G F x y z b c a p q r s t i j k n u v w : Z}
set_option maxHeartbeats 1600000
open Stronger.Cone Companion Boundary.ChoiceGame
open Game CodesAD

theorem everything (d : Bound D K) : Represented D K fun _ _ => True := by
  let m := d.zf
  have e : Explicit D (fun x _ _ => x = x) := by unfold Explicit Pred left; model
  have st : Stable D K (fun x _ _ => x = x) := by intro _ _ _ _ _ _ _ _ _ _ _ _ _; rfl
  obtain ⟨t,v⟩ := d.empty
  exact represented d e st fun _ _ _ _ => ⟨fun _ => ⟨_,v,rfl⟩,fun _ => trivial⟩

def Relates (D : Z) (j : ℕ) (p : Z → Z → Prop) (x y : Z) :=
  ∃ v ∈ Cantor D, (col D (natZ 0) x = natZ j ∧ p v (col D (natZ 2) x)) ∧
    ∃ u ∈ responses D .second (col D (natZ 1) x),
      side .first u = link D (natZ 2) (col D (natZ 1) x) v ∧ side .second u = y

abbrev other (D t : Z) := readBits (fst D t)
abbrev play (D t : Z) := fst D (fst D (snd D t))
abbrev codeStream (D t : Z) := snd D (fst D (snd D t))
abbrev proofStream (D t : Z) := snd D (snd D t)

def LastStep (D T : Z) (j : ℕ) (x y t : Z) :=
  (col D (natZ 0) x = natZ j ∧ At T (other D t) (col D (natZ 2) x) (proofStream D t)) ∧
  Run D .second (col D (natZ 1) x) (play D t) (codeStream D t) ∧
  side .first (play D t) = link D (natZ 2) (col D (natZ 1) x) (other D t) ∧ side .second (play D t) = y

theorem last_exp (m : ModelsZF D) (a : T ∈ D) (j : ℕ) : Explicit D (LastStep D T j) := by
  have n := natZ_mem m j
  have c0 := col_fn m (natZ_mem m 0)
  have c1 := col_fn m (natZ_mem m 1)
  have c2 := col_fn m (natZ_mem m 2)
  have f := extract_fn m 0
  have g := extract_fn m 1
  have q := run_pred m .second
  have v := side_fn m .first
  have w := side_fn m .second
  have one := natZ_mem m 1
  have omega := m.omega_mem
  let k := fun z => CodesAD.triple D (natZ 2) (left z) (right z)
  have l : Fn D k := triple_fn m (natZ_mem m 2)
  have eq : link D (natZ 2) = fun x y => k (pair x y) := rfl
  unfold Explicit Pred LastStep At other play codeStream proofStream fst snd left right
  rw [rewire,eq]
  generalize runSet D Seat.second = L at q ⊢
  generalize col D (natZ 0) = C0 at c0 ⊢
  generalize col D (natZ 1) = C1 at c1 ⊢
  generalize col D (natZ 2) = C2 at c2 ⊢
  generalize extract D (natZ 0) = F at f ⊢
  generalize extract D (natZ 1) = G at g ⊢
  generalize side Seat.first = V at v ⊢
  generalize side Seat.second = W at w ⊢
  model

theorem last_stable (d : Bound D K) (c : Closed D K T) (j : ℕ) : Stable D K (LastStep D T j) := by
  let m := d.zf
  intro x y t f v u a b z X Y Z' A
  have o := readBits_mem m (d.one z)
  have l := d.one (d.one (d.two z))
  have r := d.two (d.one (d.two z))
  have s := ((Z'.two m).one m).one m
  have h := ((Z'.two m).one m).two m
  refine ⟨⟨(X.column m 0).eq (col_mem m 0 a) (tag_real m j) (.fixed _) (A.map fun _ e => e.2.2.2.1.1),
    c.stable o (col_mem m 2 a) (d.two (d.two z)) (Z'.one m).bits (X.column m 2)
      ((Z'.two m).two m) ?_⟩,run_closed m .second l r (X.column m 1) s h
        (A.map fun _ e => e.2.2.2.2.1),?_,?_⟩
  · exact A.map fun _ e => ⟨readBits_mem m (d.one e.2.2.1),col_mem m 2 e.1,
      d.two (d.two e.2.2.1),e.2.2.2.1.2⟩
  · exact (s.player .first).eq (side_real m _ (stream.mp l).1) (links m 2 (col_mem m 1 a) o).1
      (RealLim.linked m 2 (col_mem m 1 a) o (X.column m 1) (Z'.one m).bits
        (A.map fun _ e => ⟨col_mem m 1 e.1,readBits_mem m (d.one e.2.2.1)⟩))
      (A.map fun _ e => e.2.2.2.2.2.1)
  exact (s.player .second).eq (side_real m _ (stream.mp l).1) b Y
    (A.map fun _ e => e.2.2.2.2.2.2)

theorem fromSecond {p₀ : Z → Z → Prop} (d : Bound D K) (j : ℕ) (h : Represented D K p₀) :
    Represented D K (Relates D j p₀) := by
  obtain ⟨T,c,q⟩ := h
  let m := d.zf
  apply represented d (last_exp m c.old j) (last_stable d c j)
  intro x a y b
  constructor
  · rintro ⟨v,e,⟨n,k⟩,u,g,z,l⟩
    obtain ⟨w,r⟩ := (runs m .second (col_mem m 1 a)).mp g
    obtain ⟨s,t,H⟩ := (q _ e _ (col_mem m 2 a)).mp k
    obtain ⟨f,i,o,p⟩ := bundled m d.label (d.lift r.1) (d.lift r.2.1)
    obtain ⟨t',d',a',b',c'⟩ := packed d e i t
    refine ⟨_,d',?_⟩
    unfold LastStep other play codeStream proofStream
    rw [a',b',c',o,p]
    exact ⟨⟨n,H⟩,r,z,l⟩
  rintro ⟨_,t,⟨n,k⟩,v,z,l⟩
  have e := readBits_mem m (d.one t)
  exact ⟨_,e,⟨n,(q _ e _ (col_mem m 2 a)).mpr ⟨_,d.two (d.two t),k⟩⟩,
    _,(runs m .second (col_mem m 1 a)).mpr ⟨_,v⟩,z,l⟩

end
end VerificationMaster.SuslinSelect
