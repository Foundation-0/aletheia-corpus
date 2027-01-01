import UniversalDet.DefParameters

/-! A first-order derivation test for a fixed family of set operations.
Indices decrease by membership. They need not be ordinals. Every
accepted derivation is sound by foundation, even if infinite as a set. -/
namespace UniversalDet.OrdinalDefinition
noncomputable section
open ZFSet Search.Code.Listing
variable {W H H' i a b c d x : Z} {F : Operation} {ι : Type}

def Preserves (F : Operation) := ∀ {W a b c d y}, ModelsZF W →
  OD W a → OD W b → OD W c → OD W d → y ∈ W → F W a b c d y → OD W y

def below (H i x : Z) := ∃ j ∈ i, pair j x ∈ H

def Row (F : Operation) (W H i x : Z) :=
  OrdinalTest x ∨ ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, ∃ d ∈ W,
    below H i a ∧ below H i b ∧ below H i c ∧ below H i d ∧ F W a b c d x

def Good (F : Operation) (W H : Z) := ∀ i ∈ W, ∀ x ∈ W, pair i x ∈ H → Row F W H i x

def Term (F : Operation) (W x : Z) :=
  ∃ H ∈ W, Good F W H ∧ ∃ i ∈ W, pair i x ∈ H

theorem row_code (f : Code F) (h i x : ι) :
    Expressible (fun W v => Row F W (v h) (v i) (v x)) := by
  unfold Row OrdinalTest below
  firstOrder
  apply f

theorem term_code (f : Code F) (x : ι) : Expressible (fun W v => Term F W (v x)) := by
  unfold Term Good
  firstOrder
  apply f

theorem Term.mem (t : Term F W x) (m : ModelsZF W) : x ∈ W := by
  obtain ⟨H,h,_,_,_,e⟩ := t
  exact snd_in m.trans (m.trans _ h e)

theorem Term.sound (t : Term F W x) (m : ModelsZF W) (p : Preserves F) : OD W x := by
  have hx := t.mem m
  obtain ⟨H,_,good,i,hi,e⟩ := t
  induction i using ZFSet.inductionOn generalizing x with
  | _ i ih =>
    have low (y) (hy : y ∈ W) (k : below H i y) : OD W y := by
      obtain ⟨j,hj,t⟩ := k
      exact ih j hj hy (m.trans _ hi hj) t
    rcases good _ hi _ hx e with o|⟨a,ha,b,hb,c,hc,d,hd,u,v,w,z,r⟩
    · exact ordinal hx (ordinal_iff.mp o)
    exact p m (low a ha u) (low b hb v) (low c hc w) (low d hd z) hx r

theorem Row.mono (r : Row F W H i x) (sub : H ⊆ H') : Row F W H' i x := by
  have low (z) (k : below H i z) : below H' i z :=
    let ⟨j,hj,v⟩ := k
    ⟨j,hj,sub v⟩
  rcases r with o|⟨a,ha,b,hb,c,hc,d,hd,u,v,w,z,t⟩
  · exact .inl o
  exact .inr ⟨a,ha,b,hb,c,hc,d,hd,low _ u,low _ v,low _ w,low _ z,t⟩

theorem Good.union (h : Good F W H) (k : Good F W H') : Good F W (H ∪ H') := by
  intro j hj y hy e
  rcases mem_union.mp e with l|l
  · exact (h _ hj _ hy l).mono fun _ b => mem_union.mpr (.inl b)
  exact (k _ hj _ hy l).mono fun _ b => mem_union.mpr (.inr b)

theorem Good.append (h : Good F W H) (m : ModelsZF W) (hh : H ∈ W)
    (hi : i ∈ W) (hx : x ∈ W) (r : Row F W H i x) : Term F W x := by
  refine ⟨_,m.adjoin (m.ordered hi hx) hh,?_,i,hi,mem_insert _ _⟩
  intro j hj y hy e
  rcases mem_insert_iff.mp e with l|l
  · obtain ⟨rfl,rfl⟩ := pair_inj.mp l
    exact r.mono fun _ b => mem_insert_of_mem _ b
  exact (h _ hj _ hy l).mono fun _ b => mem_insert_of_mem _ b

theorem term_ord (m : ModelsZF W) (hx : x ∈ W) (o : x.IsOrdinal) : Term F W x :=
  Good.append (fun _ _ _ _ h => (notMem_empty _ h).elim) m m.empty m.empty hx
    (.inl (ordinal_iff.mpr o))

theorem combine (m : ModelsZF W) (a' : Term F W a) (b' : Term F W b)
    (c' : Term F W c) (d' : Term F W d) (hx : x ∈ W) (r : F W a b c d x) : Term F W x := by
  have ha := a'.mem m
  have hb := b'.mem m
  have hc := c'.mem m
  have hd := d'.mem m
  obtain ⟨A,hA,h₁,i,hi,e₁⟩ := a'
  obtain ⟨B,hB,h₂,j,hj,e₂⟩ := b'
  obtain ⟨C,hC,h₃,k,hk,e₃⟩ := c'
  obtain ⟨D,hD,h₄,l,hl,e₄⟩ := d'
  have z := m.adjoin hi (m.adjoin hj (m.pair _ hk _ hl))
  apply ((h₁.union h₂).union (h₃.union h₄)).append m (m.un (m.un hA hB) (m.un hC hD)) z hx
  exact .inr ⟨a,ha,b,hb,c,hc,d,hd,⟨i,by simp,by simp [e₁]⟩,⟨j,by simp,by simp [e₂]⟩,
    ⟨k,by simp,by simp [e₃]⟩,⟨l,by simp,by simp [e₄]⟩,r⟩

end
end UniversalDet.OrdinalDefinition
