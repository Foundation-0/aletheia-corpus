import Foundations.Weave

/-! A pair of ordinal sets whose images do not vary with the tower
filter can be named by one such set, using the decoding relation
inside the inner model. -/
namespace UniversalDet.Foundations.Names
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Join
variable {J M A B : Z} {δ : Ord} {s : OrdinaryTower M δ}

def Good (J : Z) (s : OrdinaryTower M δ) (A : Z) :=
  OrdSet J A ∧ Fixed s A

def Pairs (J : Z) (s : OrdinaryTower M δ) :=
  ∀ {A B}, Good J s A → Good J s B → ∃ T, Good J s T ∧ Split J T A B

def Basic (J : Z) (s : OrdinaryTower M δ) :=
  ∀ a ∈ J, a.IsOrdinal → Fixed s a

theorem basic_nat (m : ModelsZF J) (h : Basic J s) (n : ℕ) : Good J s (natZ n) :=
  ⟨⟨natZ_mem m n,fun _ k => (isOrdinal_toZFSet _).mem k⟩,h _ (natZ_mem m n) (isOrdinal_toZFSet _)⟩

theorem bound {α : Ord} (h : OrdSet J A) (lt : A.rank < α) : A ⊆ α.toZFSet := by
  intro x hx
  rw [← (h.2 x hx).toZFSet_rank_eq]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ((rank_lt_of_mem hx).trans lt)

theorem pairs (m : ModelsZFC M) (j : ModelsZF J) (sub : J ⊆ M)
    (ord : ∀ x ∈ M, x.IsOrdinal → x ∈ J) (unb : UnboundedSupercompacts M)
    (h : Basic J s) : Pairs J s := by
  intro A B a b
  obtain ⟨β,l,r,hβ⟩ := Levy.larger m.1 (m.1.rankOrdinal (sub a.1.1)) (m.1.rankOrdinal (sub b.1.1))
  obtain ⟨γ,k,sc⟩ := unb β hβ
  have o := isOrdinal_toZFSet γ
  have hk := ord _ sc.2.1.1 o
  have card : CardinalIn J γ := ⟨hk,fun i lt ⟨f,hf,w⟩ => sc.2.1.2 i lt ⟨_,sub hf,w⟩⟩
  obtain ⟨F,hf,p,c⟩ := square_list j card sc.1.le
  let T := weave γ.toZFSet F (natZ 0) (natZ 1) A B
  have ht : T ∈ J := weave_mem j hk hf (natZ_mem j 0) (natZ_mem j 1) a.1.1 b.1.1
  refine ⟨T,⟨⟨ht,?_⟩,?_⟩,split_weave j hk o (Limit.Packing.sub sc.1.le) hf p c
    (bound a.1 (l.trans k)) (bound b.1 (r.trans k))⟩
  · intro x hx
    rcases mem_weave.mp hx with rfl|⟨u,_⟩
    · exact o
    exact o.mem u
  have q := h _ hk o
  have e := fixed m (sub hk) (sub hk) o (sub hf) (p.up sub) q q
  intro i v
  unfold T
  rw [weave_image m.1 _ (sub hk) (sub hf) (natZ_mem m.1 0) (natZ_mem m.1 1) (sub a.1.1) (sub b.1.1),
    weave_image m.1 _ (sub hk) (sub hf) (natZ_mem m.1 0) (natZ_mem m.1 1) (sub a.1.1) (sub b.1.1),
    q i v,e i v,(basic_nat j h 0).2 i v,(basic_nat j h 1).2 i v,a.2 i v,b.2 i v]

end
end UniversalDet.Foundations.Names
