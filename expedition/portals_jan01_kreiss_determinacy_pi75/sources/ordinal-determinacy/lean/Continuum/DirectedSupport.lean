import Continuum.BoundedTest
namespace CanonicalContinuum.Directed
noncomputable section
open ZFSet UniversalDet UniversalDet.Search.Code UniversalDet.Forcing
open UniversalDet.Iteration UniversalDet.Iteration.Frame
variable {P : Type*} [Preorder P] {T : Iteration.Frame UniversalDet.Ord P Z Z}
    {M V W H G F A Q S R : Z} {C : Frame.Coding M T} {a : Alphabet C}
    {i j κ η ρ : UniversalDet.Ord} {g : Set P}
    {t : P} {u : Set.Iio ρ → P}
local notation "I" => ρ.toZFSet

def Linked (J Q R F : Z) :=
  ∀ i ∈ J, ∀ j ∈ J, ∀ x ∈ Q, ∀ y ∈ Q, pair i x ∈ F → pair j y ∈ F →
    ∃ k ∈ J, ∃ z ∈ Q, pair k z ∈ F ∧ relates R z x ∧ relates R z y

def Closed (M Q R : Z) (ρ : UniversalDet.Ord) :=
  ∀ F ∈ M, IsFunc ρ.toZFSet Q F → Linked ρ.toZFSet Q R F →
    ∃ p ∈ Q, BelowList ρ.toZFSet Q R F p

def guards (t : P) (u : Set.Iio ρ → P) : Set (P × P) :=
  {e | e.1 = t ∧ e.2 ∈ Set.range u}

theorem gates (p : T.Presentation) (m : ModelsZF M) (a : Alphabet C)
    (top : ∀ i < T.endPt, T.read t i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (r : I ∈ M) (hf : F ∈ M) (fn : IsFunc I C.poset F)
    (code : ∀ n : Set.Iio ρ, pair n.val.toZFSet (C.code (u n)) ∈ F) :
    ∃ L ∈ M, GateCode C 0 (guards t u) L := by
  let B := C.poset.sep fun x => ∃ i ∈ I, pair i x ∈ F
  have h : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ i ∈ v (some 0), pair i (v none) ∈ v (some 1)) := by firstOrder
  have b : B ∈ M := h.sep m C.known ![I,F] (by intro i; fin_cases i; exact r; exact hf)
  refine ⟨_,m.product (m.sing (m.trans _ C.known (a.contains t))) b,?_⟩
  intro s q
  rw [pair_mem_prod,mem_singleton,mem_sep]
  constructor
  · rintro ⟨eq,_,k,e,l⟩
    obtain ⟨z,i,rfl⟩ := Ordinal.mem_toZFSet_iff.mp e
    let n : Set.Iio ρ := ⟨z,i⟩
    exact ⟨t,(zero_fix p top tail t).trans (code_injective p a eq).symm,
      rfl,n,code_injective p a (isFunc_unique fn (code n) l)⟩
  · rintro ⟨v,hv,_,n,eq⟩
    change u n = q at eq
    subst q
    exact ⟨congrArg C.code (hv.symm.trans (zero_fix p top tail v)),a.contains _,_,
      Ordinal.toZFSet_mem_toZFSet_iff.mpr n.property,code n⟩

theorem native (p : T.Presentation) (m : ModelsZF M) (a : Alphabet C)
    (top : ∀ i < T.endPt, T.read t i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (short : ∀ h ∈ C.cuts, ρ < h)
    (r : I ∈ M) (hf : F ∈ M) (fn : IsFunc I C.poset F)
    (code : ∀ n : Set.Iio ρ, pair n.val.toZFSet (C.code (u n)) ∈ F) :
    ∀ k ≤ T.endPt, T.native k (T.merge 0 t (guards t u)) := by
  obtain ⟨_,h,b⟩ := gates p m a top tail r hf fn code
  apply C.formation _ (merge_ground m a bot_le h b) (typed_merge p)
  intro i hi
  have lt : ρ.toZFSet.rank < i := (Ordinal.rank_toZFSet _).trans_lt (short _ hi)
  obtain ⟨z,hz,k⟩ := master_support m.rudimentary (C.direct _ hi) r lt C.known
    hf fn (Frame.Coding.supported hi)
  apply bounded_merge (C.bounded _ hi t)
  refine ⟨z,hz,?_⟩
  rintro s q ⟨_,n,eq⟩ j hj y
  change u n = q at eq
  subst q
  exact k _ _ (code n) _ hj ((C.supports _ _ (hj.trans_le (C.cutLe _ hi))).mpr y)

end
end CanonicalContinuum.Directed
