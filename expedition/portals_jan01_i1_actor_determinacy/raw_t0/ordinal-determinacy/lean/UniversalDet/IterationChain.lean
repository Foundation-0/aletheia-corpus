import UniversalDet.IterationLetters

/-! Countable closure in the literal order. A descending list in the
ground is already directed, so one can use the common union with the
zero-stage guard on every entry. The support bound uses only internal
regularity. -/
namespace UniversalDet.Iteration.Frame
open ZFSet Forcing Search.Code
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {M H G F : Z}
    {C : Coding M T} {a : Alphabet C} {S : Stages.Series} {i j : Ord} {g : Set P}

variable {W : Z} {κ : Ord} {t : P} {f : Play (Letter C.poset)} {u : ℕ → P}

omit [Preorder P] in
theorem play_indexed (m : ModelsZF W) (b : Domains C j g W) (ht : Ordinal.omega0 < κ)
    (hf : playZ f ∈ W) (code : ∀ n, C.code (u n) = (f n).val) :
    IndexedIn W κ ((fun p => domain (T.entries p j g)) '' Set.range u) := by
  have funF := play_isFunc f
  refine ⟨Ordinal.omega0,ht,_,b.has_values,_,
    m.compose_mem m.omega_mem b.poset b.has_values hf b.has_graph,
    compose_function funF b.function,?_,?_⟩
  · intro i X h
    obtain ⟨_,_,z,_,p,q⟩ := pair_mem_compose.mp h
    obtain ⟨n,e⟩ := mem_range.mp p
    have eq := (code n).trans (pair_inj.mp e).2
    rw [← eq] at q
    exact .inr ⟨_,⟨n,rfl⟩,(b.matchesValue _ _ q).symm⟩
  · rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    have hp : pair (natZ n) (C.code (u n)) ∈ playZ f := (seqZ_apply _ _ _).mpr (code n).symm
    have hz := (pair_mem_prod.mp (funF.1 hp)).2
    obtain ⟨y,hy,_⟩ := b.function.2 _ hz
    exact ⟨_,y,pair_mem_compose.mpr ⟨natZ_in_omega n,(pair_mem_prod.mp (b.function.1 hy)).2,
      _,hz,hp,hy⟩,b.matchesValue _ _ hy⟩

def chainGuards (t : P) (u : ℕ → P) : Set (P × P) :=
  {e | e.1 = t ∧ e.2 ∈ Set.range u}

theorem chain_table (A : T.Presentation) (m : ModelsZF M) (a : Alphabet C)
    (top : ∀ i < T.endPt, T.read t i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (hf : playZ f ∈ M) (code : ∀ n, C.code (u n) = (f n).val) :
    ∃ L ∈ M, GateCode C 0 (chainGuards t u) L := by
  let B := C.poset.sep fun p => ∃ i ∈ omegaZ, pair i p ∈ playZ f
  have h : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ i ∈ v (some 0), pair i (v none) ∈ v (some 1)) := by firstOrder
  have b : B ∈ M := h.sep m C.known ![omegaZ,playZ f]
    (by intro i; fin_cases i; exact m.omega_mem; exact hf)
  refine ⟨_,m.product (m.sing (m.trans _ C.known (a.contains t))) b,?_⟩
  intro s p
  rw [pair_mem_prod,mem_singleton,mem_sep]
  constructor
  · rintro ⟨eq,_,k,_,l⟩
    obtain ⟨n,w⟩ := mem_range.mp l
    exact ⟨t,(zero_fix A top tail t).trans (code_injective A a eq).symm,
      rfl,n,code_injective A a ((code n).trans (pair_inj.mp w).2)⟩
  · rintro ⟨v,hv,_,n,eq⟩
    change u n = p at eq
    subst p
    exact ⟨congrArg C.code (hv.symm.trans (zero_fix A top tail v)),a.contains _,_,
      natZ_in_omega n,(seqZ_apply _ _ _).mpr (code n).symm⟩

theorem chain_native (A : T.Presentation) (m : ModelsZF M) (a : Alphabet C)
    (top : ∀ i < T.endPt, T.read t i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (short : ∀ h ∈ C.cuts, Ordinal.omega0 < h)
    (hf : playZ f ∈ M) (code : ∀ n, C.code (u n) = (f n).val) :
    ∀ k ≤ T.endPt, T.native k (T.merge 0 t (chainGuards t u)) := by
  obtain ⟨_,h,g⟩ := chain_table A m a top tail hf code
  apply C.formation _ (merge_ground m a bot_le h g) (typed_merge A)
  intro i hi
  have lt : omegaZ.rank < i := (Ordinal.rank_toZFSet _).trans_lt (short _ hi)
  obtain ⟨z,hz,b⟩ := master_support m.rudimentary (C.direct _ hi) m.omega_mem lt C.known
    hf (play_isFunc f) (Coding.supported hi)
  apply bounded_merge (C.bounded _ hi t)
  refine ⟨z,hz,?_⟩
  rintro s p ⟨_,n,eq⟩ j hj h
  change u n = p at eq
  subst p
  have e : pair (natZ n) (C.code (u n)) ∈ playZ f := (seqZ_apply _ _ _).mpr (code n).symm
  exact b _ _ e _ hj ((C.supports _ _ (hj.trans_le (C.cutLe _ hi))).mpr h)

end
end UniversalDet.Iteration.Frame
