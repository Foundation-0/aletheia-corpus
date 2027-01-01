import UniversalDet.SearchFoundation
import UniversalDet.SearchRecursive

/-! A concrete form of dependent choice in the transitive ground.
A descending chain seen from outside yields one inside, with the same root. -/
namespace UniversalDet.Search.Code.Foundation
noncomputable section
open ZFSet
local notation "P₂" => ZFSet.pair
variable {M S R B : Z}

def Targets (B R x : Z) := B.sep (fun y => P₂ x y ∈ R)

theorem targets_in (m : ModelsZF M) (hb : B ∈ M) (hr : R ∈ M) {x : Z} (hx : x ∈ M) :
    Targets B R x ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      P₂ (v (some 0)) (v none) ∈ v (some 1)) := by firstOrder
  exact e.sep m hb ![x,R] (by intro i; fin_cases i; exact hx; exact hr)

def Chooses (M B R G x y : Z) :=
  ∃ a ∈ M, (∀ z ∈ a, z ∈ B) ∧
    (∀ z ∈ B, z ∈ a ↔ P₂ x z ∈ R) ∧ P₂ a y ∈ G

theorem chooses_iff (m : ModelsZF M) (hb : B ∈ M) (hr : R ∈ M)
    {x : Z} (hx : x ∈ M) (G y : Z) :
    Chooses M B R G x y ↔ P₂ (Targets B R x) y ∈ G := by
  constructor
  · rintro ⟨a,_,sub,eq,h⟩
    have e : a = Targets B R x := by
      ext z
      rw [Targets,mem_sep]
      exact ⟨fun hz => ⟨sub _ hz,(eq _ (sub _ hz)).mp hz⟩,fun k => (eq _ k.1).mpr k.2⟩
    exact e ▸ h
  · intro h
    exact ⟨_,targets_in m hb hr hx,fun _ k => sep_subset k,
      fun z k => by rw [Targets,mem_sep,and_iff_right k],h⟩

theorem pick (m : ModelsZF M) (hb : B ∈ M) (hr : R ∈ M)
    (total : ∀ x ∈ B, ∃ y ∈ B, P₂ x y ∈ R)
    (s : Selection M B) (x : El B) :
    ∃ y : El B, P₂ x.val y.val ∈ R ∧ ∀ z, Chooses M B R s.graph x.val z ↔ y.val = z := by
  have hx := m.trans _ hb x.property
  obtain ⟨z,hz,e⟩ := total _ x.property
  obtain ⟨y,hy,hg,hu⟩ := s.picks _ (targets_in m hb hr hx) sep_subset
    ⟨z,mem_sep.mpr ⟨hz,e⟩⟩
  exact ⟨⟨y,(mem_sep.mp hy).1⟩,(mem_sep.mp hy).2,fun u =>
    (chooses_iff m hb hr hx _ _).trans
      ⟨fun k => (hu _ k).symm,fun e => e ▸ hg⟩⟩

def OrbitTest (M : Z) (v : Option (Fin 6) → Z) :=
  ∃ n ∈ v (some 0), ∃ z ∈ v (some 1), v none = P₂ n z ∧ ∃ k ∈ M, ∃ h ∈ M,
    Succ n k ∧ IsFunc k (v (some 1)) h ∧ P₂ (v (some 2)) (v (some 3)) ∈ h ∧
    P₂ n z ∈ h ∧ ∀ i ∈ n, ∃ j ∈ k, ∃ x ∈ v (some 1), ∃ y ∈ v (some 1),
      Succ i j ∧ P₂ i x ∈ h ∧ P₂ j y ∈ h ∧
        Chooses M (v (some 1)) (v (some 4)) (v (some 5)) x y

theorem orbit_expressible : Expressible OrbitTest := by
  unfold OrbitTest Succ Chooses
  firstOrder

theorem orbit (m : ModelsZF M) (hb : B ∈ M) (hr : R ∈ M)
    (s : Selection M B) (f : Play (El B))
    (step : ∀ i z, Chooses M B R s.graph (f i).val z ↔ (f (i+1)).val = z) :
    playZ f ∈ M := by
  let v : Fin 6 → Z := ![omegaZ,B,natZ 0,(f 0).val,R,s.graph]
  have hv : InModel M v := by
    intro i
    fin_cases i
    · exact m.omega_mem
    · exact hb
    · exact natZ_mem m _
    · exact m.trans _ hb (f 0).property
    · exact hr
    · exact s.member
  have eq : playZ f = (prod omegaZ B).sep (fun z => OrbitTest M (bindVar z v)) := by
    ext z
    rw [mem_sep]
    constructor
    · intro h
      obtain ⟨n,rfl⟩ := mem_range.mp h
      let l := prefixAt f (n+1)
      have len : l.length = n+1 := prefix_length _ _
      have at' (i : ℕ) (hi : i ≤ n) : P₂ (natZ i) (f i).val ∈ posZ l := by
        simpa only [l,prefixAt,List.getElem_ofFn] using
          posZ_at l i (by rw [len]; exact Nat.lt_succ_of_le hi)
      have fn := posZ_isFunc l
      rw [len] at fn
      refine ⟨pair_mem_prod.mpr ⟨natZ_in_omega n,(f n).property⟩,_,natZ_in_omega n,
        _,(f n).property,rfl,_,natZ_mem m (n+1),_,posZ_internal m hb l,
        (succ_iff n _).mpr rfl,fn,at' 0 (Nat.zero_le _),at' n le_rfl,?_⟩
      intro i hi
      obtain ⟨j,hj,rfl⟩ := natZ_cases hi
      exact ⟨_,natZ_lt.mpr (Nat.succ_lt_succ hj),_,(f j).property,_,(f (j+1)).property,
        (succ_iff _ _).mpr rfl,at' j hj.le,at' _ hj,(step j _).mpr rfl⟩
    · rintro ⟨_,n,hn,y,_,eq,k,_,h,_,hk,fn,h0,hy,hstep⟩
      change z = P₂ n y at eq
      obtain ⟨a,rfl⟩ := omegaZ_cases hn
      obtain rfl := (succ_iff _ _).mp hk
      have entry (i : ℕ) (hi : i ≤ a) : P₂ (natZ i) (f i).val ∈ h := by
        induction i with
        | zero => exact h0
        | succ i ih =>
          have lt : i < a := hi
          obtain ⟨j,_,x,_,u,_,hj,hx,hu,e⟩ := hstep _ (natZ_lt.mpr lt)
          obtain rfl := (succ_iff _ _).mp hj
          obtain rfl := (fn.2 _ (natZ_lt.mpr (Nat.lt_succ_of_le lt.le))).unique (ih lt.le) hx
          rw [(step _ _).mp e]
          exact hu
      rw [eq]
      exact (at_nat _ _).mpr
        ((fn.2 _ (natZ_lt.mpr (Nat.lt_succ_self a))).unique (entry _ le_rfl) hy)
  rw [eq]
  exact orbit_expressible.sep m (m.product m.omega_mem hb) v hv

theorem dependent_choice (m : ModelsZF M) (ac : ChoiceIn M) (hb : B ∈ M) (hr : R ∈ M)
    (total : ∀ x ∈ B, ∃ y ∈ B, P₂ x y ∈ R) (a : El B) :
    ∃ f : Play (El B), old M f ∧ f 0 = a ∧ ∀ i, P₂ (f i).val (f (i+1)).val ∈ R := by
  obtain ⟨s⟩ := selection_exists m ac hb
  let g := fun x => (pick m hb hr total s x).choose
  let f : Play (El B) := Nat.rec a (fun _ x => g x)
  exact ⟨f,orbit m hb hr s f (fun i => (pick m hb hr total s (f i)).choose_spec.2),
    rfl,fun i => (pick m hb hr total s (f i)).choose_spec.1⟩

/-- Well-foundedness of every set relation is absolute. The internally
constructed descending chain starts at the supplied external initial vertex. -/
theorem chain_reflection (m : ModelsZF M) (ac : ChoiceIn M) (hs : S ∈ M) (hr : R ∈ M)
    (d : Play (El S)) (step : ∀ n, P₂ (d n).val (d (n+1)).val ∈ R) :
    ∃ f : Play (El S), old M f ∧ f 0 = d 0 ∧ ∀ i, P₂ (f i).val (f (i+1)).val ∈ R := by
  let B := S.sep (fun x => x ∉ Good M S R)
  have e : Expressible (fun _ (v : Option (Fin 1) → Z) => ¬ v none ∈ v (some 0)) := by
    firstOrder
  have hb : B ∈ M := e.sep m hs (fun _ => Good M S R) (fun _ => good_in m hs hr)
  have total (x) (hx : x ∈ B) : ∃ y ∈ B, P₂ x y ∈ R := by
    obtain ⟨h,n⟩ := mem_sep.mp hx
    obtain ⟨y,hy,r,k⟩ := bad_child m hs hr h n
    exact ⟨y,mem_sep.mpr ⟨hy,k⟩,r⟩
  let a : El B := ⟨_,mem_sep.mpr ⟨(d 0).property,not_good m step⟩⟩
  obtain ⟨f,hf,h0,h⟩ := dependent_choice m ac hb hr total a
  let lift : El B → El S := fun z => ⟨z.val,sep_subset z.property⟩
  exact ⟨lift ∘ f,hf,congrArg lift h0,h⟩

end
end UniversalDet.Search.Code.Foundation
