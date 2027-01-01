import Category.Product
import Category.Baire

/-!
Two applications of the category comparison game. For the difference theorem
we obtain a cylinder on which the set contains all but a meager exception
and translate just one witness for this exception. For ordinal unions we
compare the first covering indices in the two coordinates. The proof uses
induction on the ordinal, never an ordinal list of witnesses to meagerness.
-/
namespace UniversalDet.Stronger.Category
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary
variable {D A B F L n x y z : Z}

namespace Consequences

def flip (z x : Z) := omegaZ.sep (diffBit x z)

theorem flip_real (m : ModelsZF D) (hz : z ∈ Cantor D) (hx : x ∈ Cantor D) :
    flip z x ∈ Cantor D := by
  have a := (mem_powers.mp hz).1
  have b := (mem_powers.mp hx).1
  refine mem_powers.mpr ⟨Rel.sep m m.omega_mem ?_,sep_subset⟩
  unfold diffBit
  model

theorem flip_iff {i : Z} (hi : i ∈ omegaZ) :
    i ∈ flip z x ↔ ¬ (i ∈ x ↔ i ∈ z) :=
  (mem_sep.trans (and_iff_right hi))

theorem translate_nowhere (m : ModelsZF D) (hz : z ∈ Cantor D) (a : Nowhere D A) :
    Nowhere D ((Cantor D).sep fun x => flip z x ∈ A) := by
  intro n hn x hx
  obtain ⟨k,hk,y,hy,sub,p,avoid⟩ := a _ hn _ (flip_real m hz hx)
  refine ⟨k,hk,_,flip_real m hz hy,sub,?_,?_⟩
  · intro i hi
    have w : i ∈ omegaZ := (isOrdinal_toZFSet _).subset_of_mem hn hi
    have e := p _ hi
    rw [flip_iff w] at e ⊢
    tauto
  intro t ht q
  apply avoid _ (mem_sep.mp ht).2
  intro i hi
  have w : i ∈ omegaZ := (isOrdinal_toZFSet _).subset_of_mem hk hi
  have e := q _ hi
  rw [flip_iff w] at e ⊢
  tauto

theorem translate_meager (m : ModelsZF D) (hz : z ∈ Cantor D) (a : Meager D A) :
    Meager D ((Cantor D).sep fun x => flip z x ∈ A) := by
  obtain ⟨F,hf,_,dense,cov⟩ := a
  let G := fun i => (Cantor D).sep fun x => flip z x ∈ ev F i
  have o := m.omega_mem
  have c := cantor_mem m
  have e := m.empty
  have z0 := (mem_powers.mp hz).1
  have g : Fn D G := by unfold G flip diffBit; uniform
  have maps (i) (hi : i ∈ omegaZ) : G i ∈ powers D (Cantor D) :=
    mem_powers.mpr ⟨g.val (m.trans _ o hi),sep_subset⟩
  refine ⟨_,graph_mem (q := G) m o g,graph_fn maps,?_,?_⟩
  · intro n hn
    rw [ev_graph hn]
    exact translate_nowhere m hz (dense _ hn)
  intro x hx
  obtain ⟨i,hi,t⟩ := cov _ (mem_sep.mp hx).2
  exact ⟨i,hi,by rw [ev_graph hi]; exact mem_sep.mpr ⟨(mem_sep.mp hx).1,t⟩⟩

theorem avoid_meager (big : ¬ Meager D A) (small : Meager D B) :
    ∃ x ∈ A, x ∉ B := by
  by_contra! h
  obtain ⟨F,a,b,c,d⟩ := small
  exact big ⟨_,a,b,c,fun x hx => d _ (h _ hx)⟩

theorem initial : prefixEq (natZ 0) ∅ x := by simp [prefixEq,natZ]

end Consequences

open Consequences

theorem difference : CategoryDifference := by
  intro D m ad A h big
  obtain ⟨ha,sub⟩ := mem_powers.mp h
  rcases decision m ad (fun u _ => u ∈ A) (by model) with
    ⟨n,hn,x,hx,y,hy,B,b,e⟩|⟨B,b,e⟩
  · refine ⟨n,hn,?_⟩
    have good (u) (hu : u ∈ Cantor D) (t : prefixEq n x u) (v : u ∉ B) : u ∈ A := by
      obtain ⟨C,c,p⟩ := e u hu t v
      obtain ⟨w,hw,a,d⟩ := baire m hn hy c
      exact p w hw a d
    intro z hz empty
    obtain ⟨u,hu,p,r⟩ := baire m hn hx (combine m b (translate_meager m hz b))
    have first := good u hu p (fun t => r (mem_union.mpr (.inl t)))
    have second : flip z u ∈ A := by
      apply good _ (flip_real m hz hu)
      · intro i hi
        have w : i ∈ omegaZ := (isOrdinal_toZFSet _).subset_of_mem hn hi
        rw [p i hi,flip_iff w]
        have k := empty _ hi
        tauto
      exact fun t => r (mem_union.mpr (.inr (mem_sep.mpr ⟨hu,t⟩)))
    refine ⟨_,first,_,second,?_⟩
    intro i hi
    rw [diffBit,flip_iff hi]
    tauto
  obtain ⟨u,hu,r⟩ := avoid_meager big b
  obtain ⟨C,c,p⟩ := e u (sub hu) initial r
  obtain ⟨v,hv,t⟩ := avoid_meager big c
  exact (p v (sub hv) initial t hv).elim

namespace Consequences

def through (D F L : Z) :=
  (Cantor D).sep fun u => ∃ i ∈ L, u ∈ ev F i

def earlier (D F L u v : Z) :=
  u ∈ through D F L ∧ ∀ i ∈ L, u ∈ ev F i → v ∈ through D F i ∨ v ∈ ev F i

theorem union_meager (m : ModelsZF D) (ad : AD D) (hf : F ∈ D)
    (hl : L ∈ D) (ord : L.IsOrdinal) (small : ∀ i ∈ L, Meager D (ev F i)) :
    Meager D (through D F L) := by
  induction L using ZFSet.mem_wf.induction with
  | h L ih =>
    have short (i) (hi : i ∈ L) : Meager D (through D F i ∪ ev F i) := by
      apply combine m _ (small i hi)
      exact ih i hi (m.trans _ hl hi) (ord.mem hi)
        (fun j hj => small j (ord.subset_of_mem hi hj))
    have o := m.omega_mem
    have e := m.empty
    have defn : Rel D (fun v : Fin 2 → Z => earlier D F L (v 0) (v 1)) := by
      unfold earlier through
      uniform
    rcases decision m ad _ defn with
      ⟨n,hn,x,hx,y,hy,B,b,p⟩|⟨B,b,p⟩
    · obtain ⟨u,hu,h,t⟩ := baire m hn hx b
      obtain ⟨C,d,q⟩ := p u hu h t
      obtain ⟨v,hv,k,l⟩ := baire m hn hy d
      obtain ⟨i,hi,a⟩ := (mem_sep.mp (q v hv k l).1).2
      obtain ⟨w,hw,g,f⟩ := baire m hn hy (combine m d (short i hi))
      have r := (q w hw g (fun j => f (mem_union.mpr (.inl j)))).2 i hi a
      exact (f (mem_union.mpr (.inr (mem_union.mpr r)))).elim
    by_contra big
    obtain ⟨v,hv,t⟩ := avoid_meager big b
    obtain ⟨h,i,hi,a⟩ := mem_sep.mp hv
    obtain ⟨C,d,q⟩ := p v h initial t
    obtain ⟨u,hu,f⟩ := avoid_meager big (combine m d (short i hi))
    have g := (mem_sep.mp hu).1
    apply q u g initial (fun j => f (mem_union.mpr (.inl j)))
    refine ⟨hu,?_⟩
    intro j hj s
    rcases (ord.mem hi).mem_trichotomous (ord.mem hj) with r|r|r
    · exact .inl (mem_sep.mpr ⟨h,i,r,a⟩)
    · exact .inr (r ▸ a)
    · exact (f (mem_union.mpr (.inr (mem_union.mpr
        (.inl (mem_sep.mpr ⟨g,j,r,s⟩)))))).elim

end Consequences

theorem union : CategoryUnion := by
  intro D m ad L hl ord F hf _ small cover
  have h := union_meager m ad hf hl ord small
  have empty : (∅ : Z) ∈ Cantor D :=
    mem_powers.mpr ⟨m.empty,fun _ t => (notMem_empty _ t).elim⟩
  obtain ⟨x,hx,_,no⟩ := baire m (natZ_in_omega 0) empty h
  exact no (mem_sep.mpr ⟨hx,cover _ hx⟩)

end
end UniversalDet.Stronger.Category
