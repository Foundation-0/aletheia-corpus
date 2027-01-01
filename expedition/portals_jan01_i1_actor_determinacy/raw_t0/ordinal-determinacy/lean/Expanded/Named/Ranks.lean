import Expanded.Named.Obstruction
import Foundations.Model

/-! Rank definitions with parameters from D. The first-order test reads a
unique output from an ordinal-definable assignment table using a tuple in
the actual Berkeley class. It never quantifies over truth in W. -/
namespace UniversalDet.Expanded.Named
noncomputable section
open ZFSet Forcing Comparison.Hull OrdinalDefinition
open Foundations.Berkeley
variable {D K W B t i X : Z} {Ω : Cardinal.{0}} {n : ℕ} {ι : Type}

def OverRank (D W B : Z) : Prop :=
  ∃ η : Ord, η.toZFSet ∈ W ∧ B ∈ rankIn W η ∧
    ∃ (n : ℕ) (φ : Form (Option (Fin n))) (v : Fin n → Z),
      InModel D v ∧ InModel (rankIn W η) v ∧
        ∀ Y ∈ rankIn W η, Holds (rankIn W η) φ (bindVar Y v) ↔ Y = B

def Internal (W B : Z) : Prop :=
  ∃ A ∈ W, Generated W A ∧ ∃ t ∈ W, Inside W t ∧ ∃ i ∈ W,
    Inside W i ∧ only readOp W A t i t B

theorem internal_code (x : ι) : Expressible (fun W v => Internal W (v x)) := by
  unfold Internal
  apply Expressible.bound
  apply Expressible.conj (generated_code _)
  apply Expressible.bound
  apply Expressible.conj (inside_code _)
  apply Expressible.bound
  apply Expressible.conj (inside_code _)
  apply only_code code_read

theorem reflect_definition (w : Construction.Witness D W) (d : Defines D W B) :
    OverRank D W B := by
  obtain ⟨hb,n,p,v,hv,u⟩ := d
  have m := w.world.1.1
  have envW : InModel W v := fun j => w.sub (hv j)
  obtain ⟨η,hη,hh,el⟩ := reflects w (m.pair _ hb _ (tuple_mem m envW))
  have tr := rankIn_trans m.trans η
  have b := tr _ hh (show B ∈ ({B,ZFSet.range v} : Z) by simp)
  have z := tr _ hh (show ZFSet.range v ∈ ({B,ZFSet.range v} : Z) by simp)
  have env : InModel (rankIn W η) v := fun j => tr _ z (mem_range.mpr ⟨j,rfl⟩)
  refine ⟨η,hη,b,n,p,v,hv,env,?_⟩
  intro y hy
  exact (Limit.cut_holds el p _ (env.cons hy)).trans (u _ (rankIn_iff.mp hy).1)

theorem params_in (m : ModelsZF D) (v : Fin n → Z) (hv : InModel X v) (hd : InModel D v) :
    ∃ t ∈ D, IsFunc (natZ n) X t ∧ Fits Fin.val v t := by
  induction n with
  | zero =>
    have z : natZ 0 = ∅ := by simp [natZ]
    refine ⟨∅,m.empty,?_,fun i => i.elim0⟩
    rw [z]
    exact ⟨fun _ k => (notMem_empty _ k).elim,fun _ k => (notMem_empty _ k).elim⟩
  | succ n ih =>
    obtain ⟨a,ha,k,fit⟩ := ih (v ∘ Fin.castSucc) (fun _ => hv _) (fun _ => hd _)
    refine ⟨_,m.adjoin (m.ordered (natZ_mem m n) (hd (Fin.last n))) ha,
      extend k (hv (Fin.last n)),?_⟩
    intro j
    induction j using Fin.lastCases with
    | last => exact mem_insert _ _
    | cast l => exact mem_insert_of_mem _ (fit l)

theorem rank_to_internal (m : ModelsZF W) (d : ModelsZF D) (eq : D = (N W).carrier)
    (p : OverRank D W B) : Internal W B := by
  subst D
  obtain ⟨η,hη,hb,n,φ,v,hd,hv,uniq⟩ := p
  obtain ⟨a,ha,k,fit⟩ := params_in d v hv hd
  let f := fun j => Option.elim j n (Fin.val : Fin n → ℕ)
  obtain ⟨A,hA,fn,h⟩ := interpret m (OrdinalDefinition.rank m hη) φ f (n+1) (by
    rintro (_|j)
    · exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt j.isLt)
  have hq := m.adjoin (m.ordered (natZ_mem m n) (rankIn_iff.mp hb).1) (sub W ha)
  have e : Fits f (bindVar B v) (insert (pair (natZ n) B) a) := by
    rintro (_|j)
    · exact mem_insert _ _
    exact mem_insert_of_mem _ (fit j)
  have hit := (h _ hq (extend k hb) _ e).mpr ((uniq B hb).mpr rfl)
  refine ⟨A,hA.mem m,hA,a,sub W ha,(inside_iff m).mpr ha,natZ n,natZ_mem m n,
    (inside_iff m).mpr (natZ_mem d n),⟨_,hit,fun _ l => mem_insert_of_mem _ l,mem_insert _ _⟩,?_⟩
  rintro y _ ⟨r,hr,u,hy⟩
  have py := (pair_mem_prod.mp ((fn _ hr).1 hy)).2
  have ey : Fits f (bindVar y v) r := by
    rintro (_|j)
    · exact hy
    exact u _ (fit j)
  exact (uniq _ py).mp ((h _ (m.trans _ (hA.mem m) hr) (fn _ hr) _ ey).mp hr)

theorem internal_to_defined (m : ModelsZF W) (eq : D = (N W).carrier)
    (ords : ∀ i ∈ W, i.IsOrdinal → i ∈ D) (p : Internal W B) :
    Defines D W B := by
  subst D
  obtain ⟨A,hA,g,a,ha,d,i,hi,u,l,h⟩ := p
  obtain ⟨_,n,θ,v,hv,o,uniq⟩ := sound m g
  have hb : B ∈ W := by
    obtain ⟨q,hq,_,b⟩ := l
    exact snd_in m.trans (m.trans _ (m.trans _ hA hq) b)
  let z := bindVar a (bindVar i v)
  have hz : InModel (N W).carrier z := by
    rintro (_|_|j)
    · exact (inside_iff m).mp d
    · exact (inside_iff m).mp u
    exact ords _ (hv j) (o j)
  let P := Option (Option (Option (Option (Fin n))))
  let ψ := rename (Option.map ((some ∘ some ∘ some) : Fin n → Option (Option (Option (Fin n))))) θ
  obtain ⟨ρ,e⟩ := code_read (ι := P) none (some (some none)) (some (some (some none)))
    (some (some none)) (some none)
  obtain ⟨k,φ,t,ht,r⟩ := reparam hz W (.ex (.conj ψ ρ))
  refine ⟨hb,k,φ,t,ht,?_⟩
  intro Y hy
  have f (x) (hx : x ∈ W) : Holds W ψ (bindVar x (bindVar Y z)) ↔ x = A := by
    unfold Holds ψ
    rw [sat_rename,bind_comp]
    exact uniq x hx
  have hzW : InModel W z := fun j => sub W (hz j)
  have hit : Holds W ρ (bindVar A (bindVar Y z)) ↔ readOp W A a i a Y :=
    e W m.trans _ _ ((hzW.cons hy).cons hA)
  rw [r]
  constructor
  · rintro ⟨x,hx,c,b⟩
    obtain rfl := (f x hx).mp c
    exact h _ hy (hit.mp b)
  rintro rfl
  exact ⟨A,hA,(f A hA).mpr rfl,hit.mpr l⟩

theorem internal_unrestricted (r : Integration.Joint Ω D K W) :
    Defines D W B ↔ Internal W B := by
  have o (i : Z) (hi : i ∈ W) (ord : i.IsOrdinal) : i ∈ D := by
    rw [← ord.toZFSet_rank_eq] at hi ⊢
    exact r.inner.ordinals _ hi
  exact ⟨fun h => rank_to_internal r.zfc.1 r.zf r.identity
      (reflect_definition r.construction.witness h),
    internal_to_defined r.zfc.1 r.identity o⟩

theorem internal (r : Integration.Joint Ω D K W) :
    ∀ B ∈ W, Defines D W B ↔ Internal W B :=
  fun _ _ => internal_unrestricted r

theorem rank_iff (r : Integration.Joint Ω D K W) :
    Defines D W B ↔ OverRank D W B :=
  ⟨reflect_definition r.construction.witness,fun p =>
    (internal_unrestricted r).mpr (rank_to_internal r.zfc.1 r.zf r.identity p)⟩

end
end UniversalDet.Expanded.Named
