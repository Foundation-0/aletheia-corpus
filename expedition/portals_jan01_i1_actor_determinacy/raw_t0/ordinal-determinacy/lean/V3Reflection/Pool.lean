import V3Reflection.Duel
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
local notation "T₀" => Fixed M x

open UniversalDet.Boundary (numTable)
open CanonicalContinuum.Arithmetic

def localWorld (M L x : Z) := Fixed M (pair L x)
def observed (M L x : Z) := rows M (pair L x)
def pool (M L Y : Z) := (space M Y).sep (fun A => Def M (Params {pair L Y}) A)
def OrdSet (L : Z) := ∀ a ∈ L, a.IsOrdinal

local notation "V₀" => localWorld M L x
local notation "Z₀" => observed M L x

theorem left_def (m : ModelsZF M) (i : L ∈ M) (j : x ∈ M) :
    Def M (Params {pair L x}) L := (Labels.components m (own (m.ordered i j))).1
theorem right_def (m : ModelsZF M) (i : L ∈ M) (j : x ∈ M) :
    Def M (Params {pair L x}) x := (Labels.components m (own (m.ordered i j))).2

theorem local_zfc (m : ModelsZF M) (i : L ∈ M) (j : x ∈ M) : ModelsZFC V₀ :=
  fixedZFC m (m.ordered i j)

theorem in_observed (m : ModelsZF M) (i : L ∈ M) (j : x ∈ reals M) : x ∈ Z₀ :=
  (rows_iff m (m.ordered i (word.mp j).1) j).mpr (right_def m i (word.mp j).1)

theorem observed_ideal (m : ModelsZF M) (i : L ∈ M) (j : x ∈ M) : Ideal M Z₀ := by
  have h := real_ideal (local_zfc m i j).1
  exact ⟨Parameters.sub h.mem,fun _ a => word.mpr ⟨Parameters.sub (rows_sub a),(word.mp a).2⟩,
    h.nonempty,h.down,h.direct⟩

theorem observed_mono (m : ModelsZF M) (l : L ∈ M) (i : x ∈ reals M)
    (h : y ∈ Z₀) : localWorld M L y ⊆ V₀ := by
  have d := Referee.pair_def m (left_def m l (word.mp i).1) (Parameters.definable m (rows_sub h))
  exact mono m d

theorem observed_same (m : ModelsZF M) (l : L ∈ M) (i : x ∈ reals M)
    (j : y ∈ reals M) (h : Z₀ = observed M L y) : V₀ = localWorld M L y :=
  ZFSet.ext fun _ => ⟨fun a => observed_mono m l j (h ▸ in_observed m l i) a,
    fun a => observed_mono m l i (h.symm ▸ in_observed m l j) a⟩

theorem observed_stable (m : ModelsZF M) (l : L ∈ M) (i : x ∈ reals M)
    (h : y ∈ Z₀) (w : Computes y x) : Z₀ = observed M L y := by
  have j := (observed_ideal m l (word.mp i).1).sub h
  have k := (observed_ideal m l (word.mp j).1).down (in_observed m l j) w
  have e : V₀ = localWorld M L y :=
    ZFSet.ext fun _ => ⟨fun a => observed_mono m l j k a,fun a => observed_mono m l i h a⟩
  exact congrArg (sequences · W₀) e

def Witnesses (M w L x Y : Z) :=
  IsFunc w w x ∧ ∃ p ∈ M, p = pair L x ∧
    ∀ u ∈ M, u ∈ Y ↔ InH M p u ∧ IsFunc w w u

theorem witnesses_code (w l x y : ι) :
    Expressible (fun M v => Witnesses M (v w) (v l) (v x) (v y)) := by
  unfold Witnesses
  apply Expressible.conj (by firstOrder)
  apply Expressible.bound
  apply Expressible.conj (by firstOrder)
  apply Expressible.univ
  apply Expressible.iff (by firstOrder)
  apply Expressible.conj _ (by firstOrder)
  apply inH_code

theorem witnesses (m : ModelsZF M) (l : L ∈ M) (i : x ∈ M) (a : Y ∈ M) :
    Witnesses M W₀ L x Y ↔ x ∈ reals M ∧ Y = Z₀ := by
  constructor
  · rintro ⟨g,p,_,rfl,h⟩
    refine ⟨word.mpr ⟨i,g⟩,?_⟩
    ext u
    rw [observed,rows,word,← inH m (m.ordered l i)]
    exact ⟨fun b => (h _ (m.trans _ a b)).mp b,
      fun b => (h _ (Parameters.sub ((inH m (m.ordered l i)).mp b.1))).mpr b⟩
  rintro ⟨g,rfl⟩
  exact ⟨(word.mp g).2,_,m.ordered l i,rfl,fun _ _ => by
    rw [inH m (m.ordered l i),observed,rows,word]⟩

def Recovered (M w L Y z : Z) :=
  ∃ x ∈ M, Witnesses M w L x Y ∧ ∃ p ∈ M, p = pair L x ∧ InH M p z

theorem recovered_code (w l y z : ι) :
    Expressible (fun M v => Recovered M (v w) (v l) (v y) (v z)) := by
  unfold Recovered
  apply Expressible.bound
  apply Expressible.conj (witnesses_code _ _ _ _)
  apply Expressible.bound
  apply Expressible.conj (by firstOrder)
  apply inH_code

theorem world_class (m : ModelsZF M) (l : L ∈ M) (i : x ∈ reals M) :
    Class M (Params {pair L Z₀}) V₀ := by
  have r := (observed_ideal m l (word.mp i).1).mem
  apply ((((Pred.of_code m (recovered_code none (some none) (some (some none))
      (some (some (some ()))))).fix (omega_def m)).fix (left_def m l r)).fix
      (right_def m l r)).change
  intro v h
  change Recovered M W₀ L Z₀ (v ()) ↔ _
  constructor
  · rintro ⟨y,j,a,_,k,rfl,t⟩
    obtain ⟨u,e⟩ := (witnesses m l j r).mp a
    rw [observed_same m l i u e]
    exact (inH m k).mp t
  have j := (word.mp i).1
  exact fun t => ⟨_,j,(witnesses m l j r).mpr ⟨i,rfl⟩,_,m.ordered l j,rfl,
    (inH m (m.ordered l j)).mpr t⟩

theorem internal_lift (m : ModelsZF M) (l : L ∈ M) (i : x ∈ reals M) (k : OD V₀ A) :
    Def M (Params {pair L Z₀}) A := by
  have d := world_class m l i
  obtain ⟨a,n,φ,v,u,o,e⟩ := k
  have z := (Definition.relativize Parameters.sub d φ).constants (f := v)
    (fun j => parameter (Parameters.sub (u j)) (.inl (o j)))
  refine ⟨Parameters.sub a,(d.conj z).change ?_⟩
  intro w _
  exact ⟨fun h => (e _ h.1).mp h.2,fun q => ⟨q.symm ▸ a, (e _ (q.symm ▸ a)).mpr q⟩⟩

theorem pool_iff :
    A ∈ pool M L Y ↔ A ⊆ Y ∧ Def M (Params {pair L Y}) A := by
  rw [pool,mem_sep,in_space]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2⟩⟩

theorem pool_sub (m : ModelsZF M) (l : L ∈ M) (i : x ∈ M) (b : Y ∈ V₀) :
    pool M L Y ⊆ V₀ := by
  intro A h
  obtain ⟨s,d⟩ := pool_iff.mp h
  have v := Referee.pair_def m (left_def m l i) (Parameters.definable m b)
  exact Parameters.introduce m (m.sing (m.ordered l i)) (substitute d v)
    (fun _ j => Parameters.trans m _ b (s j))

theorem pool_def (m : ModelsZF M) (l : Def M π L) (d : Def M π Y) :
    Def M π (pool M L Y) := by
  have c := d.power m
  have a : Class M π (pool M L Y) := by
    apply (c.members.conj ((Pred.of_code m (Parameters.rep_code none (some ()))).fix
      ((Referee.pair_def m l d).singleton m))).change
    intro v h
    rw [pool,mem_sep]
    exact and_congr Iff.rfl ⟨Parameters.sound m (h ()),Parameters.complete m⟩
  exact a.capture m c.1 sep_subset

theorem pool_mem (m : ModelsZF M) (l : L ∈ M) (i : x ∈ M) (b : Y ∈ V₀) :
    pool M L Y ∈ V₀ :=
  Parameters.introduce m (m.sing (m.ordered l i))
    (pool_def m (left_def m l i) (Parameters.definable m b)) (pool_sub m l i b)

theorem pool_duel (m : ModelsZF M) (l : L ∈ M) (b : Y ∈ M)
    (a : A ∈ pool M L Y) (c : C ∈ pool M L Y) : duel Y A C ∈ pool M L Y :=
  pool_iff.mpr ⟨sep_subset,duel_def m (right_def m l b) (pool_iff.mp a).2 (pool_iff.mp c).2⟩

def FamilyWins (M L Y : Z) := ∀ A ∈ pool M L Y, Settled Y A

theorem observed_reflects (m : ModelsZF M) (l : L ∈ M) (i : x ∈ reals M)
    (h : FamilyWins M L Z₀) :
    (∀ A ∈ pool M L Z₀, IsPayoff V₀ W₀ A ∧ WinnerIn V₀ W₀ A) ∧ DeterminedOD V₀ W₀ := by
  have k := (word.mp i).1
  have t := (local_zfc m l k).1
  have y := (real_ideal t).mem
  refine ⟨fun A a => ⟨payoff_of_sub t (pool_sub m l k y a) (pool_iff.mp a).1,
    (settled_iff t).mp (h _ a)⟩,fun A a d => (settled_iff t).mp (h _ (pool_iff.mpr
      ⟨payoff_sub t a,internal_lift m l i d⟩))⟩

end
end V3Reflection
