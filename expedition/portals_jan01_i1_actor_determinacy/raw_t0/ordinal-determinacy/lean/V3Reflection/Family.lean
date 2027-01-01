import V3Reflection.World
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

theorem family_def (m : ModelsZF M) (d : Def M π Y) :
    Def M π (family M Y) := by
  have c := d.power m
  have a : Class M π (family M Y) := by
    apply (c.members.conj ((Pred.of_code m (Parameters.rep_code none (some ()))).fix
      (d.singleton m))).change
    intro v h
    rw [family,mem_sep]
    exact and_congr Iff.rfl ⟨Parameters.sound m (h ()), Parameters.complete m⟩
  exact a.capture m c.1 sep_subset

theorem family_mem (m : ModelsZF M) (a : x ∈ M) (b : Y ∈ T₀) :
    family M Y ∈ T₀ :=
  Parameters.introduce m (m.sing a) (family_def m (Parameters.definable m b)) (family_sub m a b)

theorem family_payoff (m : ModelsZF M) (i : x ∈ M) (q : A ∈ family M (rows M x)) :
    IsPayoff T₀ W₀ A :=
  ⟨family_sub m i (rows_mem m i) q,
    fun _ j => isFunc_iff_play.mp (word.mp ((family_iff.mp q).1 j)).2⟩

def InH (M x z : Z) := ∃ T ∈ M, x ∈ T ∧ (∀ u ∈ T, u = x) ∧ Parameters.Inside M T z

theorem inH_code (x z : ι) : Expressible (fun M v => InH M (v x) (v z)) := by
  unfold InH
  apply Expressible.bound
  apply Expressible.conj (by firstOrder)
  apply Expressible.conj (by firstOrder)
  apply Parameters.code

theorem inH (m : ModelsZF M) (i : x ∈ M) : InH M x z ↔ z ∈ T₀ := by
  rw [Fixed,Parameters.member m]
  constructor
  · rintro ⟨T,_,j,q,k⟩
    have e : T = {x} := by
      ext z
      rw [mem_singleton]
      exact ⟨q z,fun h => h.symm ▸ j⟩
    rwa [e] at k
  exact fun h => ⟨_,m.sing i,mem_singleton.mpr rfl,fun _ k => mem_singleton.mp k,h⟩

def HasRows (M w y R : Z) :=
  IsFunc w w y ∧ ∀ u ∈ M, u ∈ R ↔ InH M y u ∧ IsFunc w w u

theorem hasRows_code (w y r : ι) : Expressible (fun M v => HasRows M (v w) (v y) (v r)) := by
  unfold HasRows
  apply Expressible.conj (by firstOrder)
  apply Expressible.univ
  apply Expressible.iff (by firstOrder)
  apply Expressible.conj _ (by firstOrder)
  apply inH_code

theorem hasRows (m : ModelsZF M) (i : y ∈ M) (r : R ∈ M) :
    HasRows M W₀ y R ↔ y ∈ reals M ∧ R = rows M y := by
  constructor
  · rintro ⟨a,t⟩
    refine ⟨word.mpr ⟨i,a⟩,?_⟩
    ext u
    rw [rows,word,← inH m i]
    constructor
    · exact fun h => (t u (m.trans _ r h)).mp h
    exact fun h => (t u (Parameters.sub ((inH m i).mp h.1))).mpr h
  rintro ⟨h,rfl⟩
  exact ⟨(word.mp h).2,fun _ _ => by rw [inH m i,rows,word]⟩

def Recover (M w R z : Z) := ∃ y ∈ M, HasRows M w y R ∧ InH M y z

theorem recover_code (w r z : ι) :
    Expressible (fun M v => Recover M (v w) (v r) (v z)) := by
  unfold Recover
  apply Expressible.bound
  apply Expressible.conj
  · apply hasRows_code
  apply inH_code

theorem recover_iff (m : ModelsZF M) (i : x ∈ reals M) :
    Recover M W₀ (rows M x) z ↔ z ∈ T₀ := by
  have a := (word.mp i).1
  have b := Parameters.sub (rows_mem m a)
  constructor
  · rintro ⟨y,j,q,h⟩
    obtain ⟨k,e⟩ := (hasRows m j b).mp q
    rw [same m i k e]
    exact (inH m j).mp h
  exact fun h => ⟨x,a,(hasRows m a b).mpr ⟨i,rfl⟩,(inH m a).mpr h⟩

theorem recovered (m : ModelsZF M) (i : x ∈ reals M) :
    Class M (Params {rows M x}) T₀ := by
  have a := Parameters.sub (rows_mem m (word.mp i).1)
  have d : Def M (Params {rows M x}) W₀ :=
    parameter m.omega_mem (.inl (isOrdinal_toZFSet _))
  apply (((Pred.of_code m (recover_code none (some none) (some (some ())))).fix d).fix
    (own a)).change
  exact fun _ _ => recover_iff m i

theorem od_lift (m : ModelsZF M) (i : x ∈ reals M) (k : OD T₀ A) :
    Def M (Params {rows M x}) A := by
  have d := recovered m i
  obtain ⟨a,n,φ,v,u,o,e⟩ := k
  have z := (Definition.relativize Parameters.sub d φ).constants (f := v)
    (fun j => parameter (Parameters.sub (u j)) (.inl (o j)))
  refine ⟨Parameters.sub a,(d.conj z).change ?_⟩
  intro w _
  exact ⟨fun h => (e _ h.1).mp h.2,fun q => ⟨q.symm ▸ a, (e _ (q.symm ▸ a)).mpr q⟩⟩

theorem od_in_family (m : ModelsZF M) (i : x ∈ reals M)
    (h : IsPayoff T₀ W₀ A) (k : OD T₀ A) : A ∈ family M (rows M x) := by
  refine family_iff.mpr ⟨?_,od_lift m i k⟩
  intro z t
  have l := Parameters.trans m _ h.1 t
  exact word.mpr ⟨l,isFunc_iff_play.mpr (h.2 _ t)⟩

def DeterminedOD (M K : Z) :=
  ∀ A, IsPayoff M K A → OD M A → WinnerIn M K A

def Reflects (M x : Z) :=
  ∀ A ∈ family M (rows M x), IsPayoff (Fixed M x) W₀ A ∧ WinnerIn (Fixed M x) W₀ A

theorem internal (m : ModelsZF M) (i : x ∈ reals M) (h : Reflects M x) :
    DeterminedOD T₀ W₀ :=
  fun _ a k => (h _ (od_in_family m i a k)).2

end
end V3Reflection
