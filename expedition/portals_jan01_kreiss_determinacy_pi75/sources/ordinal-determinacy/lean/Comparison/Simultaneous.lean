import Comparison.Generator
import Comparison.Indexing

/-! A uniform bound on possible structures comes from Collection.
Name the relation of all enumerations of all suitable parameter sets.
The hull answers only the requests that it actually encounters. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing
variable {R K W E : Z}

def Certificate (D w X A p : Z) := ∃ Y ∈ D, ∃ K ∈ D, p = pair Y K ∧ Generates D w X A Y K

theorem certificate_code : Definable (α := Fin 2) (fun D v A p => Certificate D (v 0) (v 1) A p) := by
  intro β g x y
  unfold Certificate Generates BaseTrans SmallSet Closed Answers Adjoins Slice
  firstOrder

theorem bounds (m : ModelsZF D) (hx : X ∈ D) :
    ∃ B ∈ D, B.IsTransitive ∧ ∀ A ∈ quasi D X,
      ∃ Y ∈ B, ∃ K ∈ B, Generates D omegaZ X A Y K := by
  have w : InModel D ![omegaZ,X] := by intro i; fin_cases i; exact m.omega_mem; exact hx
  obtain ⟨C,hc,t⟩ := collection (T := fun D (v : Fin 2 → Z) A p =>
    Certificate D (v 0) (v 1) A p) m (quasi_mem m hx) (@certificate_code) w
  obtain ⟨B,hb,tr,bc,_⟩ := m.bound hc hx
  refine ⟨B,hb,tr,?_⟩
  intro A ha
  obtain ⟨Y,hy,K,hk,k⟩ := (mem_sep.mp ha).2
  obtain ⟨p,hp,a,_,b,_,rfl,e⟩ := t A ha ⟨_,m.ordered hy hk,Y,hy,K,hk,rfl,k⟩
  exact ⟨a,fst_in tr (tr _ bc hp),b,snd_in tr (tr _ bc hp),e⟩

def Supplies (D w X B A f : Z) :=
  ∃ Y ∈ B, ∃ K ∈ B, Generates D w X A Y K ∧ ReadsList w Y f K

def options (D X B : Z) := filterPairs (prod (quasi D X) (powers D (prod omegaZ B)))
    (Supplies D omegaZ X B)

theorem options_mem (m : ModelsZF D) (hx : X ∈ D) (hb : B ∈ D) : options D X B ∈ D := by
  let j := fun i : Fin 3 => some (some (some i))
  have p : Expressible (fun V (v : Option (Option (Option (Fin 3))) → Z) =>
    Supplies V (v (j 0)) (v (j 1)) (v (j 2)) (v (some none)) (v none)) := by
    unfold Supplies Generates BaseTrans SmallSet Closed Answers Adjoins Slice ReadsList ListsAll
    firstOrder
  obtain ⟨φ,k⟩ := p
  have env : InModel D ![omegaZ,X,B] := by
    intro i; fin_cases i; exact m.omega_mem; exact hx; exact hb
  have t := m.product (quasi_mem m hx) (m.power _ (m.product m.omega_mem hb))
  apply m.filter t _ _ env φ
  intro x a y b z c
  exact k D m.trans _ _ (((env.cons (m.trans _ t c)).cons a).cons b)

theorem supply (m : ModelsZF D) (hb : B ∈ D) (tr : B.IsTransitive)
    (ha : A ∈ quasi D X) (ok : ∃ Y ∈ B, ∃ K ∈ B, Generates D omegaZ X A Y K) :
    ∃ f, pair A f ∈ options D X B := by
  obtain ⟨Y,hy,K,hk,g⟩ := ok
  have small : K ∈ CountableIn D Y := small_iff.mpr ⟨m.trans _ hb hk,g.2.2.1⟩
  obtain ⟨f,hf,l⟩ := list_exists m small
  obtain ⟨hd,sub⟩ := mem_powers.mp hf
  refine ⟨f,pair_filterPairs.mpr
    ⟨pair_mem_prod.mpr ⟨ha,mem_powers.mpr ⟨hd,?_⟩⟩,_,hy,_,hk,g,l⟩⟩
  intro z hz
  obtain ⟨i,hi,x,hx,rfl⟩ := mem_prod.mp (sub hz)
  exact pair_mem_prod.mpr ⟨hi,tr _ hy hx⟩

theorem unpack (m : ModelsZF D) (hb : B ∈ D) (tr : W.IsTransitive)
    (bw : B ∈ W) (hh : H ∈ CountableIn D W) (closed : Closed W H)
    (nat : omegaZ ⊆ H) (hf : f ∈ H) (e : pair A f ∈ options D X B) :
    H ∩ X ∈ A := by
  obtain ⟨_,Y,hy,K,_,g,l⟩ := pair_filterPairs.mp e
  have small := trace_small m (m.trans _ hb hy) hh
  have ct : Y.IsTransitive := fun _ t _ u => g.1 _ t _ u
  have inside : K ⊆ H ∩ Y := by
    intro x hx
    obtain ⟨i,hi,p⟩ := l.1.2 x hx
    exact mem_inter.mpr ⟨closed.value tr (countable_parts hh).2 hf (nat hi) l.unique p,
      g.2.2.1.1 _ hx⟩
  obtain ⟨s,hs,k⟩ := g.2.2.2 _ (countable_parts small).1 (small_iff.mp small).2
    (fun _ h => inside h) (closed.restrict ct (tr _ (tr _ bw hy)))
  rw [slice_iff.mp k,trace_restrict (show X ⊆ Y from fun _ h => g.2.1 _ h)] at hs
  exact hs

theorem simultaneous (m : ModelsZF D) (hx : X ∈ D) (he : E ∈ D) :
    ∃ W ∈ D, W.IsTransitive ∧ X ⊆ W ∧ E ∈ W ∧ ∃ K ∈ CountableIn D W,
      ∀ H ∈ CountableIn D W, K ⊆ H → Closed W H → ∀ A ∈ H, A ∈ quasi D X → H ∩ X ∈ A := by
  obtain ⟨B,hb,t,all⟩ := bounds m hx
  have hr := options_mem m hx hb
  obtain ⟨W,hw,tr,p,q⟩ := m.bound (m.pair _ hb _ hr) (m.pair _ he _ (m.pair _ hx _ m.omega_mem))
  have bw := tr _ p (mem_pair.mpr (.inl rfl))
  have rw' := tr _ p (mem_pair.mpr (.inr rfl))
  have xw := tr _ (tr _ q (mem_pair.mpr (.inr rfl))) (mem_pair.mpr (.inl rfl))
  have ow := tr _ (tr _ q (mem_pair.mpr (.inr rfl))) (mem_pair.mpr (.inr rfl))
  refine ⟨W,hw,tr,tr _ xw,tr _ q (mem_pair.mpr (.inl rfl)),_,
    adjoin_countable m hw (omega_small m (tr _ ow)) rw',?_⟩
  intro H hh inc closed A ha hA
  obtain ⟨f,e⟩ := supply m hb t hA (all _ hA)
  obtain ⟨g,hg,k⟩ := closed.request tr (countable_parts hh).2 (inc (mem_insert _ _)) ha e
  exact unpack m hb tr bw hh closed (fun _ h => inc (mem_insert_of_mem _ h)) hg k

end
end UniversalDet.TA
