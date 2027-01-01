import ExteriorHigh.GamePlan
namespace UniversalDet.ExteriorHigh.Flow
noncomputable section
open Foundations ZFSet Search.Code Search.Code.Small Iteration Order Preserve
open Foundations.Tower Foundations.Stretch Companion Successor Forcing
open Foundations.Program Foundations.Auxiliary Foundations.Band
open Foundations.Race (AtNode Deck Ready Frame Bid Stream Can Landing Landed Answer Answered Past Stored
  State Linked Request Motion FromParent Route Round init Upper Scale Logged Listed Interlace Low)
variable {M P X Y Z' C Q R S T E K U V G F A B I J L H D a w : Z}
variable {α β κ δ η ζ : Ord} {ι : Type} {n : ℕ}
variable {j ρ : Z → Z}

variable {p q v z i k j' t f y x o u b c : Z}
open Descriptive

variable {x : Play (Letter K)} {r : Play (Letter X)}

def Extract : Forcing.Binary (Fin 2) := fun _ v i a =>
  ∃ u ∈ v 0, ∃ w ∈ v 0, Entry (v 0) (v 1) i u w a

theorem reported_mem (d : ModelsZF E) (hk : K ∈ E) (hx : X ∈ E)
    (i : playZ x ∈ E) (h : Reports x r) : playZ r ∈ E := by
  have a := right_mem d hk x i
  have e : Forcing.Definable Extract := by
    intro β v p q;unfold Extract Entry Auxiliary.Record;firstOrder
  have eq : playZ r = Tower.relation Extract E ![K,playZ (right x)] omegaZ X := by
    ext z
    constructor
    · intro s
      obtain ⟨n,rfl⟩ := mem_range.mp s
      obtain ⟨v,hv,w,hw,b⟩ := h n
      exact relation_iff.mpr ⟨natZ_in_omega n,(r n).property,v,hv,w,hw,_,(right x n).property,
        (at_nat _ _).mpr rfl,b⟩
    intro s
    obtain ⟨_,hi,_,_,rfl,_,_,_,_,_,_,y,b⟩ := (mem_sep.mp s).2
    obtain ⟨i,rfl⟩ := omegaZ_cases hi
    obtain rfl := (at_nat (right x) _).mp y
    obtain ⟨_,_,_,_,c⟩ := h i
    exact (at_nat r _).mpr (record_unique c b)
  rw [eq]
  exact relation_mem d e (by intro i;fin_cases i;exact hk;exact a) d.omega_mem hx

theorem valid (d : Game M K X U F) (m : ModelsZF M) (hk : K ∈ M)
    (b : ∀ i, Chose (guarded M K X U a) x i) (g : ∀ i, Good K X x i) :
    ∃ r : Play (Letter X), ∃ w : Play (Letter K), Reports x r ∧
      Valid d r (state m hk x) (left x) w := by
  have choose' (i : ℕ) : ∃ w : Letter K, ∃ z : Letter X,
      Response K (left x i).val w.val ∧ Auxiliary.Record K (left x i).val w.val z.val (right x i).val := by
    obtain ⟨w,j,f,z,k,e⟩ := g i
    exact ⟨⟨_,j⟩,⟨_,k⟩,f,e⟩
  choose w r j e using choose'
  have eq : right x = fun i => note d (left x i) (w i) (r i) :=
    funext fun i => Subtype.ext ((record_iff d.cut (w i).property (d.sub (r i).property)).mp (e i))
  refine ⟨r,w,fun i => ⟨_,(left x i).property,_,(w i).property,e i⟩,?_,
    fun i => ((guarded_iff m hk).mp (b i)).1,j⟩
  intro n
  change posZ (prefixAt (right x) n) = _
  rw [eq];rfl

theorem limited (m : ModelsZFC M) (unb : UnboundedSupercompacts M)
    (sc : SupercompactIn M δ) {t : tree (Letter X × Letter Y)}
    (y : Y ∈ M) (i : treeZ t ∈ M)
    (d : Game M (rankIn M δ) X (upper M (rankIn M δ) (nodes t) (edgesOf M t) root) F)
    {x : Play (Letter (rankIn M δ))}
    {w : Play (Letter (rankIn M δ))} (v : Valid d r (state m.1 d.large x) (left x) w)
    (h : ∀ n, Guard omegaZ (rankIn M δ) a (left x n).val)
    (fair : Function.Injective (left x) → Machine.Fair M (guarded M (rankIn M δ) X
      (upper M (rankIn M δ) (nodes t) (edgesOf M t) root) a) (state m.1 d.large x) (left x)) :
    ¬ Projects t (Tracks E _) r := by
  rintro ⟨z,_,b⟩
  obtain ⟨_,s⟩ := tree_system m.1 d.large d.cut d.visible y i
  have p := path m.1 d.visible y i d.sub b
  have j := guard_run v h
  conv at j => arg 6; rw [← history_zero r z]
  exact no_path m unb sc s p j (fair (fun _ _ e => j.injective (congrArg Subtype.val e))) rfl rfl

end
end UniversalDet.ExteriorHigh.Flow
