import Foundations.SectionRank

/-! A vertex is a depth and a tree node. Edges advance the depth
and read exactly the indicated letter of the fixed visible play. -/
namespace UniversalDet.Foundations.Section
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Descriptive Search.Code.Foundation
variable {M I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}

def step : Forcing.Binary (Fin 5) := fun M v p q =>
  ∃ i ∈ v 0, ∃ j ∈ v 0, ∃ a ∈ v 1, ∃ b ∈ v 1, ∃ x ∈ v 2,
    p = pair i a ∧ q = pair j b ∧ Succ i j ∧ pair i x ∈ v 3 ∧ Edge M (v 4) a x b

theorem step_code : Forcing.Definable Section.step := by
  intro β f p q
  unfold Section.step Succ Stretch.Edge
  firstOrder

abbrev board (T : Z) := prod omegaZ T

def graph (M T X x E : Z) := Tower.relation Section.step M ![omegaZ,T,X,x,E] (board T) (board T)

theorem graph_mem (m : ModelsZF M) (t : T ∈ M) (a : X ∈ M) (i : x ∈ M) (e : E ∈ M) :
    Section.graph M T X x E ∈ M := by
  have b := m.product m.omega_mem t
  exact relation_mem m step_code (by
    intro n; fin_cases n; exact m.omega_mem; exact t; exact a; exact i; exact e) b b

variable {f : Play (Letter X)}

theorem graph_iff {n : ℕ} :
    pair (pair (natZ n) t) q ∈ Section.graph M T X (playZ f) E ↔
      t ∈ T ∧ ∃ s ∈ T, q = pair (natZ (n+1)) s ∧ Edge M E t (f n).val s := by
  constructor
  · intro l
    obtain ⟨_,_,_,_,_,_,_,a,_,b,_,_,u,rfl,h,k,g⟩ := relation_iff.mp l
    obtain ⟨rfl,rfl⟩ := pair_inj.mp u
    obtain rfl := (at_nat f n).mp k
    exact ⟨a,_,b,by rw [(succ_iff _ _).mp h],g⟩
  rintro ⟨a,_,b,rfl,g⟩
  have u := natZ_in_omega n
  have v := natZ_in_omega (n+1)
  exact relation_iff.mpr ⟨pair_mem_prod.mpr ⟨u,a⟩,pair_mem_prod.mpr ⟨v,b⟩,_,u,_,v,_,a,_,b,
    _,(f n).property,rfl,rfl,(succ_iff _ _).mpr rfl,(at_nat f n).mpr rfl,g⟩

theorem chain {g : Play (Letter (board T))}
    (s : (g 0).val = pair (natZ 0) root)
    (k : ∀ n, pair (g n).val (g (n+1)).val ∈ Section.graph M T X (playZ f) E) :
    ∃ t : ℕ → Z, t 0 = root ∧ (∀ n, t n ∈ T) ∧
      (∀ n, (g n).val = pair (natZ n) (t n)) ∧ ∀ n, Edge M E (t n) (f n).val (t (n+1)) := by
  have u (n : ℕ) : ∃ t ∈ T, (g n).val = pair (natZ n) t := by
    induction n with
    | zero => exact ⟨_,(pair_mem_prod.mp (s ▸ (g 0).property)).2,s⟩
    | succ n ih =>
      obtain ⟨_,_,e⟩ := ih
      have p := k n
      rw [e] at p
      obtain ⟨_,_,i,l,_⟩ := graph_iff.mp p
      exact ⟨_,i,l⟩
  choose t h e using u
  refine ⟨t,(pair_inj.mp ((e 0).symm.trans s)).2,h,e,?_⟩
  intro n
  have p := k n
  rw [e n,e (n+1)] at p
  obtain ⟨_,_,_,r,z⟩ := graph_iff.mp p
  obtain ⟨_,rfl⟩ := pair_inj.mp r
  exact z

end
end UniversalDet.Foundations.Section
