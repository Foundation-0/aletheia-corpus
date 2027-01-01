import Foundations.SectionGraph

/-! Reading the internal chain yields an internal witness play.
The artificial root cannot create a branch in an empty tree. -/
namespace UniversalDet.Foundations.Section
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Descriptive
variable {M I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}

variable {D' : tree (Letter X × Letter Y)} {x : Play (Letter X)} {y : Play (Letter Y)}
  {t : ℕ → Z}

theorem read (m : ModelsZF M) (a : X ∈ M) (b : Y ∈ M) (d : treeZ D' ∈ M)
    (s : t 0 = root) (u : ∀ n, t n ∈ nodes D')
    (e : ∀ n, Edge M (edgesOf M D') (t n) (x n).val (t (n+1))) :
    ∃ y : Play (Letter Y), ∀ n, t n = history x y n := by
  have step (n) (l : List (Letter X × Letter Y)) (h : t n = nodeZ l) :
      ∃ v : Letter Y, t (n+1) = nodeZ (l ++ [(x n,v)]) := by
    have g := (edge_iff m a (nodes_mem m d) (u n) (x n).property (u (n+1))).mp (e n)
    rw [h] at g
    exact (child_iff m a b l (x n)).mp g
  have one (n) : ∃ l : List (Letter X × Letter Y), t n = nodeZ l := by
    induction n with
    | zero => exact ⟨[],s.trans emptyNode.symm⟩
    | succ n ih =>
      obtain ⟨l,h⟩ := ih
      obtain ⟨v,g⟩ := step n l h
      exact ⟨_,g⟩
  choose l h using one
  choose y k using (fun n => step n (l n) (h n))
  refine ⟨y,?_⟩
  intro n
  induction n with
  | zero => exact s.trans (history_zero _ _).symm
  | succ n ih =>
    have p := nodeZ_inj ((h n).symm.trans ih)
    unfold history
    rw [Search.prefix_succ,← p]
    exact k n

theorem branch (u : ∀ n, history x y n ∈ nodes D') : Branch D' x y := by
  intro n
  have a := u (n+1)
  rw [nodes,history,Search.prefix_succ,mem_insert_iff] at a
  rcases a with h|h
  · have e := nodeZ_inj h
    simp at e
  exact Tree.mem_of_append ((mem_treeZ _ _).mp h)

def lookup : Forcing.Binary (Fin 2) := fun M v i y =>
  ∃ j ∈ v 0, Succ i j ∧ ∃ r ∈ M, pair j r ∈ v 1 ∧ ∃ t ∈ M, r = pair j t ∧
    ∃ p ∈ M, ∃ q ∈ M, t = pair p q ∧ pair i y ∈ q

theorem lookup_code : Forcing.Definable Section.lookup := by
  intro β i p q
  unfold Section.lookup Succ
  firstOrder

theorem witness (m : ModelsZF M) (b : Y ∈ M) {g : Play (Letter B)}
    (u : playZ g ∈ M) (k : ∀ n, (g n).val = pair (natZ n) (history x y n)) : playZ y ∈ M := by
  have v (n : ℕ) : (g (n+1)).val = pair (natZ (n+1))
      (pair (posZ (prefixAt x (n+1))) (posZ (prefixAt y (n+1)))) := by
    rw [k,history,nodeZ]
    simp only [prefixAt,List.map_ofFn,Function.comp_def]
  have atP (n : ℕ) (z : Z) :
      pair (natZ n) z ∈ posZ (prefixAt y (n+1)) ↔ (y n).val = z := by
    rw [posZ_iff]
    simp only [exists_prop,prefixAt,List.getElem_ofFn]
    simp [eq_comm]
  have eq : playZ y = Tower.relation Section.lookup M ![omegaZ,playZ g] omegaZ Y := by
    ext p
    constructor
    · intro h
      obtain ⟨n,rfl⟩ := mem_range.mp h
      have e := (at_nat g (n+1)).mpr rfl
      have r := snd_in m.trans (m.trans _ u e)
      have t := snd_in m.trans (v n ▸ r)
      exact relation_iff.mpr ⟨natZ_in_omega n,(y n).property,_,natZ_in_omega (n+1),
        (succ_iff _ _).mpr rfl,_,r,e,_,t,v n,_,fst_in m.trans t,_,snd_in m.trans t,
        rfl,(atP n _).mpr rfl⟩
    intro h
    obtain ⟨i,hi,z,_,rfl,j,_,s,_,_,e,_,_,l,_,_,_,_,rfl,a⟩ := (mem_sep.mp h).2
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    obtain rfl := (succ_iff _ _).mp s
    have w := pair_inj.mp ((v n).symm.trans (((at_nat g _).mp e).trans l))
    obtain ⟨rfl,rfl⟩ := pair_inj.mp w.2
    exact (at_nat y n).mpr ((atP n _).mp a)
  rw [eq]
  exact relation_mem m lookup_code (by intro i; fin_cases i; exact m.omega_mem; exact u) m.omega_mem b

end
end UniversalDet.Foundations.Section
