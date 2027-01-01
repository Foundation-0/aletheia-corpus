import UniversalDet.IterationPlanDC
import UniversalDet.IterationNoLists
import UniversalDet.ForcingZF

/-! Record all positive decisions for the next letter of a history.
The previous history is checked as a ground graph of pairs. An ordinary
name for its valuation table interprets the individual letters. -/
namespace UniversalDet.Iteration.History
open ZFSet Forcing Search.Code
noncomputable section
variable {M P R G I A X L K h t i f x p q : Z}

def Answers (W i f K X L x : Z) : Prop :=
  x ∈ X ∧ ∃ u ∈ W, IsFunc i X u ∧ pair u x ∈ L ∧
    ∀ j ∈ i, ∀ e ∈ W, pair j e ∈ f → ∀ p ∈ W, ∀ a ∈ W, e = pair p a →
      ∀ y ∈ W, pair a y ∈ K → pair j y ∈ u

theorem answers_code : Expressible (fun W (v : Fin 6 → Z) =>
    Answers W (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) := by
  unfold Answers
  firstOrder

def args (t i f K X L x : Z) : Fin 6 → Z := ![check t i,check t f,K,X,L,x]

def Allows (M P R t i f K X L p x : Z) :=
  ∃ a ∈ M, ∃ b ∈ M, Trace Collects M t i a ∧ Trace Collects M t f b ∧
    forces M P R p answers_code.choose ![a,b,K,X,L,x]

theorem allows_code {α : Type} (p r t i f k x l s y : α) :
    Expressible (fun W v => Allows W (v p) (v r) (v t) (v i) (v f)
      (v k) (v x) (v l) (v s) (v y)) := by
  unfold Allows
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.conj
  · apply trace_code collects_code
  apply Expressible.conj
  · apply trace_code collects_code
  let j := fun n : α => some (some n)
  have h := forces_code answers_code.choose (j p) (j r) (j s)
    ![some none,none,j k,j x,j l,j y]
  have eq (v : Option (Option α) → Z) :
      v ∘ ![some none,none,j k,j x,j l,j y] =
        ![v (some none),v none,v (j k),v (j x),v (j l),v (j y)] := by
    funext z
    fin_cases z <;> rfl
  simp only [eq] at h
  exact h

theorem allows_iff (m : ModelsZF M) (ht : t ∈ M) (hi : i ∈ M) (hf : f ∈ M) :
    Allows M P R t i f K X L p x ↔ forces M P R p answers_code.choose (args t i f K X L x) := by
  constructor
  · rintro ⟨a,ha,b,hb,e₁,e₂,h⟩
    rw [(check_iff m ht hi ha).mp e₁,(check_iff m ht hf hb).mp e₂] at h
    exact h
  · intro h
    have ha := check_mem m ht hi
    have hb := check_mem m ht hf
    exact ⟨_,ha,_,hb,(check_iff m ht hi ha).mpr rfl,(check_iff m ht hf hb).mpr rfl,h⟩

def table (M P R I A t K X L : Z) :=
  filterPairs (prod (histories M I (prod P A)) (prod P A)) fun f y =>
    ∃ i ∈ I, IsFunc i (prod P A) f ∧ ∃ p ∈ P, ∃ x ∈ A, y = pair p x ∧
      Allows M P R t i f K X L p x

theorem table_mem (b : Base M P R) (hi : I ∈ M) (ha : A ∈ M)
    (ht : t ∈ M) (hk : K ∈ M) (hx : X ∈ M) (hl : L ∈ M) : table M P R I A t K X L ∈ M := by
  have hp := b.model.product b.order.conditions ha
  let v := ![P,R,I,A,prod P A,t,K,X,L]
  have hv : InModel M v := by
    intro j
    fin_cases j
    · exact b.order.conditions
    · exact b.order.order
    · exact hi
    · exact ha
    · exact hp
    · exact ht
    · exact hk
    · exact hx
    · exact hl
  let k := fun i : Fin 9 => some (some (some i))
  have e : Expressible (fun W (u : Option (Option (Option (Fin 9))) → Z) =>
      ∃ j ∈ u (k 2), IsFunc j (u (k 4)) (u (some none)) ∧
        ∃ r ∈ u (k 0), ∃ x ∈ u (k 3), u none = pair r x ∧
          Allows W (u (k 0)) (u (k 1)) (u (k 5)) j (u (some none)) (u (k 6))
            (u (k 7)) (u (k 8)) r x) := by
    apply Expressible.bounded
    apply Expressible.conj
    · firstOrder
    apply Expressible.bounded
    apply Expressible.bounded
    apply Expressible.conj
    · apply Expressible.ordered
    · apply allows_code
  obtain ⟨φ,hφ⟩ := e
  have bound := b.model.product (histories_mem b.model hi hp) hp
  apply b.model.filter bound _ v hv φ
  intro f hf y hy z hz
  apply hφ M b.model.trans _ (bindVar y (bindVar f (bindVar z v)))
  rintro (_|_|_|j)
  · exact hy
  · exact hf
  · exact b.model.trans _ bound hz
  · exact hv j

theorem table_iff (m : ModelsZF M) (ht : t ∈ M) (hI : I ∈ M)
    (tr : I.IsTransitive) (hi : i ∈ I) (hf : f ∈ M) (func : IsFunc i (prod P A) f)
    (hp : p ∈ P) (hx : x ∈ A) :
    pair f (pair p x) ∈ table M P R I A t K X L ↔
      forces M P R p answers_code.choose (args t i f K X L x) := by
  rw [table,pair_filterPairs,← allows_iff m ht (m.trans _ hI hi) hf]
  constructor
  · rintro ⟨_,j,_,g,_,_,_,_,eq,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    rwa [equal_length g func] at h
  · exact fun h => ⟨pair_mem_prod.mpr ⟨in_histories (tr _ hi) hf func,
      pair_mem_prod.mpr ⟨hp,hx⟩⟩,i,hi,func,p,hp,x,hx,rfl,h⟩

theorem positive (b : Base M P R) (gen : Generic M P R G)
    (ht : t ∈ G) (hi : i ∈ M) (hf : f ∈ M) (hk : K ∈ M)
    (hx : X ∈ M) (hl : L ∈ M) (ha : x ∈ M) :
    (∃ p ∈ G, forces M P R p answers_code.choose (args t i f K X L x)) ↔
      Answers (extension M G) i f (val G K) (val G X) (val G L) (val G x) := by
  have tm := b.point (gen.cond _ ht)
  have hv : InModel M (args t i f K X L x) := by
    intro j
    fin_cases j
    · exact check_mem b.model tm hi
    · exact check_mem b.model tm hf
    · exact hk
    · exact hx
    · exact hl
    · exact ha
  have eq : val G ∘ args t i f K X L x = ![i,f,val G K,val G X,val G L,val G x] := by
    funext j
    fin_cases j
    · exact val_check ht _
    · exact val_check ht _
    all_goals rfl
  have h : InModel (extension M G) (val G ∘ args t i f K X L x) :=
    fun j => (eval_extension M G _).mpr ⟨_,hv j,rfl⟩
  rw [← b.truth gen _ _ hv,eq]
  rw [eq] at h
  exact answers_code.choose_spec _ (b.transitive G) _ _ h

end
end UniversalDet.Iteration.History
