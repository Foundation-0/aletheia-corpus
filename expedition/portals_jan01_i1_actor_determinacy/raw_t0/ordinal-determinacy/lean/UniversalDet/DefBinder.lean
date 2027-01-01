import UniversalDet.DefTables

/-! Read variables at arbitrary finite slots. The existential rule
projects by deleting the freshly adjoined last slot. -/
namespace UniversalDet.OrdinalDefinition
noncomputable section
open ZFSet
variable {W X B C p q x : Z} {n : ℕ} {ι : Type}

theorem extend (h : IsFunc (natZ n) X p) (hx : x ∈ X) :
    IsFunc (natZ (n+1)) X (insert (pair (natZ n) x) p) := by
  have sub : natZ n ⊆ natZ (n+1) := by
    intro z hz
    obtain ⟨i,k,rfl⟩ := natZ_cases hz
    exact natZ_lt.mpr (Nat.lt_succ_of_lt k)
  apply isFunc_iff.mpr
  refine ⟨?_,?_,?_⟩
  · intro z hz
    rcases mem_insert_iff.mp hz with rfl|k
    · exact pair_mem_prod.mpr ⟨natZ_lt.mpr (Nat.lt_succ_self _),hx⟩
    obtain ⟨i,hi,y,hy,rfl⟩ := mem_prod.mp (h.1 k)
    exact pair_mem_prod.mpr ⟨sub hi,hy⟩
  · intro i y z u v
    rcases mem_insert_iff.mp u with a|a <;> rcases mem_insert_iff.mp v with b|b
    · exact (pair_inj.mp (a.trans b.symm)).2
    · obtain ⟨rfl,rfl⟩ := pair_inj.mp a
      exact (mem_irrefl _ (pair_mem_prod.mp (h.1 b)).1).elim
    · obtain ⟨rfl,rfl⟩ := pair_inj.mp b
      exact (mem_irrefl _ (pair_mem_prod.mp (h.1 a)).1).elim
    exact (isFunc_iff.mp h).2.1 a b
  intro i hi
  obtain ⟨r,k,rfl⟩ := natZ_cases hi
  rcases (Nat.le_of_lt_succ k).eq_or_lt with rfl|lt
  · exact ⟨_,hx,mem_insert _ _⟩
  obtain ⟨y,hy,l⟩ := (isFunc_iff.mp h).2.2 _ (natZ_lt.mpr lt)
  exact ⟨_,hy,mem_insert_of_mem _ l⟩

def Fits (f : ι → ℕ) (v : ι → Z) (p : Z) := ∀ i, pair (natZ (f i)) (v i) ∈ p

theorem atom_iff {v : ι → Z} {f : ι → ℕ} (h : IsFunc (natZ n) X p)
    (fit : Fits f v p) (i j : ι) (R : Z → Z → Prop) :
    Match X (natZ (f i)) (natZ (f j)) p R ↔ R (v i) (v j) := by
  have uniq := (isFunc_iff.mp h).2.1
  constructor
  · rintro ⟨u,_,w,_,s,t,e⟩
    rwa [uniq (fit i) s,uniq (fit j) t]
  exact fun e => ⟨_,(pair_mem_prod.mp (h.1 (fit i))).2,_,(pair_mem_prod.mp (h.1 (fit j))).2,
    fit i,fit j,e⟩

def Interprets (W X : Z) (φ : Form ι) (f : ι → ℕ) (n : ℕ) (B : Z) :=
  (∀ p ∈ B, IsFunc (natZ n) X p) ∧
  ∀ p ∈ W, IsFunc (natZ n) X p → ∀ v, Fits f v p → (p ∈ B ↔ Holds X φ v)

theorem interpret (m : ModelsZF W) (hx : Generated W X) (φ : Form ι) (f : ι → ℕ)
    (n : ℕ) (bound : ∀ i, f i < n) : ∃ B, Generated W B ∧ Interprets W X φ f n B := by
  induction φ generalizing n with
  | eq i j =>
    obtain ⟨A,h,t⟩ := atom m hx n (f i) (f j) Eq (.inl rfl)
    refine ⟨A,h,fun _ k => ((t _ (m.trans _ (h.mem m) k)).mp k).1,?_⟩
    exact fun _ hp u _ k => (t _ hp).trans ((and_iff_right u).trans (atom_iff u k i j Eq))
  | mem i j =>
    obtain ⟨A,h,t⟩ := atom m hx n (f i) (f j) (· ∈ ·) (.inr rfl)
    refine ⟨A,h,fun _ k => ((t _ (m.trans _ (h.mem m) k)).mp k).1,?_⟩
    exact fun _ hp u _ k => (t _ hp).trans ((and_iff_right u).trans (atom_iff u k i j (· ∈ ·)))
  | pred i =>
    obtain ⟨A,h,t⟩ := atom m hx n (f i) (f i) (· ∈ ·) (.inr rfl)
    refine ⟨A,h,fun _ k => ((t _ (m.trans _ (h.mem m) k)).mp k).1,?_⟩
    intro p hp u v k
    exact (t _ hp).trans ((and_iff_right u).trans ((atom_iff u k i i (· ∈ ·)).trans
      (iff_false_intro (mem_irrefl _))))
  | neg φ ih =>
    obtain ⟨B,hb,e⟩ := ih f n bound
    obtain ⟨A,h,t⟩ := negative m hx hb n
    refine ⟨A,h,fun _ k => ((t _ (m.trans _ (h.mem m) k)).mp k).1,?_⟩
    exact fun _ hp u v k => (t _ hp).trans ((and_iff_right u).trans (not_congr (e.2 _ hp u v k)))
  | conj φ ψ l r =>
    obtain ⟨B,hb,e⟩ := l f n bound
    obtain ⟨C,hc,g⟩ := r f n bound
    obtain ⟨A,h,t⟩ := both m hx hb hc n
    refine ⟨A,h,fun _ k => ((t _ (m.trans _ (h.mem m) k)).mp k).1,?_⟩
    exact fun _ hp u v k => (t _ hp).trans
      ((and_iff_right u).trans (and_congr (e.2 _ hp u v k) (g.2 _ hp u v k)))
  | ex φ ih =>
    let f' := fun i => Option.elim i n f
    obtain ⟨B,hb,e⟩ := ih f' (n+1) (by
      rintro (_|i)
      · exact Nat.lt_succ_self _
      exact Nat.lt_succ_of_lt (bound i))
    obtain ⟨A,h,t⟩ := project m hx hb n
    refine ⟨A,h,fun _ k => ((t _ (m.trans _ (h.mem m) k)).mp k).1,?_⟩
    intro p hp u v k
    rw [t _ hp,and_iff_right u]
    constructor
    · rintro ⟨q,hq,s⟩
      have z := e.1 _ hq
      obtain ⟨a,ha,g⟩ := (isFunc_iff.mp z).2.2 _ (natZ_lt.mpr (Nat.lt_succ_self n))
      have fit : Fits f' (bindVar a v) q := by
        rintro (_|i)
        · exact g
        exact s _ (k i)
      exact ⟨a,ha,(e.2 _ (m.trans _ (hb.mem m) hq) z _ fit).mp hq⟩
    rintro ⟨a,ha,w⟩
    have hq := m.adjoin (m.ordered (natZ_mem m n) (m.trans _ (hx.mem m) ha)) hp
    have fit : Fits f' (bindVar a v) (insert (pair (natZ n) a) p) := by
      rintro (_|i)
      · exact mem_insert _ _
      exact mem_insert_of_mem _ (k i)
    exact ⟨_,(e.2 _ hq (extend u ha) _ fit).mpr w,fun _ z => mem_insert_of_mem _ z⟩

end
end UniversalDet.OrdinalDefinition
