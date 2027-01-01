import Foundations.DefinitionTree

/-! Truth of the six table operations in the language with one
predicate. Variable positions refer to columns of the table. -/
namespace UniversalDet.Foundations.Construct
noncomputable section
open ZFSet OrdinalDefinition Search.Code Simulation
variable {M X F A B C p : Z} {ι : Type} {n : ℕ} {f : ι → ℕ} {φ ψ : Form ι}

def Truth (M X F : Z) (φ : Form ι) (f : ι → ℕ) (n : ℕ) (A : Z) :=
  (∀ p ∈ A, IsFunc (natZ n) X p) ∧
  ∀ p ∈ M, IsFunc (natZ n) X p → ∀ v, Fits f v p → (p ∈ A ↔ φ.sat X (· ∈ F) v)

theorem meaning (m : ModelsZF M) (ha : A ∈ M) {R : Z → Prop}
    (r : Table M (natZ n) X A R)
    (ev : ∀ p ∈ M, IsFunc (natZ n) X p → ∀ v, Fits f v p → (R p ↔ φ.sat X (· ∈ F) v)) :
    Truth M X F φ f n A :=
  ⟨fun _ h => ((r _ (m.trans _ ha h)).mp h).1,
    fun _ hp u _ k => (r _ hp).trans ((and_iff_right u).trans (ev _ hp u _ k))⟩

theorem tag_truth (m : ModelsZF M) (ha : A ∈ M) (i : ι)
    (r : tag M (natZ n) X (natZ (f i)) F A) : Truth M X F (.pred i) f n A := by
  apply meaning m ha r
  intro p _ u v k
  constructor
  · rintro ⟨a,_,e,h⟩
    have eq := (isFunc_iff.mp u).2.1 (k i) e
    change v i ∈ F
    rwa [eq]
  exact fun h => ⟨_,(pair_mem_prod.mp (u.1 (k i))).2,k i,h⟩

theorem negation (m : ModelsZF M) (ha : A ∈ M)
    (e : Truth M X F φ f n B) (r : negOp M (natZ n) X B B A) :
    Truth M X F (.neg φ) f n A :=
  meaning m ha r fun _ hp u _ k => not_congr (e.2 _ hp u _ k)

theorem conjunction (m : ModelsZF M) (ha : A ∈ M)
    (e : Truth M X F φ f n B) (g : Truth M X F ψ f n C)
    (r : bothOp M (natZ n) X B C A) : Truth M X F (.conj φ ψ) f n A :=
  meaning m ha r fun _ hp u _ k => and_congr (e.2 _ hp u _ k) (g.2 _ hp u _ k)

theorem binder (m : ModelsZF M) (hx : X ∈ M) (ha : A ∈ M)
    (hb : B ∈ M) {χ : Form (Option ι)}
    (e : Truth M X F χ (fun i => Option.elim i n f) (n+1) B)
    (r : someOp M (natZ n) X B B A) : Truth M X F (.ex χ) f n A := by
  apply meaning m ha r
  intro p hp u v k
  constructor
  · rintro ⟨q,hq,s⟩
    have z := e.1 _ hq
    obtain ⟨a,h,g⟩ := (isFunc_iff.mp z).2.2 _ (natZ_lt.mpr (Nat.lt_succ_self n))
    have fit : Fits (fun i => Option.elim i n f) (bindVar a v) q := by
      rintro (_|i)
      · exact g
      exact s _ (k i)
    exact ⟨a,h,(e.2 _ (m.trans _ hb hq) z _ fit).mp hq⟩
  rintro ⟨a,h,w⟩
  have fit : Fits (fun i => Option.elim i n f) (bindVar a v) (insert (pair (natZ n) a) p) := by
    rintro (_|i)
    · exact mem_insert _ _
    exact mem_insert_of_mem _ (k i)
  have j := m.adjoin (m.ordered (natZ_mem m n) (m.trans _ hx h)) hp
  exact ⟨_,(e.2 _ j (extend u h) _ fit).mpr w,fun _ z => mem_insert_of_mem _ z⟩

theorem table {R : Simulation.Rule} (m : ModelsZF M) (hx : X ∈ M)
    (code : RuleCode R) (hb : B ∈ M) (hc : C ∈ M) (n : ℕ) :
    ∃ A ∈ M, op R M (natZ n) X B C A := by
  have hs : Space M X ∈ M := m.power _ (m.product m.omega_mem hx)
  exact table_in m m.trans ⟨hx,m.omega_mem,hs,m.power _ hs⟩ (fun _ h => h) code hb hc n

end
end UniversalDet.Foundations.Construct
