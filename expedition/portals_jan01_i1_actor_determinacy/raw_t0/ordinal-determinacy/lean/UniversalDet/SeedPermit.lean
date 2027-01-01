import UniversalDet.SeedPrepared
import UniversalDet.LimitDecision
import UniversalDet.LimitHeight

/-! A first-order criterion in the prefix extension. The quantifier
over all generics of the column order is obtained by negating the
existence of a condition forcing a failure. No homogeneity of this
new order enters its definition. -/
namespace UniversalDet.Seed
open ZFSet Iteration Columns Search.Code.Collapse Forcing
noncomputable section
variable {M P R t K x : Z} {γ δ : Ord} {α : Type}

def Omega (x : Z) := Search.Code.Listing.OrdinalTest x ∧ Limit.NoLast x ∧
  ∀ y ∈ x, ¬ Limit.NoLast y

theorem omega_code (i : α) : Expressible (fun _ v => Omega (v i)) := by
  unfold Omega Search.Code.Listing.OrdinalTest Limit.NoLast
  firstOrder

theorem omega_iff : Omega x ↔ x = omegaZ := by
  constructor
  · rintro ⟨o,l,h⟩
    have eq := (Search.Code.Listing.ordinal_iff.mp o).toZFSet_rank_eq
    have lim := (Limit.noLast_iff x.rank).mp (eq.symm ▸ l)
    have ge := Ordinal.omega0_le_of_isSuccLimit lim
    have le : x.rank ≤ Ordinal.omega0 := by
      by_contra! bad
      have e := Ordinal.toZFSet_mem_toZFSet_iff.mpr bad
      rw [eq] at e
      exact h _ e ((Limit.noLast_iff _).mpr Ordinal.isSuccLimit_omega0)
    exact eq.symm.trans (congrArg Ordinal.toZFSet (le_antisymm le ge))
  · rintro rfl
    refine ⟨Search.Code.Listing.ordinal_iff.mpr (isOrdinal_toZFSet _),
      (Limit.noLast_iff _).mpr Ordinal.isSuccLimit_omega0,?_⟩
    intro y hy k
    obtain ⟨a,h,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
    exact h.not_ge (Ordinal.omega0_le_of_isSuccLimit ((Limit.noLast_iff _).mp k))

def levelForm : Form (Fin 2) := (Rows.test_code (0 : Fin 2) 1).choose

def Persists (M P R t ω D : Z) := ¬ topTwo M P R t (.neg levelForm) ω D

theorem persists_iff (b : Base M P R) (ht : IsTop P R t) (cnt : (M : Set Z).Countable)
    (hd : δ.toZFSet ∈ M) :
    Persists M P R t omegaZ δ.toZFSet ↔ ∀ g, Generic M P R g → Rows.Level (extension M g) δ := by
  let v := ![omegaZ,δ.toZFSet]
  have hv : InModel M v := by intro i; fin_cases i; exact b.model.omega_mem; exact hd
  have ht' := b.point ht.1
  have checked : InModel M (check t ∘ v) := fun i => check_mem b.model ht' (hv i)
  have test {g : Z} (u : Generic M P R g) :
      Holds (extension M g) (.neg levelForm) (val g ∘ check t ∘ v) ↔
      ¬ Rows.Level (extension M g) δ := by
    rw [show val g ∘ check t ∘ v = v from funext fun i => val_check (ht.member u) _]
    apply not_congr
    exact ((Rows.test_code (0 : Fin 2) 1).choose_spec _ (b.transitive g) _ v
      (fun i => b.ground u (hv i))).trans (Rows.test_iff (b.zf u) (b.ground u hd))
  rw [Persists,topTwo_iff b.model ht' b.model.omega_mem hd,top]
  constructor
  · intro h g u
    by_contra bad
    obtain ⟨p,hp,k⟩ := (b.truth u (.neg levelForm) _ checked).mp ((test u).mpr bad)
    exact h ⟨p,u.cond _ hp,k⟩
  · rintro h ⟨p,hp,k⟩
    obtain ⟨g,u,hg⟩ := b.through cnt hp
    exact (test u).mp (b.sound u hg (.neg levelForm) _ checked k) (h g u)

def Permit (M K D : Z) := Search.Code.Listing.OrdinalTest D ∧ K ∈ D ∧
  Rows.Initial M D ∧ Rows.Regular M D ∧
    ∃ ω ∈ M, Omega ω ∧ ∃ P ∈ M, Spec M ω K D P ∧
      ∃ R ∈ M, ReverseSpec M P R ∧ ∃ t ∈ M, (∀ z ∈ t, ¬ z = z) ∧ Persists M P R t ω D

theorem permit_code (k d : α) : Expressible (fun M v => Permit M (v k) (v d)) := by
  unfold Permit
  apply Expressible.conj
  · unfold Search.Code.Listing.OrdinalTest; firstOrder
  apply Expressible.conj (Expressible.member _ _)
  apply Expressible.conj (Rows.initial_code _)
  apply Expressible.conj (Rows.regular_code _)
  apply Expressible.bound
  apply Expressible.conj (omega_code _)
  apply Expressible.bound
  apply Expressible.conj
  · apply spec_code
  apply Expressible.bound
  apply Expressible.conj
  · unfold ReverseSpec; firstOrder
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  · apply Expressible.neg
    apply topTwo_code

theorem permit_iff (m : ModelsZF M) (cnt : (M : Set Z).Countable) (hg : γ.toZFSet ∈ M)
    (pos : 0 < γ) (hd : δ.toZFSet ∈ M) :
    Permit M γ.toZFSet δ.toZFSet ↔ γ < δ ∧ CardinalIn M δ ∧ RegularBound M δ ∧
      ∀ g, Generic M (order M γ δ) (reverse (order M γ δ)) g → Rows.Level (extension M g) δ := by
  have b : Ground M γ δ := ⟨m,hg,hd⟩
  rw [Permit,Search.Code.Listing.ordinal_iff,and_iff_right (isOrdinal_toZFSet _),
    Ordinal.toZFSet_mem_toZFSet_iff,Rows.initial_iff hd,Rows.regular_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  have u := persists_iff b.base (b.top pos) cnt hd
  constructor
  · rintro ⟨ω,_,o,P,hp,t,R,hr,k,y,_,e,a⟩
    obtain rfl := omega_iff.mp o
    have ep : P = order M γ δ := by
      ext p
      exact ⟨fun h => (b.spec _ (m.trans _ hp h)).mpr ((t _ (m.trans _ hp h)).mp h),
        fun h => (t _ (m.trans _ b.internal h)).mpr ((b.spec _ (m.trans _ b.internal h)).mp h)⟩
    subst P
    have er : R = reverse (order M γ δ) := by
      ext p
      have h := b.base.order.order
      exact ⟨fun d => (rev_spec M _ _ (m.trans _ hr d)).mpr ((k _ (m.trans _ hr d)).mp d),
        fun d => (k _ (m.trans _ h d)).mpr ((rev_spec M _ _ (m.trans _ h d)).mp d)⟩
    have ey : y = ∅ := ZFSet.ext fun z => ⟨fun h => (e z h rfl).elim,fun h => (notMem_empty z h).elim⟩
    subst R y
    exact u.mp a
  · exact fun h => ⟨_,m.omega_mem,omega_iff.mpr rfl,_,b.internal,b.spec,_,
      b.base.order.order,rev_spec _ _,_,m.empty,fun _ e => (notMem_empty _ e).elim,u.mpr h⟩

end
end UniversalDet.Seed
