import UniversalDet.GroundCapture
import UniversalDet.CutTransfer

/-! Payoff definitions interpreted within a specified rank of a set
forcing extension. Distinguish the two extra variables, an arbitrary
candidate member and the ordinal of the reflecting rank. -/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Limit.Hierarchy
variable {W V A x : Z} {b : Ord} {α : Type}

def memberOf (φ : Form (Option α)) : Form (Option α) :=
  .ex (.conj (.mem (some none) none)
    (Comparison.Hull.rename (put none (some ∘ some)) φ))

theorem memberOf_iff (φ : Form (Option α)) (v : Env α) (ha : A ∈ W)
    (eq : ∀ a ∈ W, Holds W φ (bindVar a v) ↔ a = A) :
    Holds W (memberOf φ) (bindVar x v) ↔ x ∈ A := by
  have k (a : Z) : Holds W (Comparison.Hull.rename (put none (some ∘ some)) φ)
      (bindVar a (bindVar x v)) ↔ Holds W φ (bindVar a v) := by
    unfold Holds
    rw [Comparison.Hull.sat_rename,compose_put]
    rfl
  constructor
  · rintro ⟨a,h,hx,f⟩
    have e := (eq a h).mp ((k a).mp f)
    exact e ▸ (show x ∈ a from hx)
  · intro h
    exact ⟨A,ha,h,(k A).mpr ((eq A ha).mpr rfl)⟩

def onRank (φ : Form (Option α)) : Form (Two α) :=
  .ex (.conj ((code_value (α := Three α) (some (some none)) none).choose)
    (Limit.relativize none (some ∘ Option.map some) φ))

theorem onRank_iff (m : ModelsZF V) (hb : b.toZFSet ∈ V) (hx : x ∈ V)
    (φ : Form (Option α)) (v : Env α) (hv : InModel V v) :
    Holds V (onRank φ) (bindVar x (bindVar b.toZFSet v)) ↔
    Holds (rankIn V b) φ (bindVar x v) := by
  let w := bindVar x (bindVar b.toZFSet v)
  have hw : InModel V w := (hv.cons hb).cons hx
  have t (r : Z) (hr : r ∈ V) :
      Holds V ((code_value (α := Three α) (some (some none)) none).choose) (bindVar r w)
      ↔ r = rankIn V b :=
    ((code_value (α := Three α) (some (some none)) none).choose_spec V m.trans
      (fun _ => False) _ (hw.cons hr)).trans (value_iff m hb hr)
  have sub : rankIn V b ⊆ V := fun _ h => (rankIn_iff.mp h).1
  have l : Holds V (Limit.relativize none (some ∘ Option.map some) φ)
      (bindVar (rankIn V b) w) ↔ Holds (rankIn V b) φ (bindVar x v) := by
    have h := Limit.sat_relativize sub φ none (some ∘ Option.map some)
      (bindVar (rankIn V b) w) rfl
    have he : bindVar (rankIn V b) w ∘ (some ∘ Option.map some) = bindVar x v := by
      funext i; cases i <;> rfl
    rwa [he] at h
  have r := m.rank_mem hb
  constructor
  · rintro ⟨a,ha,k,h⟩
    have e := (t a ha).mp k
    subst a
    exact l.mp h
  · intro h
    exact ⟨_,r,(t _ r).mpr rfl,l.mpr h⟩

theorem tuple_mem (m : ModelsZF W) {n : ℕ} {v : Fin n → Z} (hv : InModel W v) :
    ZFSet.range v ∈ W := by
  apply finite_mem m
  · exact ⟨List.ofFn v,fun x => by simp [mem_range,List.mem_ofFn]⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := mem_range.mp hx
    exact hv i

end
end UniversalDet.Forcing
