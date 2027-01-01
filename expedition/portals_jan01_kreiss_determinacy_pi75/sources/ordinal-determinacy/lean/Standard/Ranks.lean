import Standard.Transfer

namespace UniversalDet.Standard
noncomputable section
open ZFSet Limit Order
variable {α : Type} {U V : Z} {S T : Z → Prop} {j : Z → Z} {i η ζ : Ord}

/-- Membership and a predicate restricted to an actual domain. -/
def actual (U : Z) (S : Z → Prop) : Model :=
  ⟨U,(prod U U).sep fun z => ∃ x ∈ U, ∃ y ∈ U, z = pair x y ∧ x ∈ y, U.sep S⟩

theorem actual_valid (h : U.Nonempty) : (actual U S).Valid := by
  simp only [Model.Valid,actual]
  exact ⟨h,sep_subset,sep_subset⟩

theorem actual_truth (p : Form α) {v : α → Z} (hv : InModel U v) :
    (actual U S).truth p v ↔ p.sat U S v := by
  induction p with
  | eq => exact Iff.rfl
  | mem i k =>
    simp only [actual,Model.truth,Form.sat,mem_sep]
    constructor
    · rintro ⟨_,x,_,y,_,h,r⟩
      obtain ⟨rfl,rfl⟩ := pair_inj.mp h
      exact r
    intro h
    exact ⟨pair_mem_prod.mpr ⟨hv i,hv k⟩,_,hv i,_,hv k,rfl,h⟩
  | pred i => exact mem_sep.trans (and_iff_right (hv i))
  | neg p h => exact not_congr (h hv)
  | conj p q h k => exact and_congr (h hv) (k hv)
  | ex p h =>
    rw [Model.truth,Form.sat]
    exact exists_congr fun x => and_congr_right fun a => h (in_bind a hv)

theorem actual_embedding :
    Embeds (actual U S) (actual V S) j ↔ Elementary S U V j := by
  constructor
  · intro h
    exact ⟨h.1,fun n p v hv => (actual_truth p hv).symm.trans
      ((h.2.2 n p v hv).trans (actual_truth p (fun i => h.1 _ (hv i))))⟩
  intro e
  exact ⟨e.1,fun _ a _ b => reflect_eq e a b,fun n p v hv =>
    (actual_truth p hv).trans ((e.2 n p v hv).trans
        (actual_truth p (fun i => e.maps (hv i))).symm)⟩

def erase : {α : Type} → Form α → Form α
  | _, .eq i k => .eq i k
  | _, .mem i k => .mem i k
  | _, .pred i => .neg (.eq i i)
  | _, .neg p => .neg (erase p)
  | _, .conj p q => .conj (erase p) (erase q)
  | _, .ex p => .ex (erase p)

theorem erase_sat (p : Form α) (v : α → Z) :
    (erase p).sat U S v ↔ p.sat U (fun _ => False) v := by
  induction p with
  | eq => exact Iff.rfl
  | mem => exact Iff.rfl
  | pred => simp [erase,Form.sat]
  | neg p h => exact not_congr (h v)
  | conj p q h k => exact and_congr (h v) (k v)
  | ex p h => exact exists_congr fun x => and_congr_right fun _ => h (bindVar x v)

theorem pure_map (e : Embeds (actual U S) (actual V T) j) :
    Elementary (fun _ => False) U V j := by
  refine ⟨e.1,?_⟩
  intro n p v hv
  have ht : InModel V (j ∘ v) := fun i => e.1 _ (hv i)
  exact ((actual_truth (erase p) hv).trans (erase_sat p v)).symm.trans
    ((e.2.2 n (erase p) v hv).trans ((actual_truth (erase p) ht).trans (erase_sat p _)))

theorem unary_map (e : Embeds (actual U S) (actual V T) j)
    {x : Z} (a : x ∈ U) : S x ↔ T (j x) :=
  (actual_truth (.pred (0 : Fin 1)) (v := fun _ => x) (fun _ => a)).symm.trans
    ((e.2.2 1 (.pred 0) (fun _ => x) (fun _ => a)).trans
      (actual_truth (.pred 0) (fun _ => e.1 _ a)))

theorem full_pair (l : IsSuccLimit η) {x y : Z} (a : x ∈ vonNeumann η)
    (b : y ∈ vonNeumann η) : pair x y ∈ vonNeumann η := by
  apply mem_vonNeumann.mpr
  unfold pair
  rw [rank_pair,rank_pair,rank_singleton]
  exact max_lt (l.succ_lt (l.succ_lt (mem_vonNeumann.mp a)))
    (l.succ_lt (max_lt (l.succ_lt (mem_vonNeumann.mp a)) (l.succ_lt (mem_vonNeumann.mp b))))

end
end UniversalDet.Standard
