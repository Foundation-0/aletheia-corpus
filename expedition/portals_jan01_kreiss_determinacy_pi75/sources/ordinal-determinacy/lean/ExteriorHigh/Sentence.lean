import ExteriorHigh.Path
namespace UniversalDet.ExteriorHigh
noncomputable section
open ZFSet Search.Code Search.Code.Small Foundations Limit
variable {M W X A Y U V T H P R g : Z} {π : Z → Z}

open Descriptive Forcing Iteration

set_option maxHeartbeats 2000000 in
theorem covers_code : Expressible (fun M (v : Fin 6 → Z) =>
    Covers M (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) := by
  unfold Covers Path Node
  firstOrder

def sentence : Form (Fin 6) := covers_code.choose

theorem sat (m : ModelsZF M) (v : Fin 6 → Z) (hv : InModel M v) :
    Holds M sentence v ↔ Covers M (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) :=
  covers_code.choose_spec M m.trans _ v hv

def Exhibit (M P R p O X U V T H : Z) :=
  ∃ o ∈ M, Trace Collects M p O o ∧
  ∃ x ∈ M, Trace Collects M p X x ∧
  ∃ u ∈ M, Trace Collects M p U u ∧
  ∃ v ∈ M, Trace Collects M p V v ∧
  ∃ t ∈ M, Trace Collects M p T t ∧
  ∃ h ∈ M, Trace Collects M p H h ∧
    forces M P R p sentence ![o,x,u,v,t,h]

theorem exhibit_iff (m : ModelsZF M) {p O : Z} (hp : p ∈ M) (ho : O ∈ M)
    (hx : X ∈ M) (hu : U ∈ M) (hv : V ∈ M) (ht : T ∈ M) (hh : H ∈ M) :
    Exhibit M P R p O X U V T H ↔
      forces M P R p sentence (check p ∘ ![O,X,U,V,T,H]) := by
  have eq : check p ∘ ![O,X,U,V,T,H] =
    ![check p O,check p X,check p U,check p V,check p T,check p H] := by
    funext i; fin_cases i <;> rfl
  rw [eq]
  constructor
  · rintro ⟨o,a,ao,x,b,bx,u,c,cu,v,d,dv,t,e,et,h,f,fh,k⟩
    rwa [(check_iff m hp ho a).mp ao,(check_iff m hp hx b).mp bx,(check_iff m hp hu c).mp cu,
        (check_iff m hp hv d).mp dv,(check_iff m hp ht e).mp et,(check_iff m hp hh f).mp fh] at k
  intro k
  exact ⟨_,check_mem m hp ho,(check_iff m hp ho (check_mem m hp ho)).mpr rfl,
    _,check_mem m hp hx,(check_iff m hp hx (check_mem m hp hx)).mpr rfl,
    _,check_mem m hp hu,(check_iff m hp hu (check_mem m hp hu)).mpr rfl,
    _,check_mem m hp hv,(check_iff m hp hv (check_mem m hp hv)).mpr rfl,
    _,check_mem m hp ht,(check_iff m hp ht (check_mem m hp ht)).mpr rfl,
    _,check_mem m hp hh,(check_iff m hp hh (check_mem m hp hh)).mpr rfl,k⟩

theorem exhibit_code {α : Type} (P R p O X U V T H : α) :
    Expressible (fun M v => Exhibit M (v P) (v R) (v p) (v O) (v X) (v U) (v V) (v T) (v H)) := by
  unfold Exhibit
  iterate 6
    apply Expressible.bound
    apply Expressible.conj
    · apply trace_code collects_code
  let lift := fun i : α => some (some (some (some (some (some i)))))
  let f : Fin 6 → Option (Option (Option (Option (Option (Option α))))) :=
    ![some (some (some (some (some none)))),some (some (some (some none))),
       some (some (some none)),some (some none),some none,none]
  have k := forces_code sentence (lift P) (lift R) (lift p) f
  have eq (v : Option (Option (Option (Option (Option (Option α))))) → Z) :
      v ∘ f = ![v (f 0),v (f 1),v (f 2),v (f 3),v (f 4),v (f 5)] := by
    funext i; fin_cases i <;> rfl
  simp only [eq] at k
  exact k

end
end UniversalDet.ExteriorHigh
