import SieveInventory
import TransportGraph

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

variable {α : Type} {P : Z → Prop}
def impossible : Form α := .ex (.neg (.eq none none))
def up (l : List α) : List (Option α) := none :: l.map some
def translate : {α : Type} → Sieve.Form → List α → Form α
  | _, .eq i j, l => match l[i]?, l[j]? with
    | some r, some s => .eq r s
    | _, _ => impossible
  | _, .mem i j, l => match l[i]?, l[j]? with
    | some r, some s => .mem r s
    | _, _ => impossible
  | _, .mark i, l => match l[i]? with
    | some r => .pred r
    | _ => impossible
  | _, .neg p, l => .neg (translate p l)
  | _, .and p q, l => .conj (translate p l) (translate q l)
  | _, .ex p, l => .ex (translate p (up l))

theorem up_map (l : List α) (x : Z) (v : α → Z) :
    (up l).map (bindVar x v) = x :: l.map v := by
  simp [up,List.map_map,Function.comp_def,bindVar]

theorem sat_translate (p : Sieve.Form) (l : List α) (v : α → Z) :
    (translate p l).sat W P v ↔ Sieve.Sat (Sieve.inside W) P p (l.map v) := by
  induction p generalizing α with
  | mem i j =>
    cases hi : l[i]? <;> cases hj : l[j]? <;>
      simp [translate,hi,hj,Form.sat,impossible,Sieve.Sat]
  | eq i j =>
    cases hi : l[i]? <;> cases hj : l[j]? <;>
      simp [translate,hi,hj,Form.sat,impossible,Sieve.Sat] ; exact eq_comm
  | mark i => cases hi : l[i]? <;> simp [translate,hi,Form.sat,impossible,Sieve.Sat]
  | neg p ih => simp only [translate,Form.sat,Sieve.Sat,ih]
  | and p q hp hq => simp only [translate,Form.sat,Sieve.Sat,hp,hq]
  | ex p ih => simp only [translate,Form.sat,Sieve.Sat,ih,up_map,Sieve.inside]

def shift (r : α → ℕ) : Option α → ℕ
  | none => 0
  | some i => r i + 1

def encode : {α : Type} → Form α → (α → ℕ) → Sieve.Form
  | _, .eq i j, r => .eq (r i) (r j)
  | _, .mem i j, r => .mem (r i) (r j)
  | _, .pred i, r => .mark (r i)
  | _, .neg p, r => .neg (encode p r)
  | _, .conj p q, r => .and (encode p r) (encode q r)
  | _, .ex p, r => .ex (encode p (shift r))

theorem sat_encode (p : Form α) (v : α → Z) (r : α → ℕ) (a : List Z)
    (h : ∀ i, a[r i]? = some (v i)) :
    Sieve.Sat (Sieve.inside W) P (encode p r) a ↔ p.sat W P v := by
  induction p generalizing a with
  | mem i j => simp [encode,Form.sat,Sieve.Sat,h]
  | eq i j => simp [encode,Form.sat,Sieve.Sat,h] ; exact eq_comm
  | pred i => simp [encode,Form.sat,Sieve.Sat,h]
  | neg p ih => exact not_congr (ih _ _ _ h)
  | conj p q hp hq => exact and_congr (hp _ _ _ h) (hq _ _ _ h)
  | ex p ih =>
    simp only [Sieve.Sat,encode,Form.sat,Sieve.inside]
    exact exists_congr fun x => and_congr_right fun _ =>
      ih (bindVar x v) (shift r) (x::a) (by
        intro i
        cases i <;> simp [bindVar,shift,h])

theorem enum_list (a : List Z) : (List.finRange a.length).map a.get = a := by
  simp [List.finRange, List.map_ofFn,Function.comp_def]
theorem enum_params (a : List Z) (Q : Sieve.Region Z) :
    Sieve.params Q a ↔ ∀ i, Q (a.get i) :=
  ⟨fun h i => h _ (List.get_mem a i),fun h _ hx => by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    exact h i⟩
theorem ofFn_params {n : ℕ} (v : Fin n → Z) (Q : Sieve.Region Z) :
    Sieve.params Q (List.ofFn v) ↔ ∀ i, Q (v i) := by
  simp [Sieve.params,List.mem_ofFn]

theorem out1 (p : Sieve.Form) (a : List Z) (x : Z) :
    Holds W (translate p (up (List.finRange a.length))) (bindVar x a.get) ↔
    Sieve.pureSat (Sieve.inside W) p (x::a) := by
  rw [Holds,sat_translate,up_map,enum_list]
  rfl
theorem out2 (p : Sieve.Form) (a : List Z) (x y : Z) :
    Holds W (translate p (up (up (List.finRange a.length)))) (bindVar y (bindVar x a.get)) ↔
    Sieve.pureSat (Sieve.inside W) p (y::x::a) := by
  rw [Holds,sat_translate,up_map,up_map,enum_list]
  rfl
theorem in1 {n : ℕ} (p : Form (Option (Fin n))) (v : Fin n → Z) (x : Z) :
    Sieve.pureSat (Sieve.inside W) (encode p (shift Fin.val)) (x::List.ofFn v) ↔
    Holds W p (bindVar x v) := by
  apply sat_encode
  intro i
  cases i <;> simp [shift,bindVar]
theorem in2 {n : ℕ} (p : Form (Option (Option (Fin n)))) (v : Fin n → Z) (x y : Z) :
    Sieve.pureSat (Sieve.inside W) (encode p (shift (shift Fin.val))) (y::x::List.ofFn v) ↔
    Holds W p (bindVar y (bindVar x v)) := by
  apply sat_encode
  rintro (_|(_|i)) <;> simp [shift,bindVar]

theorem sep_iff : Sieve.separation (Sieve.inside W) ↔ Separates W := by
  constructor
  · intro h n p v hv X hx
    obtain ⟨Y,hy,e⟩ := h (encode p (shift Fin.val)) _ ((ofFn_params v _).mpr hv) X hx
    have eq : Y = ZFSet.sep (fun x => Holds W p (bindVar x v)) X :=
      ZFSet.ext fun z => by simp only [e z,mem_sep,in1]
    exact eq ▸ hy
  · intro h p a ha X hx
    exact ⟨_,h _ (translate p (up (List.finRange a.length))) a.get
      ((enum_params a _).mp ha) X hx, fun z =>
        mem_sep.trans (and_congr_right fun _ => out1 p a z)⟩

theorem repl_iff : Sieve.replacement (Sieve.inside W) ↔ Replaces W := by
  constructor
  · intro h n p v hv X hx un
    obtain ⟨Y,hy,e⟩ := h (encode p (shift (shift Fin.val))) _
      ((ofFn_params v _).mpr hv) X hx (by
        intro z hz
        simp only [Sieve.one,in2,Sieve.inside]
        exact un z hz)
    exact ⟨Y,hy,fun z => (e z).trans (by simp only [in2,Sieve.inside])⟩
  · intro h p a ha X hx un
    obtain ⟨Y,hy,e⟩ := h _ (translate p (up (up (List.finRange a.length)))) a.get
      ((enum_params a _).mp ha) X hx (by
        intro z hz
        simp only [out2]
        exact un z hz)
    exact ⟨Y,hy,fun z => (e z).trans (by simp only [out2,Sieve.inside])⟩

theorem od_iff : Sieve.OD (Sieve.inside W) A ↔ OD W A := by
  constructor
  · rintro ⟨a,h,hA,hv,p,e⟩
    refine ⟨hA,_,translate p (up (List.finRange a.length)),a.get,
      (enum_params a _).mp hv,fun i => (ord_iff.mp ((enum_params a _).mp h i)).2,?_⟩
    exact fun x hx => (out1 p a x).trans (e x hx)
  · rintro ⟨hA,n,p,v,hv,ord,e⟩
    exact ⟨List.ofFn v,(ofFn_params v _).mpr (fun i => ord_iff.mpr ⟨hv i,ord i⟩),
      hA,(ofFn_params v _).mpr hv,encode p (shift Fin.val),
      fun x hx => (in1 p v x).trans (e x hx)⟩

end
end SieveTransport
