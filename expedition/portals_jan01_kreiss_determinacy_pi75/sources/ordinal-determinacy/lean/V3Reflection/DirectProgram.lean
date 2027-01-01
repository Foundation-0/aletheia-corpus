import V3Reflection.DirectPack
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
local notation "T₀" => Fixed M x

namespace Direct
open UniversalDet.Stronger.Cone UniversalDet.Boundary
variable {f g h : ℕ → ℕ}

open CanonicalContinuum.Arithmetic CanonicalContinuum.Collapse
variable {x y : Play (Letter K)} (s : W₀ ⊆ K)

open Classical
local notation "O" => natZ 0
local notation "E₂" => rounds Seat.first
local notation "O₂" => rounds Seat.second
variable {F₁ : Strategy (Letter K)} {z : Play (Letter K)}

local notation "Sq" => prod K K
variable {σ : Strategy (Letter (prod K K))} {i : Seat} {u : Play (Letter (prod K K))}
def tag (a : ℕ) (h : List ℕ) := output ((2*a+1)::h)

theorem tag_prim (a : ℕ) : Primrec (tag a) :=
  output_prim.comp (Primrec.list_cons.comp (.const (2*a+1)) .id)

def Feed (i : Seat) (n : ℕ) (h : List ℕ) (a : ℕ) :=
  if turn n = i then [tag 0 h, tag 1 h] else [a,2*(n/2)]

def hist (i : Seat) (f : ℕ → ℕ) : ℕ → List ℕ :=
  Nat.rec [] fun n l => l ++ Feed i n l (f (n/2))

/-- Number of opponent digits seen before our nth move. -/
def seen (i : Seat) (n : ℕ) := match i with
  | .first => n
  | .second => n+1

def clock (i : Seat) (n : ℕ) := match i with
  | .first => 2*n
  | .second => 2*n - 1

def reply (i : Seat) (h : List ℕ) :=
  tag 0 (hist i (fun j => h.getD j 0) (clock i h.length))

def responses (i : Seat) (p : List ℕ → ℕ) (f : ℕ → ℕ) :=
  fun n => p (prefixAt f (seen i n))

theorem clock_seen (i : Seat) (n : ℕ) :
    clock i (seen i n) = playerIndex i n := by
  cases i <;> simp [clock,seen,playerIndex]; omega

theorem seen_prim (i : Seat) : Primrec (seen i) := by
  cases i
  · exact Primrec.id
  exact Primrec.succ

theorem clock_prim (i : Seat) : Primrec (clock i) := by
  cases i
  · exact index_prim .first
  exact Primrec.nat_sub.comp (index_prim .first) (.const 1)

theorem feed_prim (i : Seat) {A : Type} [Primcodable A]
    {a b : A → ℕ} {h : A → List ℕ}
    (r : Primrec a) (k : Primrec b) (t : Primrec h) :
    Primrec (fun x => Feed i (a x) (h x) (b x)) := by
  have p := (tag_prim 0).comp t
  have q := (tag_prim 1).comp t
  have l := Primrec.list_cons.comp p (Primrec.list_cons.comp q (.const []))
  have j := Primrec.nat_mul.comp (.const 2) (Primrec.nat_div.comp r (.const 2))
  have z := Primrec.list_cons.comp k (Primrec.list_cons.comp j (.const []))
  have e : PrimrecPred (fun x => a x % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp r (.const 2)) (.const 0)
  cases i
  · apply (Primrec.ite e l z).of_eq
    intro x; simp [Feed,turn]
  apply (Primrec.ite e z l).of_eq
  intro x; simp [Feed,turn]
  split_ifs <;> first | rfl | omega

theorem reply_prim (i : Seat) : Primrec (reply i) := by
  have h : Primrec₂ (fun l : List ℕ => fun t : ℕ × List ℕ =>
    t.2 ++ Feed i t.1 t.2 (l.getD (t.1/2) 0)) := by
    apply Primrec₂.uncurry.mp
    exact Primrec.list_append.comp (.comp .snd .snd) (feed_prim i (.comp .fst .snd)
      ((Primrec.list_getD 0).comp .fst (Primrec.nat_div.comp (.comp .fst .snd) (.const 2)))
      (.comp .snd .snd))
  exact (tag_prim 0).comp (Primrec.nat_rec' ((clock_prim i).comp .list_length) (.const []) h)

theorem recursive_prefix (a : Computable f) : Computable (prefixAt f) := by
  let u := fun (_ : ℕ) (q : ℕ × List ℕ) => q.2 ++ [f q.1]
  have h : Computable₂ u := Computable₂.mk (Primrec.list_concat.to_comp.comp
    (.comp .snd .snd) (a.comp (.comp .fst .snd)))
  apply (Computable.nat_rec Computable.id (.const []) h).of_eq
  intro n
  change Nat.rec (motive := fun _ => List ℕ) ([] : List ℕ) (fun i l => l ++ [f i]) n = _
  induction n with
  | zero => rfl
  | succ n ih => rw [Search.prefix_succ,← ih]

theorem recursive_output {p : List ℕ → ℕ} (b : Computable p) (a : Computable f) (i : Seat) :
    Computable (responses i p f) :=
  b.comp ((recursive_prefix a).comp (seen_prim i).to_comp)

theorem hist_congr {t : ℕ} (h : ∀ n < t, turn n = other i → f (n/2) = g (n/2)) :
    hist i f t = hist i g t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change hist i f t ++ Feed i t (hist i f t) (f (t/2)) =
      hist i g t ++ Feed i t (hist i g t) (g (t/2))
    rw [ih (fun n b => h n (by omega))]
    by_cases k : turn t = i
    · simp [Feed,k]
    rw [h t (by omega) (opposite_turn k)]

theorem reply_eq (i : Seat) (f : ℕ → ℕ) (n : ℕ) :
    responses i (reply i) f n = tag 0 (hist i f (playerIndex i n)) := by
  rw [responses,reply,Search.prefix_length,clock_seen]
  apply congrArg (tag 0)
  apply hist_congr
  intro j b _
  have h : j/2 < seen i n := by cases i <;> simp [seen,playerIndex] at * <;> omega
  rw [List.getD_eq_getElem?_getD,List.getD_getElem?,dite_eq_left
    (show j/2 < (prefixAt f (seen i n)).length by rw [Search.prefix_length];exact h)]
  simp only [prefixAt,List.getElem_ofFn]

def send (x : Play (Letter K)) : Script K Sq := fun n a => move a (x n)

theorem prefix_pair (u : Play (Letter Sq)) (n : ℕ) :
    prefixAt (flatten u) (2*(n+1)) =
      prefixAt (flatten u) (2*n) ++ [left (u n),right (u n)] := by
  have w : flatten u = alternate (left ∘ u) (right ∘ u) := rfl
  rw [Nat.mul_succ,Search.prefix_succ,Search.prefix_succ,w,odd,even]
  simp [List.append_assoc]

theorem run_map (v : Packed s F₁ σ) (e : Evaluates s F₁ x)
    (r : Runs i σ (send x) (enum s x ∘ f) u) (n : ℕ) :
    (hist i f n).map (enum s x) = prefixAt (flatten u) (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (hist i f n ++ Feed i n (hist i f n) (f (n/2))).map _ = _
    rw [List.map_append,ih,prefix_pair]
    apply congrArg (List.append _)
    by_cases b : turn n = i
    · rw [Feed,ite_eq_left b,List.map_cons,List.map_cons,List.map_nil,tag,tag,
        index_at s e,index_at s e,List.map_cons,List.map_cons,ih,r.1 _ b]
      have z : enum s x (2*0+1) = letter s 0 := odd x (letter s) 0
      have o : enum s x (2*1+1) = letter s 1 := odd x (letter s) 1
      rw [z,o,(v u n).1,(v u n).2]
    have j := opposite_turn b
    have h : u n = move (enum s x (f (n/2))) (x (n/2)) :=
      (congrArg u (turn_index j)).trans (r.2 _)
    rw [Feed,ite_eq_right b,List.map_cons,List.map_cons,List.map_nil,h,
      join_left,join_right,enum,even]

theorem projection (v : Packed s F₁ σ) (e : Evaluates s F₁ x)
    (r : Runs i σ (send x) (enum s x ∘ f) u) :
    track (other i) (left ∘ u) = enum s x ∘ f ∧
    track i (left ∘ u) = enum s x ∘ responses i (reply i) f ∧
    track (other i) (right ∘ u) = x := by
  refine ⟨?_,?_,?_⟩
  · funext n
    simp only [track,Function.comp_apply,r.2,send,join_left]
  · funext n
    rw [track,Function.comp_apply,Function.comp_apply,reply_eq,tag,index_at s e,
      List.map_cons,run_map s v e r,r.1 _ (player_turn _ _)]
    have z : enum s x (2*0+1) = letter s 0 := odd x (letter s) 0
    rw [z,(v u _).1]
  funext n
  simp only [track,Function.comp_apply,r.2,send,join_right]

def instruction (i : Seat) (t : ℕ × List ℕ × ℕ) : List ℕ :=
  Feed i t.1 t.2.1 t.2.2

theorem instruction_prim (i : Seat) : Primrec (instruction i) :=
  feed_prim i .fst (.comp .snd .snd) (.comp .fst .snd)

theorem hist_computable (a : Computable f) (i : Seat) : Computable (hist i f) := by
  have h : Primrec₂ (fun l : List ℕ => fun t : ℕ × List ℕ =>
    t.2 ++ Feed i t.1 t.2 (l.getD (t.1/2) 0)) := by
    apply Primrec₂.uncurry.mp
    exact Primrec.list_append.comp (.comp .snd .snd) (feed_prim i (.comp .fst .snd)
      ((Primrec.list_getD 0).comp .fst (Primrec.nat_div.comp (.comp .fst .snd) (.const 2)))
      (.comp .snd .snd))
  have u : Primrec (fun l : List ℕ => hist i (fun j => l.getD j 0) l.length) :=
    Primrec.nat_rec' .list_length (.const []) h
  apply (u.to_comp.comp (recursive_prefix a)).of_eq
  intro n
  rw [Search.prefix_length]
  apply hist_congr
  intro j b _
  rw [List.getD_eq_getElem?_getD,List.getD_getElem?,dite_eq_left
    (show j/2 < (prefixAt f n).length by rw [Search.prefix_length];omega)]
  simp only [prefixAt,List.getElem_ofFn]

def taps (i : Seat) (f : ℕ → ℕ) (n : ℕ) :=
  (Feed i n (hist i f n) (f (n/2)))

theorem taps_computable (a : Computable f) (i : Seat) : Computable (taps i f) :=
  (instruction_prim i).to_comp.comp (Computable.id.pair
    ((hist_computable a i).pair (a.comp (Primrec.nat_div.to_comp.comp .id (.const 2)))))

theorem taps_get (x : ℕ → Letter K) (l : List ℕ) {a b : Letter K}
    (e : l.map x = [a,b]) :
    x (l.getD 0 0) = a ∧ x (l.getD 1 0) = b := by
  cases l with
  | nil => simp at e
  | cons i l =>
    cases l with
    | nil => simp at e
    | cons j t =>
      change x i :: x j :: t.map x = [a,b] at e
      exact ⟨(List.cons.inj e).1,(List.cons.inj (List.cons.inj e).2).1⟩

theorem taps_get_comp (a : Computable f) (i : Seat) (j : ℕ) :
    Computable (fun n => (taps i f n).getD j 0) :=
  (Primrec.list_getD 0).to_comp.comp (taps_computable a i) (.const j)

theorem taps_eq (v : Packed s F₁ σ) (e : Evaluates s F₁ x)
    (r : Runs i σ (send x) (enum s x ∘ f) u) :
    ∀ n, (taps i f n).map (enum s x) = [left (u n),right (u n)] := by
    intro n
    have b := run_map s v e r (n+1)
    change (hist i f n ++ taps i f n).map _ = _ at b
    rw [List.map_append,run_map s v e r,prefix_pair] at b
    exact List.append_cancel_left b

theorem both_tapes (v : Packed s F₁ σ) (e : Evaluates s F₁ x) (a : Computable f)
    (r : Runs i σ (send x) (enum s x ∘ f) u) :
    playZ (left ∘ u) ∈ words s x ∧ playZ (right ∘ u) ∈ words s x := by
  have h := taps_eq s v e r
  have p (n : ℕ) := taps_get (enum s x) _ (h n)
  have l : playZ (left ∘ u) ∈ words s x :=
    (word_iff s).mpr ⟨fun n => (taps i f n).getD 0 0,taps_get_comp a i 0,
      funext fun n => (p n).1⟩
  have k : playZ (right ∘ u) ∈ words s x :=
    (word_iff s).mpr ⟨fun n => (taps i f n).getD 1 0,taps_get_comp a i 1,
      funext fun n => (p n).2⟩
  exact ⟨l,k⟩

theorem full_record (v : Packed s F₁ σ) (e : Evaluates s F₁ x) (a : Computable f)
    (r : Runs i σ (send x) (enum s x ∘ f) u) :
    playZ (flatten u) ∈ words s x ∧ playZ x ∈ words s (flatten u) ∧
    words s (flatten u) = words s x := by
  obtain ⟨l,k⟩ := both_tapes s v e a r
  have w := combined s l k
  change playZ (flatten u) ∈ words s x at w
  have q : track .second (flatten u) = right ∘ u := funext fun n =>
    odd (left ∘ u) (right ∘ u) n
  have g := closed s (other i) (closed s .second (includes s (flatten u)))
  rw [q,(projection s v e r).2.2] at g
  exact ⟨w,g,(equivalent s).mpr ⟨g,w⟩⟩
end Direct

end
end V3Reflection
