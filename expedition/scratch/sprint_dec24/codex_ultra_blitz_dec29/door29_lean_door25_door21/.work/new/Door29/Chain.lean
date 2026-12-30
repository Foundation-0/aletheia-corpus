import Door29.Torus

/-! # Orbit counts without enumerating all Weyl group elements

A list of matrices represents left cosets for each step of the parabolic
chain. A simple reflection either exchanges two representatives, or
passes through as one generator from the preceding step. The checked
relations give a uniform multiset on every orbit, so the number of orbit
points divides the product of the lengths of the representative lists.
-/

namespace Door21.Torus.Chain
open Frame
variable {n m k : Nat}

theorem nodup_image {α β : Type} {l : List α} (h : l.Nodup) (f : α → β)
    (hf : ∀ x y, f x = f y → x = y) : (l.map f).Nodup :=
  List.pairwise_map.mpr (h.imp (fun {a b} hab he => hab (hf a b he)))

theorem perm_fin {m : Nat} (t : Fin m → Fin m) (ht : ∀ j, t (t j) = j) :
    ((List.finRange m).map t).Perm (List.finRange m) := by
  apply (List.perm_ext_iff_of_nodup (nodup_image (List.nodup_finRange _) t
    (fun x y h => by have := congrArg t h; rwa [ht,ht] at this)) (List.nodup_finRange _)).mpr
  exact fun x => ⟨fun _ => List.mem_finRange _, fun _ =>
    List.mem_map.mpr ⟨t x,List.mem_finRange _,ht x⟩⟩

theorem perm_flat {α β : Type} (l : List α) {f g : α → List β}
    (h : ∀ a, (f a).Perm (g a)) : (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => exact .nil
  | cons a t ih => exact List.Perm.append (h a) ih

theorem count_image {α : Type} [DecidableEq α] (s : α → α)
    (hs : ∀ a, s (s a) = a) (x : α) (w : List α) : (w.map s).count (s x) = w.count x := by
  have inj (x y) : s x = s y ↔ x = y := by
    exact ⟨fun h => by have := congrArg s h; rwa [hs,hs] at this, congrArg s⟩
  induction w with
  | nil => rfl
  | cons a t ih => simp [List.count_cons,inj,ih]

theorem total_count {α : Type} [DecidableEq α] {L : List α} (hn : L.Nodup)
    (w : List α) (hw : ∀ x ∈ w, x ∈ L) :
    (L.map fun x => w.count x).sum = w.length := by
  induction w with
  | nil => simp only [List.length_nil, List.count_nil]; induction L <;> simp_all
  | cons a w ih =>
    have h := ih (fun x hx => hw x (by simp [hx]))
    have ha : a ∈ L := hw a (by simp)
    have add (t : List α) : (t.map fun x => (a::w).count x).sum =
        (t.map fun x => w.count x).sum + t.count a := by
      induction t with
      | nil => rfl
      | cons x t ih' =>
        simp only [List.map_cons,List.sum_cons,List.count_cons,beq_iff_eq] at *
        simp only [ih',show a = x ↔ x = a from eq_comm]
        omega
    rw [add,h,hn.count,ite_eq_left ha,List.length_cons]

theorem sum_const {α : Type} (l : List α) (b : Nat) :
    (l.map fun _ => b).sum = l.length * b := by
  induction l <;> simp_all [Nat.succ_mul, Nat.add_comm]

def Spread (s : Fin n → V n → V n) (rho : V n) (k b : Nat) : Prop :=
  ∃ w : List (V n), w.length = b ∧ (∀ x ∈ w, Orbit s rho x) ∧
    ∀ i : Fin n, i.val < k → (w.map (s i)).Perm w

theorem start (s : Fin n → V n → V n) (rho : V n) : Spread s rho 0 1 :=
  ⟨[rho],rfl,fun x hx => by rw [List.mem_singleton.mp hx]; exact .start,fun _ hi => by omega⟩

theorem size {b : Nat} {s : Fin n → V n → V n} {rho : V n}
    (hs : ∀ i x, s i (s i x) = x) (h : Spread s rho n b)
    {L : List (V n)} (hn : L.Nodup) (hl : ∀ x, x ∈ L ↔ Orbit s rho x) : L.length ∣ b := by
  classical
  obtain ⟨w,rfl,hw,hperm⟩ := h
  have same (x : V n) (hx : Orbit s rho x) : w.count x = w.count rho := by
    induction hx with
    | start => rfl
    | @step x i _ ih =>
      rw [← (hperm i i.isLt).count_eq (s i x), count_image _ (hs i), ih]
  refine ⟨w.count rho,?_⟩
  rw [← total_count hn w (fun x hx => (hl _).mpr (hw x hx)),
    List.map_congr_left (g := fun _ => w.count rho) (fun x hx => same x ((hl x).mp hx)),
    sum_const]

abbrev Mat (n : Nat) := Fin n → V n

abbrev Move (A : Mat n) (k : Nat) (M : Fin m → Mat n)
    (t : Fin n → Fin m → Fin m) (u : Fin n → Fin m → Fin n) (i : Fin n) (j : Fin m) : Prop :=
  if t i j = j then
    let b := u i j
    b.val < k ∧ ∀ d e : Fin n,
      refl A i (M j d) e = plus (M j d) (smul (-A b d) (M j b)) e
  else
    let l := t i j
    t i l = j ∧
      ∀ d e : Fin n, refl A i (M j d) e = M l d e

/-- The first matrix is the identity and every later one has a predecessor. -/
abbrev ChainStep (A : Mat n) (k : Nat) (M : Fin m → Mat n)
    (t : Fin n → Fin m → Fin m) (u : Fin n → Fin m → Fin n) : Prop :=
  (∀ j : Fin m, if j.val = 0 then ∀ d e : Fin n, M j d e = basis d e
    else ∃ i : Fin n, i.val < k+1 ∧ t i j < j) ∧
  (∀ i : Fin n, i.val < k+1 → ∀ j, Move A k M t u i j)

theorem dot_form (r x : V n) : dot r x =
    total (List.finRange n) (fun j => r j * x j) := by
  rw [dot,total,sumI,List.sum_eq_foldr]
  rfl

theorem dot_combine (r : V n) (M : Mat n) (x : V n) : dot r (combine M x) =
    total (List.finRange n) (fun j => x j * dot r (M j)) := by
  simp only [dot_form, combine, ← total_mul]
  rw [total_exchange]
  simp only [Int.mul_comm, Int.mul_left_comm]

theorem combine_refl (A M : Mat n) (i : Fin n) (x : V n) :
    combine M (refl A i x) = fun e =>
      total (List.finRange n) fun d => x d * plus (M d) (smul (-A i d) (M i)) e := by
  funext e
  have hn : total (List.finRange n) (fun j => basis i j * M j e) = M i e := by
    rw [total,sumI_single _ _ i (List.nodup_finRange _) (List.mem_finRange i)]
    · simp [basis]
    · intro j _ hj
      simp [basis,hj]
  simp only [combine, refl, plus, smul, Int.add_mul, total_add, Int.mul_add]
  rw [show (fun j => -dot (A i) x * basis i j * M j e) =
    (fun j => -dot (A i) x * (basis i j * M j e)) from
      funext (fun _ => Int.mul_assoc _ _ _),total_mul,hn,dot_form]
  rw [Int.neg_mul, ← total_mul_right]
  congr 1
  rw [← Int.neg_one_mul, ← total_mul]
  simp only [Int.mul_one,Int.mul_neg,Int.mul_comm,Int.mul_left_comm]

theorem refl_combine (A M : Mat n) (i : Fin n) (x : V n) :
    refl A i (combine M x) = fun e =>
      total (List.finRange n) fun d => x d * refl A i (M d) e := by
  funext e
  simp only [refl,plus,smul,dot_combine,Int.mul_add,total_add]
  rw [Int.neg_mul,← total_mul_right,← Int.neg_one_mul,← total_mul]
  unfold combine
  simp only [Int.neg_mul,Int.one_mul,Int.mul_neg,Int.mul_comm,Int.mul_left_comm]


variable {A : Mat n} {M : Fin m → Mat n}
    {t : Fin n → Fin m → Fin m} {u : Fin n → Fin m → Fin n}

theorem change_rep (h : ChainStep A k M t u) (i : Fin n) (hi : i.val < k+1)
    (j : Fin m) (hne : t i j ≠ j) (x : V n) :
    refl A i (combine (M j) x) = combine (M (t i j)) x := by
  have e := h.2 i hi j
  rw [Move,ite_eq_right hne] at e
  rw [refl_combine]
  funext b
  exact congrArg (total (List.finRange n)) (funext fun d => congrArg (x d * ·) (e.2 d b))

theorem fix_rep (h : ChainStep A k M t u) (i : Fin n) (hi : i.val < k+1)
    (j : Fin m) (he : t i j = j) (x : V n) :
    refl A i (combine (M j) x) = combine (M j) (refl A (u i j) x) := by
  have e := h.2 i hi j
  rw [Move,ite_eq_left he] at e
  rw [refl_combine,combine_refl]
  funext b
  exact congrArg (total (List.finRange n)) (funext fun d => congrArg (x d * ·) (e.2 d b))

theorem in_orbit (h : ChainStep A k M t u) (j : Fin m) {rho x : V n}
    (hx : Orbit (refl A) rho x) : Orbit (refl A) rho (combine (M j) x) := by
  have e := h.1 j
  split at e
  · have hM : M j = axis 1 := by
      funext d b
      rw [e]
      simp [basis,axis,eq_comm]
    rw [hM,show combine (axis 1) x = x from funext (sum_kronecker x)]
    exact hx
  · obtain ⟨i,hi,hlt⟩ := e
    have hne : t i j ≠ j := Fin.ne_of_lt hlt
    have hf := h.2 i hi j
    rw [Move,ite_eq_right hne] at hf
    have hf' : t i (t i j) ≠ t i j := by rw [hf.1]; exact Ne.symm hne
    have g := Orbit.step i (in_orbit h (t i j) hx)
    rw [change_rep h i hi _ hf',hf.1] at g
    exact g
termination_by j.val

theorem advance (h : ChainStep A k M t u) {rho : V n} {a : Nat}
    (p : Spread (refl A) rho k a) : Spread (refl A) rho (k+1) (m*a) := by
  obtain ⟨w,rfl,hw,hw'⟩ := p
  let W := fun j => w.map (combine (M j))
  refine ⟨(List.finRange m).flatMap W,?_,?_,?_⟩
  · simp only [W,List.length_flatMap,List.length_map,sum_const,List.length_finRange]
  · intro x hx
    obtain ⟨j,_,hy⟩ := List.mem_flatMap.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    exact in_orbit h j (hw v hv)
  · intro i hi
    have invol (j : Fin m) : t i (t i j) = j := by
      by_cases he : t i j = j
      · rw [he,he]
      have e := h.2 i hi j
      rw [Move,ite_eq_right he] at e
      exact e.1
    have eq := (perm_fin _ invol).flatMap_right W
    rw [List.flatMap_map] at eq
    rw [List.map_flatMap]
    refine List.Perm.trans (perm_flat _ fun j => ?_) eq
    by_cases he : t i j = j
    · have e := h.2 i hi j
      rw [Move,ite_eq_left he] at e
      have hh := (hw' (u i j) e.1).map (combine (M j))
      rw [List.map_map] at hh
      rw [he]
      simp only [W,List.map_map,Function.comp_def,fix_rep h i hi j he]
      exact hh
    · simp only [W,List.map_map,Function.comp_def,change_rep h i hi j he]
      exact .refl _

end Door21.Torus.Chain
