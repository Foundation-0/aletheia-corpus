
/-! ## Spin configurations, swaps and sums over all configurations -/

/-- A site: cell coordinates `(x, y)` and sublattice `s < 3`. -/
abbrev Site := Nat × Nat × Nat
abbrev Cfg := Site → Bool

def put1 (a : Site) (b : Bool) (σ : Cfg) : Cfg := fun x => if x = a then b else σ x
/-- Exchange the spins at `a` and `b`. -/
def sw (a b : Site) (σ : Cfg) : Cfg := fun x => if x = a then σ b else if x = b then σ a else σ x

/-- Sum of `f` over all spin assignments on the listed sites (other sites are read from `σ`). -/
def sumS : List Site → (Cfg → Int) → Cfg → Int
  | [], f, σ => f σ
  | a :: l, f, σ => sumS l f (put1 a false σ) + sumS l f (put1 a true σ)

theorem sumS_add (l : List Site) (f g : Cfg → Int) : ∀ σ, sumS l (fun τ => f τ + g τ) σ = sumS l f σ + sumS l g σ := by
  induction l with
  | nil => intro σ; rfl
  | cons a l ih => intro σ; simp only [sumS, ih]; omega

theorem sumS_mul (l : List Site) (c : Int) (f : Cfg → Int) : ∀ σ, sumS l (fun τ => c * f τ) σ = c * sumS l f σ := by
  induction l with
  | nil => intro σ; rfl
  | cons a l ih => intro σ; simp only [sumS, ih, Int.mul_add]

theorem sumS_zero (l : List Site) : ∀ σ, sumS l (fun _ => 0) σ = 0 := by
  induction l with
  | nil => intro σ; rfl
  | cons a l ih => intro σ; simp only [sumS, ih]; rfl

theorem sumS_total {I : Type} (l : List Site) (xs : List I) (f : I → Cfg → Int) (σ : Cfg) :
    sumS l (fun τ => total xs (fun i => f i τ)) σ = total xs (fun i => sumS l (f i) σ) := by
  induction xs with
  | nil => simp [sumS_zero]
  | cons x xs ih => simp [sumS_add, ih]

theorem sumS_nonneg (l : List Site) (f : Cfg → Int) (h : ∀ τ, 0 ≤ f τ) : ∀ σ, 0 ≤ sumS l f σ := by
  induction l with
  | nil => intro σ; exact h σ
  | cons a l ih => intro σ; have h1 := ih (put1 a false σ); have h2 := ih (put1 a true σ); simp only [sumS]; omega

theorem put1_put1 (a : Site) (b b' : Bool) (σ : Cfg) : put1 a b (put1 a b' σ) = put1 a b σ := by
  funext x; simp only [put1]; split <;> rfl

theorem put1_comm {a c : Site} (h : a ≠ c) (b b' : Bool) (σ : Cfg) : put1 a b (put1 c b' σ) = put1 c b' (put1 a b σ) := by
  funext x; simp only [put1]
  by_cases h1 : x = a
  · subst h1; simp [h]
  · simp [h1]

theorem sumS_put1 (a : Site) (b : Bool) (f : Cfg → Int) : ∀ (l : List Site) (σ : Cfg), a ∉ l →
    sumS l (fun τ => f (put1 a b τ)) σ = sumS l f (put1 a b σ)
  | [], σ, _ => rfl
  | c :: l, σ, h => by
    simp at h
    simp only [sumS]
    rw [sumS_put1 a b f l _ h.2, sumS_put1 a b f l _ h.2, put1_comm h.1, put1_comm h.1]

/-- Summing over the value of one listed spin counts every configuration twice. -/
theorem sumS_double (a : Site) (f : Cfg → Int) : ∀ (l : List Site) (σ : Cfg), a ∈ l →
    sumS l (fun τ => f (put1 a false τ) + f (put1 a true τ)) σ = 2 * sumS l f σ
  | c :: l, σ, h => by
    by_cases hl : a ∈ l
    · simp only [sumS]; rw [sumS_double a f l _ hl, sumS_double a f l _ hl]; omega
    · have hc : a = c := by simpa [hl] using h
      subst hc
      simp only [sumS]
      rw [sumS_add, sumS_add, sumS_put1 a _ f l _ hl, sumS_put1 a _ f l _ hl, sumS_put1 a _ f l _ hl, sumS_put1 a _ f l _ hl]
      simp only [put1_put1]; omega

/-! ## Restriction to a cluster -/

def putL : List Site → List Bool → Cfg → Cfg
  | a :: l, b :: bs, σ => put1 a b (putL l bs σ)
  | _, _, σ => σ

def states : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (states n).map (false :: ·) ++ (states n).map (true :: ·)

theorem sumS_cluster (l : List Site) (σ : Cfg) : ∀ (C : List Site) (f : Cfg → Int), (∀ a ∈ C, a ∈ l) →
    sumS l (fun τ => total (states C.length) (fun bs => f (putL C bs τ))) σ = 2 ^ C.length * sumS l f σ
  | [], f, _ => by simp [states, putL]
  | a :: C, f, h => by
    have h1 := sumS_cluster l σ C (fun τ => f (put1 a false τ) + f (put1 a true τ)) (fun b hb => h b (by simp [hb]))
    rw [sumS_double a f l σ (h a (by simp))] at h1
    simp only [List.length_cons, states, total_append, total_map, putL]
    simp only [total_add] at h1
    rw [h1, Int.pow_succ, Int.mul_assoc]

theorem states_length : ∀ (n : Nat) (bs : List Bool), bs ∈ states n → bs.length = n
  | 0, bs, h => by simp [states] at h; simp [h]
  | n + 1, bs, h => by
    simp only [states, List.mem_append, List.mem_map] at h
    rcases h with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> simp [states_length n t ht]

theorem putL_notMem : ∀ (C : List Site) (bs : List Bool) (σ : Cfg) (x : Site), x ∉ C → putL C bs σ x = σ x
  | [], _, _, _, _ => rfl
  | a :: C, [], _, _, _ => rfl
  | a :: C, b :: bs, σ, x, h => by simp at h; simp [putL, put1, h.1, putL_notMem C bs σ x h.2]

theorem putL_get : ∀ (C : List Site) (bs : List Bool) (σ : Cfg) (k : Nat) (h : k < C.length), C.Nodup → bs.length = C.length →
    putL C bs σ C[k] = bs.getD k false
  | a :: C, b :: bs, σ, 0, _, _, _ => by simp [putL, put1]
  | a :: C, b :: bs, σ, k + 1, h, hn, hl => by
    rw [List.nodup_cons] at hn
    have hk : k < C.length := by simpa using h
    have hne : C[k] ≠ a := fun e => hn.1 (e ▸ List.getElem_mem hk)
    have := putL_get C bs σ k hk hn.2 (by simpa using hl)
    simp [putL, put1, hne, this]
  | a :: C, [], _, _, _, _, hl => by simp at hl

/-- The swap of entries `i`, `j` on a list of spins. -/
def swapL (n i j : Nat) (bs : List Bool) : List Bool :=
  (List.range n).map (fun k => if k = i then bs.getD j false else if k = j then bs.getD i false else bs.getD k false)

theorem sw_putL (C : List Site) (bs : List Bool) (σ : Cfg) (i j : Nat) (hi : i < C.length) (hj : j < C.length)
    (hn : C.Nodup) (hl : bs.length = C.length) :
    sw C[i] C[j] (putL C bs σ) = putL C (swapL C.length i j bs) σ := by
  funext x
  by_cases hx : x ∈ C
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    rw [putL_get C _ σ k hk hn (by simp [swapL])]
    have e1 : (C[k] = C[i]) = (k = i) := propext (List.Nodup.getElem_inj hn)
    have e2 : (C[k] = C[j]) = (k = j) := propext (List.Nodup.getElem_inj hn)
    simp only [sw, e1, e2, putL_get C bs σ _ hi hn hl, putL_get C bs σ _ hj hn hl, putL_get C bs σ _ hk hn hl]
    simp [swapL, List.getD, hk]
  · have h1 : x ≠ C[i] := fun e => hx (e ▸ List.getElem_mem hi)
    have h2 : x ≠ C[j] := fun e => hx (e ▸ List.getElem_mem hj)
    simp [sw, h1, h2, putL_notMem C _ σ x hx]

/-! ## Local operators given by swap words -/

abbrev Word := Int × Nat × Nat

def coef (ws : List Word) (n : Nat) (s t : List Bool) : Int := total ws (fun w => if swapL n w.2.1 w.2.2 s = t then w.1 else 0)
def matrix (ws : List Word) (n : Nat) (st : List (List Bool)) : List (List Int) := st.map (fun s => st.map (coef ws n s))
def form (ws : List Word) (n : Nat) (v : List Bool → Int) (s : List Bool) : Int := v s * total ws (fun w => w.1 * v (swapL n w.2.1 w.2.2 s))
def closed (ws : List Word) (n : Nat) (st : List (List Bool)) : Bool := st.all (fun s => ws.all (fun w => decide (swapL n w.2.1 w.2.2 s ∈ st)))

theorem dot_map (st : List (List Bool)) (f v : List Bool → Int) : dot (st.map f) (st.map v) = total st (fun t => f t * v t) := by
  induction st with
  | nil => rfl
  | cons s st ih => simp [dot, ih]

theorem quad_map (st : List (List Bool)) (g : List Bool → List Int) (v : List Bool → Int) (ys : List Int) :
    quad (st.map g) (st.map v) ys = total st (fun s => v s * dot (g s) ys) := by
  induction st with
  | nil => rfl
  | cons s st ih => simp [quad, ih]

theorem quad_matrix (ws : List Word) (n : Nat) (st : List (List Bool)) (v : List Bool → Int) (hn : st.Nodup)
    (hc : closed ws n st = true) : quad (matrix ws n st) (st.map v) (st.map v) = total st (form ws n v) := by
  rw [matrix, quad_map]
  apply total_congr
  intro s hs
  simp only [form]
  congr 1
  rw [dot_map]
  have h1 : ∀ t ∈ st, coef ws n s t * v t = total ws (fun w => (if swapL n w.2.1 w.2.2 s = t then w.1 else 0) * v t) := by
    intro t _; rw [coef, Int.mul_comm, ← total_mul]; exact total_congr (fun w _ => Int.mul_comm _ _)
  rw [total_congr h1, total_comm]
  apply total_congr
  intro w hw
  simp only [closed, List.all_eq_true, decide_eq_true_eq] at hc
  exact total_ite st _ w.1 v hn (hc s hs w hw)

/-! ### Fast kernel evaluation: states as binary numbers -/

def enc : List Bool → Nat
  | [] => 0
  | b :: bs => cond b (2 * enc bs + 1) (2 * enc bs)

theorem enc_inj : ∀ (s t : List Bool), s.length = t.length → enc s = enc t → s = t
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: s, b :: t, h, e => by
    have h' : s.length = t.length := by simpa using h
    cases a <;> cases b <;> simp only [enc, Bool.cond_true, Bool.cond_false] at e
    · rw [enc_inj s t h' (by omega)]
    · omega
    · omega
    · rw [enc_inj s t h' (by omega)]

def images (ws : List Word) (n : Nat) (s : List Bool) : List (Int × Nat) := ws.map (fun w => (w.1, enc (swapL n w.2.1 w.2.2 s)))
def entry : List (Int × Nat) → Nat → Int
  | [], _ => 0
  | p :: ps, t => cond (Nat.beq p.2 t) (p.1 + entry ps t) (entry ps t)
def matrixN (ws : List Word) (n : Nat) (st : List (List Bool)) : List (List Int) := st.map (fun s => st.map (fun t => entry (images ws n s) (enc t)))
def lengths (n : Nat) (st : List (List Bool)) : Bool := st.all (fun s => Nat.beq s.length n)
def closedN (ws : List Word) (n : Nat) (st : List (List Bool)) : Bool :=
  st.all (fun s => (images ws n s).all (fun p => st.any (fun t => Nat.beq p.2 (enc t))))
def distinct : List Nat → Bool
  | [] => true
  | x :: xs => xs.all (fun y => !Nat.beq x y) && distinct xs

theorem swapL_length (n i j : Nat) (s : List Bool) : (swapL n i j s).length = n := by simp [swapL]

theorem entry_eq (n : Nat) (s t : List Bool) (ht : t.length = n) : ∀ ws : List Word, entry (images ws n s) (enc t) = coef ws n s t
  | [] => rfl
  | w :: ws => by
    have ih := entry_eq n s t ht ws
    simp only [images, List.map_cons, entry, coef, total_cons] at ih ⊢
    by_cases e : swapL n w.2.1 w.2.2 s = t
    · have : Nat.beq (enc (swapL n w.2.1 w.2.2 s)) (enc t) = true := by rw [e]; exact Nat.beq_refl _
      rw [this, Bool.cond_true, ih]; simp [e]
    · have : Nat.beq (enc (swapL n w.2.1 w.2.2 s)) (enc t) = false := by
        cases hb : Nat.beq (enc (swapL n w.2.1 w.2.2 s)) (enc t) with
        | false => rfl
        | true => exact absurd (enc_inj _ _ (by rw [swapL_length, ht]) (Nat.eq_of_beq_eq_true hb)) e
      rw [this, Bool.cond_false, ih]; simp [e]

theorem lengths_mem {n : Nat} {st : List (List Bool)} (h : lengths n st = true) {s : List Bool} (hs : s ∈ st) : s.length = n := by
  simp only [lengths, List.all_eq_true] at h; exact Nat.eq_of_beq_eq_true (h s hs)

theorem matrixN_eq (ws : List Word) (n : Nat) (st : List (List Bool)) (h : lengths n st = true) : matrixN ws n st = matrix ws n st := by
  unfold matrixN matrix
  apply List.map_congr_left; intro s _
  apply List.map_congr_left; intro t ht
  exact entry_eq n s t (lengths_mem h ht) ws

theorem closedN_sound (ws : List Word) (n : Nat) (st : List (List Bool)) (h : lengths n st = true) (hc : closedN ws n st = true) :
    closed ws n st = true := by
  simp only [closed, List.all_eq_true, decide_eq_true_eq]
  simp only [closedN, List.all_eq_true, List.any_eq_true] at hc
  intro s hs w hw
  obtain ⟨t, ht, e⟩ := hc s hs (w.1, enc (swapL n w.2.1 w.2.2 s)) (List.mem_map.mpr ⟨w, hw, rfl⟩)
  rw [enc_inj _ t (by rw [swapL_length, lengths_mem h ht]) (Nat.eq_of_beq_eq_true e)]; exact ht

theorem distinct_sound : ∀ st : List (List Bool), distinct (st.map enc) = true → st.Nodup
  | [], _ => by simp
  | s :: st, h => by
    simp only [List.map_cons, distinct, Bool.and_eq_true, List.all_eq_true] at h
    rw [List.nodup_cons]
    refine ⟨fun hs => ?_, distinct_sound st h.2⟩
    have := h.1 (enc s) (List.mem_map.mpr ⟨s, hs, rfl⟩)
    rw [show Nat.beq (enc s) (enc s) = true from Nat.beq_refl _] at this
    exact Bool.noConfusion this

/-- All tests for one magnetization block. -/
def block (ws : List Word) (n k : Nat) : Bool :=
  let a := (states n).filter (fun s => Nat.beq (s.count true) k)
  lengths n a && distinct (a.map enc) && closedN ws n a && chk a.length 1 (matrixN ws n a)

theorem block_sound (ws : List Word) (n k : Nat) (v : List Bool → Int) (h : block ws n k = true) :
    0 ≤ total ((states n).filter (fun s => Nat.beq (s.count true) k)) (form ws n v) := by
  simp only [block, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rw [matrixN_eq ws n _ h1] at h4
  have p := chk_sound _ 1 _ (((states n).filter (fun s => Nat.beq (s.count true) k)).map v) (by decide) h4
  rwa [quad_matrix ws n _ v (distinct_sound _ h2) (closedN_sound ws n _ h1 h3)] at p

theorem split_blocks (f : List Bool → Int) : ∀ (k : Nat) (st : List (List Bool)), (∀ s ∈ st, s.count true < k) →
    (∀ j < k, 0 ≤ total (st.filter (fun s => Nat.beq (s.count true) j)) f) → 0 ≤ total st f
  | 0, st, h, _ => by
    cases st with
    | nil => simp
    | cons s st => exact absurd (h s (by simp)) (by omega)
  | k + 1, st, h, hb => by
    rw [total_filter st (fun s => Nat.beq (s.count true) k) f]
    refine Int.add_nonneg (hb k (by omega)) (split_blocks f k _ ?_ ?_)
    · intro s hs
      rw [List.mem_filter] at hs
      have h1 := h s hs.1
      have h2 : s.count true ≠ k := by
        intro e; rw [e] at hs; simp at hs
      omega
    · intro j hj
      have e : (st.filter (fun s => !Nat.beq (s.count true) k)).filter (fun s => Nat.beq (s.count true) j) =
          st.filter (fun s => Nat.beq (s.count true) j) := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro s _
        cases hb' : Nat.beq (s.count true) j with
        | false => rfl
        | true =>
          have h3 := Nat.eq_of_beq_eq_true hb'
          cases hk : Nat.beq (s.count true) k with
          | false => rfl
          | true => have := Nat.eq_of_beq_eq_true hk; omega
      rw [e]; exact hb j (by omega)

theorem blocks_sound (ws : List Word) (n : Nat) (v : List Bool → Int) (h : ∀ k < n + 1, block ws n k = true) :
    0 ≤ total (states n) (form ws n v) := by
  refine split_blocks _ (n + 1) _ ?_ (fun j hj => block_sound ws n j v (h j hj))
  intro s hs
  have h1 := states_length n s hs
  have h2 : s.count true ≤ s.length := List.count_le_length
  omega

/-! ## Correlations of a wave function -/

/-- `⟨ψ, P_ab ψ⟩`, summed over all configurations of the sites `l`. -/
def corr (l : List Site) (ψ : Cfg → Int) (a b : Site) : Int := sumS l (fun σ => ψ σ * ψ (sw a b σ)) (fun _ => false)

theorem sw_comm (a b : Site) (σ : Cfg) : sw a b σ = sw b a σ := by
  funext x; simp only [sw]; by_cases h1 : x = a
  · by_cases h2 : x = b
    · rw [ite_eq_left h1, ite_eq_left h2, ← h1, ← h2]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1]
  · by_cases h2 : x = b
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h1]
theorem corr_comm (l : List Site) (ψ : Cfg → Int) (a b : Site) : corr l ψ a b = corr l ψ b a := by
  simp only [corr, sw_comm a b]
theorem sw_self (a : Site) (σ : Cfg) : sw a a σ = σ := by
  funext x; simp only [sw]; by_cases h : x = a <;> simp [h]

/-- A positive cluster operator has nonnegative expectation wherever it is placed. -/
theorem cluster_nonneg (l : List Site) (ψ : Cfg → Int) (C : List Site) (ws : List Word)
    (hC : ∀ a ∈ C, a ∈ l) (hn : C.Nodup) (hw : ∀ w ∈ ws, w.2.1 < C.length ∧ w.2.2 < C.length)
    (hb : ∀ k < C.length + 1, block ws C.length k = true) :
    0 ≤ total ws (fun w => w.1 * corr l ψ (C.getD w.2.1 (0, 0, 0)) (C.getD w.2.2 (0, 0, 0))) := by
  have h1 : total ws (fun w => w.1 * corr l ψ (C.getD w.2.1 (0, 0, 0)) (C.getD w.2.2 (0, 0, 0))) =
      sumS l (fun σ => ψ σ * total ws (fun w => w.1 * ψ (sw (C.getD w.2.1 (0, 0, 0)) (C.getD w.2.2 (0, 0, 0)) σ))) (fun _ => false) := by
    simp only [corr, ← total_mul, sumS_total]
    apply total_congr; intro w _
    rw [← sumS_mul]; congr 1; funext σ; rw [Int.mul_left_comm]
  have h2 := sumS_cluster l (fun _ => false) C (fun σ => ψ σ * total ws (fun w => w.1 * ψ (sw (C.getD w.2.1 (0, 0, 0)) (C.getD w.2.2 (0, 0, 0)) σ))) hC
  rw [h1]
  have h3 : 0 ≤ (2 : Int) ^ C.length * sumS l (fun σ => ψ σ * total ws (fun w => w.1 * ψ (sw (C.getD w.2.1 (0, 0, 0)) (C.getD w.2.2 (0, 0, 0)) σ))) (fun _ => false) := by
    rw [← h2]
    apply sumS_nonneg
    intro τ
    have := blocks_sound ws C.length (fun bs => ψ (putL C bs τ)) hb
    refine Int.le_trans this (Int.le_of_eq (total_congr ?_))
    intro bs hbs
    simp only [form]
    congr 1
    apply total_congr
    intro w hw'
    have ⟨hi, hj⟩ := hw w hw'
    have := sw_putL C bs τ w.2.1 w.2.2 hi hj hn (states_length _ _ hbs)
    simp [List.getD, hi, hj, this]
  exact Int.nonneg_of_mul_nonneg_right h3 (Int.pow_pos (by decide))
