import DA9
open Lean.Grind Std
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace UniversalCertUnification

namespace IR
section Soundness
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- A lower and an upper bound, strict or not, read in `K`. -/
def Within (lo hi : Option Rat) (strict : Bool) (x : K) : Prop :=
  (∀ b, lo = some b → if strict then inj b < x else inj b ≤ x) ∧
    ∀ b, hi = some b → if strict then x < inj b else x ≤ inj b
def Claim.Holds (q : Claim) (ys : List K) : Prop := Within q.lo q.hi q.strict (cget ys q.reg)
/-- The edge is taken: its guard holds in the final registers. -/
def Edge.Taken (e : Edge) (ys : List K) : Prop :=
  ∀ s a b, e.guard = some (s, a, b) → GuardHolds s (cget ys a) (cget ys b)
/-- The states recorded for block `i`. -/
def InState (C : Cert) (i : Nat) (xs : List K) : Prop :=
  ∃ box ks, C.states[i]? = some (some (box, ks)) ∧ InBox box xs

theorem inside_sound {ε : Nat → K} {N : Nat} {v : AVal} {x : K} {lo hi : Option Rat} {s : Bool} (h : Has ε N v x)
    (k : inside v lo hi s = true) : Within lo hi s x := by
  simp only [inside, Bool.and_eq_true] at k
  constructor
  · intro b hb; subst hb
    cases hl : v.lo with
    | none => simp [hl] at k
    | some a =>
      have p := h.1 a hl
      have k1 := k.1
      simp only [hl] at k1
      split at k1 <;> rename_i s' <;> simp only [s'] <;> simp only [decide_eq_true_eq] at k1
      · have := inj_lt (K := K) (a := b) (b := a) |>.2 k1; simp only [ite_true]; grind
      · have := inj_le (K := K) (a := b) (b := a) |>.2 k1; simp; grind
  · intro b hb; subst hb
    cases hl : v.hi with
    | none => simp [hl] at k
    | some a =>
      have p := h.2.1 a hl
      have k1 := k.2
      simp only [hl] at k1
      split at k1 <;> rename_i s' <;> simp only [s'] <;> simp only [decide_eq_true_eq] at k1
      · have := inj_lt (K := K) (a := a) (b := b) |>.2 k1; simp only [ite_true]; grind
      · have := inj_le (K := K) (a := a) (b := b) |>.2 k1; simp; grind

theorem allInside_sound {ε : Nat → K} {N : Nat} {vs : List AVal} {xs : List K} (h : Rep ε N vs xs) :
    ∀ {b : Box}, allInside vs b = true → InBox b xs := by
  induction h with
  | nil => intro b k; cases b with
    | nil => trivial
    | cons => simp [allInside] at k
  | cons a _ ih => intro b k; cases b with
    | nil => simp [allInside] at k
    | cons ax b =>
      simp only [allInside, Bool.and_eq_true] at k
      have w := inside_sound a k.1
      exact ⟨fun c hc => by simpa using w.1 c hc, fun c hc => by simpa using w.2 c hc, ih k.2⟩

theorem lands_sound {ε : Nat → K} {N : Nat} {C : Cert} {t : Nat} {vs : List AVal} {xs : List K}
    (h : Rep ε N vs xs) (k : lands C.states t vs = true) : InState C t xs := by
  simp only [lands] at k; split at k
  · rename_i box ks e; exact ⟨box, ks, e, allInside_sound h k⟩
  · cases k

/-- What one accepted block guarantees for one concrete entry state. -/
structure Good (C : Cert) (i : Nat) (B : Block) (xs : List K) : Prop where
  no_trap : B.trap = false
  defined : Defined B.insts xs
  claims : ∀ ys, Exec B.insts xs ys → ∀ q, q ∈ C.claims → q.block = i → q.Holds ys
  edges : ∀ ys, Exec B.insts xs ys → ∀ e, e ∈ B.out → e.Taken ys → InState C e.target (e.args.map (cget ys))

theorem small_zero : Small (fun _ => (0 : K)) := fun _ => by constructor <;> grind

theorem cell_sound {C : Cert} {i : Nat} {B : Block} {c : Box} {xs : List K} (ht : B.trap = false)
    (h : cellOK C i B c = true) (hx : InBox c xs) : Good C i B xs := by
  simp only [cellOK] at h; split at h
  · cases h
  rename_i N vs he
  split at h
  · cases h
  rename_i M env hr
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨_, ε, e0, r0⟩ := enter_sound small_zero hx he
  obtain ⟨d, ex⟩ := run_sound e0.1 r0 hr
  refine ⟨ht, d, fun ys hy q hq hi => ?_, fun ys hy e hq tk => ?_⟩
  · obtain ⟨ε', _, r⟩ := ex ys hy
    have k := h.2 q hq
    simp only [hi, bne_self_eq_false, Bool.false_or] at k
    exact inside_sound (rep_get r q.reg) k
  · obtain ⟨ε', hε', r⟩ := ex ys hy
    have k := h.1 e hq
    simp only [edgeOK] at k; split at k
    · exact lands_sound (rep_args r e.args) k
    · rename_i s a b hg
      obtain ⟨ws, hw, ε'', _, r'⟩ := guard_sound hε' (rep_get r a) (rep_get r b) (tk s a b hg) (rep_args r e.args)
      rw [hw] at k; exact lands_sound r' k

theorem blocksOK_get {C : Cert} : ∀ {Bs : List Block} {n i : Nat} {B : Block}, blocksOK C n Bs = true →
    Bs[i]? = some B → blockOK C (n + i) B = true
  | [], _, _, _, _, h => by simp at h
  | A :: Bs, n, i, B, k, h => by
    simp only [blocksOK, Bool.and_eq_true] at k
    cases i with
    | zero => simp at h; rw [← h]; exact k.1
    | succ i =>
      have := blocksOK_get (n := n + 1) (i := i) k.2 (by simpa using h)
      rw [show n + (i + 1) = n + 1 + i by omega]; exact this

/-- **Metatheorem C, on a box.** If the check accepts, every concrete state of the recorded box of a block
runs without trap or zero division, satisfies every claim, and leaves only into recorded boxes. -/
theorem box_sound {C : Cert} (h : check C = true) {i : Nat} {B : Block} (hB : C.blocks[i]? = some B)
    {xs : List K} (hx : InState C i xs) : Good C i B xs := by
  simp only [check, Bool.and_eq_true] at h
  have k := blocksOK_get h.2.1 hB
  rw [Nat.zero_add] at k
  obtain ⟨box, ks, e, ib⟩ := hx
  simp only [blockOK, e, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at k
  obtain ⟨c, hc, ic⟩ := cells_cover (ks := ks) ib
  exact cell_sound k.1 (k.2 c hc) ic

/-- States that some run from the initial box brings to the entry of a block. -/
inductive Reach (C : Cert) : Nat → List K → Prop
  | init {xs} : InBox C.pre xs → Reach C 0 xs
  | step {i xs B ys e} : Reach C i xs → C.blocks[i]? = some B → Exec B.insts xs ys → e ∈ B.out → e.Taken ys →
      Reach C e.target (e.args.map (cget ys))

/-- **Metatheorem C, along runs.** Every reachable state stays in its recorded box, for all time. -/
theorem reach_sound {C : Cert} (h : check C = true) {i : Nat} {xs : List K} (r : Reach C i xs) : InState C i xs := by
  induction r with
  | init hx =>
    simp only [check, Bool.and_eq_true] at h
    have p := h.1
    simp only [preOK] at p; split at p
    · rename_i N vs he
      obtain ⟨_, ε, _, r⟩ := enter_sound small_zero hx he
      exact lands_sound r p
    · cases p
  | step _ hB he hm tk ih => exact (box_sound h hB ih).edges _ he _ hm tk

/-- **Tampering that matters is caught.** One state of a recorded box that breaks a claim forces rejection. -/
theorem violation_rejected {C : Cert} {i : Nat} {B : Block} (hB : C.blocks[i]? = some B) {xs ys : List K}
    (hx : InState C i xs) (hy : Exec B.insts xs ys) {q : Claim} (hq : q ∈ C.claims) (hi : q.block = i)
    (bad : ¬q.Holds ys) : check C = false := by
  cases h : check C with
  | false => rfl
  | true => exact absurd ((box_sound h hB hx).claims ys hy q hq hi) bad

/-- The same along runs, for states the initial box can reach. -/
theorem run_violation_rejected {C : Cert} {i : Nat} {B : Block} (hB : C.blocks[i]? = some B) {xs ys : List K}
    (hx : Reach C i xs) (hy : Exec B.insts xs ys) {q : Claim} (hq : q ∈ C.claims) (hi : q.block = i)
    (bad : ¬q.Holds ys) : check C = false := by
  cases h : check C with
  | false => rfl
  | true => exact absurd ((box_sound h hB (reach_sound h hx)).claims ys hy q hq hi) bad

/-! ### Back to the interface -/

/-- Registers that hold the fields of a certificate. -/
structure Layout where
  margin : Nat
  scale : Nat
  prices : List Nat
  slacks : List Nat
/-- The sign obligations of the interface, as claims. -/
def Layout.claims (L : Layout) (i : Nat) : List Claim :=
  ⟨i, L.scale, some 0, none, true⟩ :: (L.prices ++ L.slacks).map fun r => ⟨i, r, some 0, none, false⟩

/-- **Metatheorem C, as a certificate.** The checker supplies every sign, algebra supplies the identity,
and together they are a `UniversalCert` whose envelope is all runs from the recorded box. -/
def toUniversal {C : Cert} (h : check C = true) {i : Nat} {B : Block} (hB : C.blocks[i]? = some B) (L : Layout)
    (hL : ∀ q, q ∈ L.claims i → q ∈ C.claims) (len : L.prices.length = L.slacks.length) (r : K)
    (id : ∀ xs ys : List K, InState C i xs → Exec B.insts xs ys → cget ys L.scale * (cget ys L.margin - r) =
      sum L.prices.length fun j => cget ys (L.prices.getD j 0) * cget ys (L.slacks.getD j 0)) :
    UniversalCert K (List K) where
  dom ys := ∃ xs, InState C i xs ∧ Exec B.insts xs ys
  margin ys := cget ys L.margin
  reserve := r
  terms := L.prices.length
  scale ys := cget ys L.scale
  price j ys := cget ys (L.prices.getD j 0)
  slack j ys := cget ys (L.slacks.getD j 0)
  scale_pos ys := fun ⟨xs, hx, hy⟩ => by
    have := ((box_sound h hB hx).claims ys hy ⟨i, L.scale, some 0, none, true⟩ (hL _ (List.mem_cons_self ..)) rfl).1 0 rfl
    simpa [inj_zero] using this
  price_nonneg ys := fun ⟨xs, hx, hy⟩ j hj => by
    have m : L.prices.getD j 0 ∈ L.prices := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
    have := ((box_sound h hB hx).claims ys hy ⟨i, L.prices.getD j 0, some 0, none, false⟩ (hL _ (List.mem_cons_of_mem _
      (List.mem_map.2 ⟨_, List.mem_append.2 (.inl m), rfl⟩))) rfl).1 0 rfl
    simpa [inj_zero] using this
  slack_nonneg ys := fun ⟨xs, hx, hy⟩ j hj => by
    rw [len] at hj
    have m : L.slacks.getD j 0 ∈ L.slacks := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
    have := ((box_sound h hB hx).claims ys hy ⟨i, L.slacks.getD j 0, some 0, none, false⟩ (hL _ (List.mem_cons_of_mem _
      (List.mem_map.2 ⟨_, List.mem_append.2 (.inr m), rfl⟩))) rfl).1 0 rfl
    simpa [inj_zero] using this
  identity ys := fun ⟨xs, hx, hy⟩ => id xs ys hx hy
end Soundness

/-! ### On single points the check is exact -/

section Points
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- The interval is the single value `x`. -/
def Exact (v : AVal) (x : K) : Prop := ∃ a, v.lo = some a ∧ v.hi = some a ∧ inj a = x

theorem con_exact (c : Rat) : Exact (con c) (inj (K := K) c) := ⟨c, rfl, rfl, rfl⟩

theorem tight_exact {ε : Nat → K} {N : Nat} {a : Rat} {f : Option (Rat × List Rat)}
    (h : Has ε N (tight (some a) (some a) f) (inj a)) : Exact (tight (some a) (some a) f) (inj (K := K) a) := by
  cases f with
  | none => exact ⟨a, rfl, rfl, rfl⟩
  | some f =>
    obtain ⟨c, l⟩ := f
    have p := inj_le.1 (h.1 _ rfl)
    have q := inj_le.1 (h.2.1 _ rfl)
    have p' := (le_maxO a (c - radius l)).1
    have q' := (minO_le a (c + radius l)).1
    exact ⟨a, congrArg some (by grind), congrArg some (by grind), rfl⟩

theorem scale_exact {ε : Nat → K} {N : Nat} {v : AVal} {x : K} (c : Rat) (hε : Small ε) (h : Has ε N v x)
    (e : Exact v x) : Exact (scale c v) (inj c * x) := by
  obtain ⟨a, l, u, rfl⟩ := e
  have s := scale_sound c hε h
  rw [← inj_mul] at s ⊢
  simp only [scale, l, u, scaleO] at s ⊢
  split at s
  · rename_i z; rw [z]
    have : (0 : Rat) * a = 0 := by grind
    simp only [ite_true, this]; exact con_exact 0
  · rename_i z
    simp only [z, ite_false]
    split at s <;> rename_i p <;> simp only [p, ite_true, ite_false] <;> exact tight_exact s

theorem add_exact {ε : Nat → K} {N : Nat} {u v : AVal} {x y : K} (hε : Small ε) (hu : Has ε N u x) (hv : Has ε N v y)
    (eu : Exact u x) (ev : Exact v y) : Exact (add u v) (x + y) := by
  obtain ⟨a, l, h, rfl⟩ := eu
  obtain ⟨b, l', h', rfl⟩ := ev
  have s := add_sound hε hu hv
  rw [← inj_add] at s ⊢
  simp only [add, l, l', h, h', add2] at s ⊢
  exact tight_exact s

theorem neg_exact {ε : Nat → K} {N : Nat} {v : AVal} {x : K} (hε : Small ε) (h : Has ε N v x) (e : Exact v x) :
    Exact (neg v) (-x) := by
  have := scale_exact (-1) hε h e
  rw [inj_neg, inj_one] at this
  have q : -(1 : K) * x = -x := by grind
  rw [q] at this; exact this

theorem isPoint_exact {v : AVal} {x : K} (e : Exact v x) : ∃ a, IsPoint v = some a ∧ inj a = x := by
  obtain ⟨a, l, h, rfl⟩ := e
  exact ⟨a, by simp [IsPoint, l, h], rfl⟩

theorem mul_exact {ε : Nat → K} {N : Nat} {s : Bool} {u v : AVal} {x y : K} (hε : Small ε) (hv : Has ε N v y)
    (eu : Exact u x) (ev : Exact v y) : Exact (mul N s u v) (x * y) := by
  obtain ⟨a, ha, rfl⟩ := isPoint_exact eu
  simp only [mul, ha]; exact scale_exact a hε hv ev

theorem inv_exact {ε : Nat → K} {N : Nat} {v : AVal} {x : K} (hε : Small ε) (h : Has ε N v x) (e : Exact v x)
    (nz : x ≠ 0) : ∃ w, inv N v = some w ∧ Exact w (1 / x) := by
  obtain ⟨a, l, u, rfl⟩ := e
  have a0 : a ≠ 0 := fun z => nz (by rw [z, inj_zero])
  have ap : apart v = true := by simp only [apart, l, u, Bool.or_eq_true, decide_eq_true_eq]; grind
  cases hf : v.form with
  | none =>
    refine ⟨⟨some (1 / a), some (1 / a), none⟩, by simp only [inv, ap, l, u, hf, ite_true], 1 / a, rfl, rfl, inj_recip a⟩
  | some f =>
    obtain ⟨c, m⟩ := f
    let w := tight (some (1 / a)) (some (1 / a)) (some ((((1 / a + 1 / maxO (some (a * a)) (a * a) * a) +
      (1 / a + 1 / maxO (some (a * a)) (a * a) * a)) / 2 - 1 / maxO (some (a * a)) (a * a) * c),
      addL (scaleL (-(1 / maxO (some (a * a)) (a * a))) m)
        (fresh N (((1 / a + 1 / maxO (some (a * a)) (a * a) * a) - (1 / a + 1 / maxO (some (a * a)) (a * a) * a)) / 2))))
    have hw : inv N v = some w := by simp only [inv, ap, l, u, hf, ite_true]; rfl
    obtain ⟨_, ε', _, s⟩ := inv_sound hε h hw
    rw [← inj_recip] at s ⊢
    exact ⟨w, hw, tight_exact s⟩

/-- An `input` with a one-point range is a constant; every other instruction is already deterministic. -/
def Fixed : Inst → Prop
  | .input lo hi => lo = hi
  | _ => True

theorem step_exact {ε : Nat → K} {N : Nat} {env : List AVal} {xs : List K} {i : Inst} (hε : Small ε) (h : Rep ε N env xs)
    (e : ∀ j, Exact (aget env j) (cget xs j)) (f : Fixed i) (d : ∀ a b, i = .div a b → cget xs b ≠ 0) :
    ∃ v x, step N env i = some v ∧ Val xs i x ∧ Exact v x := by
  cases i with
  | const c => exact ⟨_, _, rfl, rfl, con_exact c⟩
  | input lo hi =>
    have q : lo = hi := f
    subst q
    exact ⟨con lo, inj lo, by simp only [step, var, Rat.lt_irrefl, ite_false, ite_true], ⟨Std.le_refl _, Std.le_refl _⟩, con_exact lo⟩
  | neg a => exact ⟨_, _, rfl, rfl, neg_exact hε (rep_get h a) (e a)⟩
  | add a b => exact ⟨_, _, rfl, rfl, add_exact hε (rep_get h a) (rep_get h b) (e a) (e b)⟩
  | sub a b =>
    have := add_exact hε (rep_get h a) (neg_sound hε (rep_get h b)) (e a) (neg_exact hε (rep_get h b) (e b))
    exact ⟨_, _, rfl, rfl, by have q : cget xs a - cget xs b = cget xs a + -cget xs b := by grind
                              rw [q]; exact this⟩
  | mul a b => exact ⟨_, _, rfl, rfl, mul_exact hε (rep_get h b) (e a) (e b)⟩
  | div a b =>
    obtain ⟨w, hw, ew⟩ := inv_exact hε (rep_get h b) (e b) (d a b rfl)
    obtain ⟨_, ε', e', r⟩ := inv_sound hε (rep_get h b) hw
    refine ⟨mul (N + 1) false (aget env a) w, _, by simp only [step, hw], rfl, ?_⟩
    have q : cget xs a / cget xs b = cget xs a * (1 / cget xs b) := by grind
    rw [q]; exact mul_exact e'.1 r (e a) ew

theorem aget_snoc (env : List AVal) (v : AVal) (j : Nat) :
    aget (env ++ [v]) j = if j = env.length then v else aget env j := by
  simp only [aget, List.getD_eq_getElem?_getD, List.getElem?_append]
  split <;> split <;> rename_i a b
  · omega
  · rfl
  · subst b; simp
  · have : env.length < j := by omega
    rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem cget_snoc (env : List K) (v : K) (j : Nat) :
    cget (env ++ [v]) j = if j = env.length then v else cget env j := by
  simp only [cget, List.getD_eq_getElem?_getD, List.getElem?_append]
  split <;> split <;> rename_i a b
  · omega
  · rfl
  · subst b; simp
  · have : env.length < j := by omega
    rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem rep_length {ε : Nat → K} {N : Nat} {vs : List AVal} {xs : List K} (h : Rep ε N vs xs) : vs.length = xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem run_exact : ∀ {is : List Inst} {ε : Nat → K} {N : Nat} {env : List AVal} {xs : List K}, Small ε → Rep ε N env xs →
    (∀ j, Exact (aget env j) (cget xs j)) → (∀ i, i ∈ is → Fixed i) → Defined is xs →
    ∃ M out ys, run is N env = some (M, out) ∧ Exec is xs ys ∧ ∀ j, Exact (aget out j) (cget ys j)
  | [], _, N, env, xs, _, _, e, _, _ => ⟨N, env, xs, rfl, rfl, e⟩
  | i :: is, ε, N, env, xs, hε, h, e, f, d => by
    obtain ⟨v, x, hs, hv, ev⟩ := step_exact hε h e (f i (List.mem_cons_self ..)) d.1
    obtain ⟨ε', e', r⟩ := (step_sound hε h hs).2 x hv
    obtain ⟨M, out, ys, hr, hy, eo⟩ := run_exact (is := is) e'.1 (rep_snoc (rep_mono h (Nat.le_add_right _ _) e'.2) r)
      (fun j => by
        rw [aget_snoc, cget_snoc, rep_length h]; split
        · exact ev
        · exact e j) (fun k hk => f k (List.mem_cons_of_mem _ hk)) (d.2 x hv)
    exact ⟨M, out, ys, by simp only [run, hs]; exact hr, ⟨x, hv, hy⟩, eo⟩

theorem inside_exact {v : AVal} {x : K} {lo hi : Option Rat} {s : Bool} (e : Exact v x) (w : Within lo hi s x) :
    inside v lo hi s = true := by
  obtain ⟨a, l, h, rfl⟩ := e
  simp only [inside, l, h, Bool.and_eq_true]
  constructor
  · cases lo with
    | none => rfl
    | some b =>
      have := w.1 b rfl
      cases s <;> simp only [Bool.false_eq_true, ite_true, ite_false, decide_eq_true_eq] at this ⊢
      · exact inj_le.1 this
      · exact inj_lt.1 this
  · cases hi with
    | none => rfl
    | some b =>
      have := w.2 b rfl
      cases s <;> simp only [Bool.false_eq_true, ite_true, ite_false, decide_eq_true_eq] at this ⊢
      · exact inj_le.1 this
      · exact inj_lt.1 this

/-- The box that holds one rational point. -/
def pointBox (pt : List Rat) : Box := pt.map fun a => (some a, some a)
/-- One block, one point, some claims. -/
def witness (is : List Inst) (pt : List Rat) (qs : List Claim) : Cert :=
  ⟨[⟨is, [], false⟩], pointBox pt, [some (pointBox pt, [])], qs⟩

theorem inBox_point : ∀ pt : List Rat, InBox (pointBox pt) (pt.map (inj (K := K)))
  | [] => trivial
  | a :: pt => ⟨fun b h => by cases h; exact Std.le_refl _, fun b h => by cases h; exact Std.le_refl _, inBox_point pt⟩
theorem enter_point : ∀ (pt : List Rat) (N : Nat), enter N (pointBox pt) = some (N + pt.length, pt.map con)
  | [], _ => rfl
  | a :: pt, N => by
    have := enter_point pt (N + 1)
    simp only [pointBox] at this
    simp only [pointBox, List.map_cons, enter, var, Rat.lt_irrefl, ite_false, ite_true, this, List.length_cons]
    rw [show N + 1 + pt.length = N + (pt.length + 1) by omega]
theorem cells_point : ∀ pt : List Rat, cells (pointBox pt) [] = [pointBox pt]
  | [] => rfl
  | a :: pt => by
    have := cells_point pt
    simp only [pointBox] at this
    simp [pointBox, cells, pieces, this]
theorem inside_con (a : Rat) : inside (con a) (some a) (some a) false = true := by
  simp [inside, con]
theorem allInside_point : ∀ pt : List Rat, allInside (pt.map con) (pointBox pt) = true
  | [] => rfl
  | a :: pt => by
    have := allInside_point pt
    simp only [pointBox] at this
    simp only [pointBox, List.map_cons, allInside, inside_con, this, Bool.and_self]
theorem rep_point : ∀ pt : List Rat, Rep (fun _ => (0 : K)) 0 (pt.map con) (pt.map inj)
  | [] => .nil
  | a :: pt => .cons (con_sound _ _ a) (rep_point pt)
theorem exact_point : ∀ (pt : List Rat) (j : Nat), Exact (aget (pt.map con) j) (cget (pt.map (inj (K := K))) j)
  | [], j => ⟨0, by simp [aget, con], by simp [aget, con], by simp [cget, inj_zero]⟩
  | a :: pt, 0 => con_exact a
  | a :: pt, j + 1 => exact_point pt j

/-- **On a point the verdict is the truth.** For a fixed program and a rational point, acceptance is
equivalent to: nothing divides by zero and every claim holds. So a tampered witness is rejected exactly
when the tampering breaks a claim. -/
theorem witness_iff {is : List Inst} {pt : List Rat} {qs : List Claim} (f : ∀ i, i ∈ is → Fixed i)
    (hq : ∀ q, q ∈ qs → q.block = 0) :
    check (witness is pt qs) = true ↔ Defined is (pt.map (inj (K := K))) ∧
      ∀ ys, Exec is (pt.map (inj (K := K))) ys → ∀ q, q ∈ qs → q.Holds ys := by
  constructor
  · intro h
    have g := box_sound (K := K) h (i := 0) (B := ⟨is, [], false⟩) rfl (xs := pt.map inj) ⟨_, _, rfl, inBox_point pt⟩
    exact ⟨g.defined, fun ys hy q m => g.claims ys hy q m (hq q m)⟩
  · rintro ⟨d, c⟩
    obtain ⟨M, out, ys, hr, hy, eo⟩ := run_exact small_zero (rep_mono (rep_point (K := K) pt) (Nat.zero_le (0 + pt.length))
      fun _ _ => rfl) (exact_point pt) f d
    simp only [check, Bool.and_eq_true]
    refine ⟨?_, ?_, ?_⟩
    · simp only [preOK, witness, enter_point, lands, List.getElem?_cons_zero]; exact allInside_point pt
    · simp only [witness, blocksOK, blockOK, List.getElem?_cons_zero, cells_point, Bool.and_true, Bool.not_false,
        Bool.true_and, List.all_cons, List.all_nil]
      simp only [cellOK, enter_point, hr, List.all_nil, Bool.true_and, List.all_eq_true]
      intro q m
      simp only [hq q m, bne_self_eq_false, Bool.false_or]
      exact inside_exact (eo q.reg) (c ys hy q m)
    · simp only [claimsOK, List.all_eq_true]
      intro q m
      rw [hq q m]; rfl
/-- Rejection of a point certificate always has a concrete culprit. -/
theorem witness_rejected_iff {is : List Inst} {pt : List Rat} {qs : List Claim} (f : ∀ i, i ∈ is → Fixed i)
    (hq : ∀ q, q ∈ qs → q.block = 0) :
    check (witness is pt qs) = false ↔ ¬Defined is (pt.map (inj (K := K))) ∨
      ∃ ys, Exec is (pt.map (inj (K := K))) ys ∧ ∃ q, q ∈ qs ∧ ¬q.Holds ys := by
  rw [← Bool.not_eq_true, witness_iff (K := K) f hq]
  constructor
  · intro h
    refine Classical.byContradiction fun k => h ⟨Classical.byContradiction fun d => k (.inl d), fun ys hy q m => ?_⟩
    exact Classical.byContradiction fun b => k (.inr ⟨ys, hy, q, m, b⟩)
  · rintro (h | ⟨ys, hy, q, m, b⟩) ⟨d, c⟩
    · exact h d
    · exact b (c ys hy q m)
end Points
end IR
end UniversalCertUnification
