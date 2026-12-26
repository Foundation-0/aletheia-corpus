1. **Theorem.** Fix \(k,m\ge2\) and \(m\) distinct rational contrasts.
2. Allow affine signed conductances \(g_e(x)=a_e+xb_e\), with \(a_e,b_e\in\mathbb Q\).
3. Require invertible interior Kirchhoff matrices at every observation.
4. Every tuple of symmetric rational \(k\)-terminal responses with zero row sums is realisable.
5. The exact worst-case vertex count is \(\boxed{V(k,m)=k+(k-1)(m-2)}\).
6. Write \(d=k-1\) and \(q=m-2\).
7. Removing the affine chord through two observations leaves \(q\) symmetric matrix constraints.
8. Rational Cauchy interpolation and simultaneous rank-one elimination solve them using \(dq\) cells.
9. Each cell contributes \((x-a)(x-b)wuu^\top/(x-p)\) through an explicit Schur complement.
10. The lower witness has \(Y(s)=0\) at \(m-1\) contrasts and \(Y(b)=I_d\).
11. Its harmonic lifts belong to distinct eigenspaces and force \(d+r\ge d(m-1)\).
12. Prescribed diagonal pole multiplicities are universal exactly when \(\sum_p\min(c(p),d)\ge dq\).
13. The obstruction persists for strictly positive individual response matrices after an affine shift.
14. **Novelty.** The prescribed-pole classification is a candidate original result. Literature priority remains open.
15. **Lean.** The algebraic module passed Lean 4.33-development WebAssembly elaboration. Native 4.36.0 replay remains outstanding.

```lean
import Init
set_option maxHeartbeats 1000000
namespace Ports
abbrev Q := Rat
abbrev R := List Q
def C : R → (Q → Q) → Q → Q
  | [], _, _ => 0
  | p::ps, f, x => f p / (x-p) + C ps f x

def Grid (s p : R) :=
  s.Nodup ∧ p.Nodup ∧ s.length = p.length ∧ ∀ x ∈ s, x ∉ p

theorem frac (a b t x z : Q) (h : b ≠ t) (h1 : x ≠ t) (h2 : x ≠ b) :
    (x-a)*(z/(x-t))/(x-b) =
    ((t-a)*z/(t-b))/(x-t) + (b-a)*(z/(b-t))/(x-b) := by grind

theorem interp (s p : R) (g : Grid s p) :
    ∃ F : (Q → Q) → Q → Q, ∀ f, ∀ x ∈ s, C p (F f) x = f x := by
  induction s generalizing p with
  | nil => exact ⟨id, by simp⟩
  | cons a s ih =>
    obtain ⟨hs,hp,hl,hd⟩ := g
    cases p with
    | nil => simp at hl
    | cons b p =>
      simp only [List.nodup_cons, List.length_cons, Nat.succ.injEq] at hs hp hl
      simp only [List.mem_cons, not_or] at hd
      obtain ⟨G,H⟩ := ih p ⟨hs.2,hp.2,hl,fun x h => (hd x (.inr h)).2⟩
      let Rf := fun (f : Q → Q) x => ((x-b)*f x - (a-b)*f a)/(x-a)
      refine ⟨fun f t => if t = b then (a-b)*f a + (b-a)*C p (G (Rf f)) b
                else (t-a)*G (Rf f) t/(t-b), ?_⟩
      intro f
      let v := G (Rf f)
      let w := fun t => (t-a)*v t/(t-b)
      let u := fun t => if t = b then (a-b)*f a + (b-a)*C p v b else w t
      have decomp (l : R) (h : b ∉ l) (x : Q) (hx : x ∉ l) (hxb : x ≠ b) :
          C l u x + (b-a)*C l v b/(x-b) = (x-a)*C l v x/(x-b) := by
        induction l with
        | nil => simp [C, Rat.div_def, Rat.add_zero]
        | cons t l il =>
          simp only [List.mem_cons, not_or] at h hx
          have e := il h.2 hx.2
          have ht := h.1
          have xt := hx.1
          simp only [C, show u t = (t-a)*v t/(t-b) from if_neg (Ne.symm ht)]
          have E := frac a b t x (v t) ht xt hxb
          grind only
      intro x hx
      change C (b::p) u x = f x
      obtain ⟨xb,xp⟩ := hd x (List.mem_cons.mp hx)
      have E := decomp p hp.1 x xp xb
      rw [C, show u b = (a-b)*f a + (b-a)*C p v b from if_pos rfl]
      rcases List.mem_cons.mp hx with rfl | h
      · grind only
      · have Hx : C p v x = ((x-b)*f x - (a-b)*f a)/(x-a) := H (Rf f) x h
        have xa : x ≠ a := by exact fun e => hs.1 (e ▸ h)
        grind only

abbrev Mat (I : Type) := I → I → Q
def Sym {I} (M : Q → Mat I) := ∀ p i j, M p i j = M p j i
def layer {I} (p : R) (N : Q → Mat I) (x : Q) (i j : I) :=
  C p (fun t => N t i j) x
def atom {I} (w : Q → Q) (u : Q → I → Q) (t : Q) (i j : I) :=
  w t * u t i * u t j

inductive Fit {I : Type} (s : R) : List R → (Q → Mat I) → Prop
  | nil {M} (h : ∀ x ∈ s, ∀ i j, M x i j = 0) : Fit s [] M
  | step {p ps M N} (w : Q → Q) (u : Q → I → Q)
      (tail : Fit s ps N)
      (h : ∀ x ∈ s, ∀ i j, M x i j = layer p (atom w u) x i j + N x i j) :
      Fit s (p::ps) M

variable {I J : Type}
def mix (T : J → (I → Q) → Q) (M : Mat I) (i j : J) :=
  T i (fun a => T j (M a))

theorem changeBasis (T : J → (I → Q) → Q)
    (lin : ∀ i (f g : I → Q) (a : Q), T i (fun k => a*f k + g k) = a*T i f + T i g)
    {s ps M} (h : Fit s ps M) :
    Fit s ps (fun x => mix T (M x)) := by
  have zero (i) : T i (fun _ => 0) = 0 := by
    have e := lin i (fun _ => 0) (fun _ => 0) 1
    simp only [Rat.one_mul, Rat.add_zero] at e
    grind only
  have add (i) (f g : I → Q) : T i (fun k => f k + g k) = T i f + T i g := by
    simpa only [Rat.one_mul] using lin i f g 1
  have mul (i) (f : I → Q) (a : Q) : T i (fun k => a*f k) = a*T i f := by
    simpa only [zero, Rat.add_zero] using lin i f (fun _ => 0) a
  have move (i) (p : R) (x) (f : Q → I → Q) :
      T i (fun k => C p (fun t => f t k) x) = C p (fun t => T i (f t)) x := by
    induction p with
    | nil => exact zero i
    | cons b p ih =>
      have d (z : Q) : z / (x-b) = (x-b)⁻¹*z := Rat.mul_comm _ _
      simp only [C, d, add, mul, ih]
  induction h with
  | nil h =>
    apply Fit.nil
    intro x hx i j
    simp only [mix, show _ = (fun _ _ => (0:Q)) from funext (fun i => funext (h x hx i)), zero]
  | @step p ps M N w u tail h ih =>
    refine Fit.step w (fun t i => T i (u t)) ih ?_
    intro x hx i j
    have he : M x = fun a b => layer p (atom w u) x a b + N x a b :=
      funext (fun a => funext (h x hx a))
    have factor (t : Q) (a : I) : w t * u t a * T j (u t) = (w t * T j (u t)) * u t a := by grind only
    have swap (t : Q) : w t * T j (u t) * T i (u t) = w t * T i (u t) * T j (u t) := by grind only
    simp only [he, mix, layer, atom, add, move, mul, factor, swap]

def sh (j : I) (r : Q) : Option I → (Option I → Q) → Q
  | none, f => r*f (some j) + f none
  | some i, f => f (some i)

def shear (j : I) (r : Q) (N : Q → Mat (Option I)) (p : Q) :=
  mix (sh j r) (N p)

def Good (l : R) (N : Q → Mat (Option I)) :=
  ∀ p ∈ l, N p none none = 0 → ∀ i j, N p i j = 0

def Often (P : Nat → Prop) := ∀ k : Nat, ∃ n : Nat, k ≤ n ∧ P n

theorem avoid {P} (hP : Often P) (a b c : Q) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    Often (fun n => P n ∧ (n:Q)*(n*c+b)+a ≠ 0) := by
  intro m
  obtain ⟨i, mi, pi⟩ := hP m
  obtain ⟨j, ij, pj⟩ := hP (i+1)
  obtain ⟨k, jk, pk⟩ := hP (j+1)
  by_cases hi : (i:Q)*(i*c+b)+a = 0
  · by_cases hj : (j:Q)*(j*c+b)+a = 0
    · refine ⟨k,by omega,pk,?_⟩
      have x : (i:Q) ≠ j := fun eq => by have := Rat.natCast_inj.mp eq; omega
      have y : (j:Q) ≠ k := fun eq => by have := Rat.natCast_inj.mp eq; omega
      have z : (i:Q) ≠ k := fun eq => by have := Rat.natCast_inj.mp eq; omega
      grind
    · exact ⟨j,by omega,pj,hj⟩
  · exact ⟨i,mi,pi,hi⟩

theorem keep (l : R) (N : Q → Mat (Option I)) (h : Good l N) (j : I) :
    Often (fun n => Good l (shear j n N)) := by
  induction l with
  | nil => exact fun k => ⟨k,Nat.le_refl k,by simp [Good]⟩
  | cons p l ih =>
    have K := ih (fun t ht => h t (by simp [ht]))
    intro m
    by_cases e : N p none none = 0
    · have Z := h p (by simp) e
      obtain ⟨n,hn,gn⟩ := K m
      refine ⟨n,hn,fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · intro _ i b
        cases i <;> cases b <;> simp [shear, mix, sh, Z, Rat.add_zero]
      · exact gn t ht
    · obtain ⟨n,hn,gn,hm⟩ := avoid K (N p none none)
        (N p (some j) none + N p none (some j)) (N p (some j) (some j)) (.inl e) m
      refine ⟨n,hn,fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · intro E
        exfalso
        apply hm
        simp only [shear, mix, sh] at E
        grind only
      · exact gn t ht

theorem pivot (L : List (Option I)) (allL : ∀ i, i ∈ L) (W : (Q → Mat (Option I)) → Prop)
    (back : ∀ N j r, W (shear j r N) → W N) (l : R)
    (finish : ∀ N, Sym N → Good l N → W N) :
    ∀ N, Sym N → W N := by
  have sy (N : Q → Mat (Option I)) (h : Sym N) (j r) : Sym (shear j r N) := by
    intro p a b
    cases a <;> cases b <;> simp only [shear,mix,sh] <;> grind [Sym]
  induction l with
  | nil => exact fun N h => finish N h (by simp [Good])
  | cons p l ih =>
    apply ih
    intro N h g
    have done' (A : Q → Mat (Option I)) (sA : Sym A) (gA : Good l A)
        (j : I) (nz : A p none (some j) ≠ 0) : W A := by
      obtain ⟨n,_,gn,hm⟩ := avoid (keep l A gA j) (A p none none) (A p (some j) none + A p none (some j))
        (A p (some j) (some j)) (.inr (.inl (by rw [sA p (some j) none]; grind only))) 0
      apply back A j n
      apply finish _ (sy A sA _ _)
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · intro E
        exfalso
        apply hm
        simp only [shear, mix, sh] at E
        grind only
      · exact gn t ht
    by_cases z : ∃ i ∈ L, ∃ j ∈ L, N p i j ≠ 0
    case neg =>
      apply finish _ h
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact fun _ i j => Decidable.byContradiction (fun ne => z ⟨i,allL i,j,allL j,ne⟩)
      · exact g t ht
    by_cases b : N p none none = 0
    · obtain ⟨i,_,j,_,hj⟩ := z
      cases i with
      | none =>
        cases j with
        | none => contradiction
        | some j => exact done' N h g j hj
      | some i =>
        cases j with
        | none => exact done' N h g i (by rw [h]; exact hj)
        | some j =>
          obtain ⟨n,_,gn,hm⟩ := avoid (keep l N g i) (N p none (some j)) (N p (some i) (some j)) 0 (.inr (.inl hj)) 0
          apply back N i n
          apply done' _ (sy N h _ _) gn j
          simpa only [shear,mix,sh,Rat.mul_zero,Rat.zero_add] using hm
    · apply finish _ h
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact fun e => False.elim (b e)
      · exact g t ht

def D : Nat → Type
  | 0 => Empty
  | n+1 => Option (D n)

theorem enumD (n : Nat) : ∃ l : List (D n), ∀ i, i ∈ l := by
  induction n with
  | zero => exact ⟨[],fun i => nomatch (i : Empty)⟩
  | succ n ih =>
    obtain ⟨l,h⟩ := ih
    refine ⟨none :: l.map some,?_⟩
    intro i
    change Option (D n) at i
    cases i <;> simp [h]

theorem peel (L : List (Option I)) (allL : ∀ i, i ∈ L) (s p : R) (ps : List R)
    (recFit : ∀ M : Q → Mat I, Sym M → Fit s ps M) (N : Q → Mat (Option I)) (h : Sym N) :
    Fit s (p::ps) (layer p N) := by
  refine pivot L allL (fun A => Fit s (p::ps) (layer p A)) ?_ p ?_ N h
  · intro A j r ha
    have u := changeBasis (sh j (-r)) (by
      intro i f g a
      cases i <;> simp only [sh] <;> grind only) ha
    have rev : (fun x => mix (sh j (-r)) (layer p (shear j r A) x)) = layer p A := by
      funext x i k
      clear ha u
      induction p with
      | nil => cases i <;> cases k <;> simp [mix,sh,layer,C,Rat.add_zero]
      | cons b l ih =>
        cases i <;> cases k <;> simp only [mix,sh,layer,C,shear] at ih ⊢ <;> grind only
    rw [rev] at u
    exact u
  · intro A sy g
    let w := fun t => (A t none none)⁻¹
    let u := fun t => A t none
    let B := fun t (i j : I) =>
      A t (some i) (some j) - atom w u t (some i) (some j)
    have sb : Sym B := by
      intro t i j
      simp only [B, atom]
      rw [sy t (some i) (some j)]
      grind only
    let pad : Option I → (I → Q) → Q := fun i f => match i with
      | none => 0
      | some a => f a
    have r := changeBasis pad (by
      intro i f v a
      cases i <;> simp [pad,Rat.add_zero]) (recFit (layer p B) (by
        intro x i j
        unfold layer
        rw [show (fun t => B t i j) = (fun t => B t j i) from funext (fun t => sb t i j)]))
    refine Fit.step w u r ?_
    intro x _ i j
    have eq (t) (ht : t ∈ p) :
        A t i j = atom w u t i j + mix pad (B t) i j := by
      by_cases e : A t none none = 0
      · have z := g t ht e
        cases i <;> cases j <;> simp [mix,pad,B,atom,u,z,Rat.add_zero,Rat.sub_self]
      · cases i <;> cases j <;> simp only [mix,pad,B,atom,u,w] <;> grind [Sym]
    have aux (l : R) (hl : ∀ t ∈ l, t ∈ p) :
        layer l A x i j = layer l (atom w u) x i j + mix pad (layer l B x) i j := by
      induction l with
      | nil => cases i <;> cases j <;> simp [mix,pad,layer,C,Rat.add_zero]
      | cons t l ih =>
        have E := eq t (hl t (by simp))
        have H := ih (fun b hb => hl b (by simp [hb]))
        cases i <;> cases j <;> simp only [layer,C,mix,pad] at E H ⊢ <;> grind only
    exact aux p (fun _ e => e)

theorem synthesis (s : R) (ps : List R) (hg : ∀ p ∈ ps, Grid s p)
    (M : Q → Mat (D ps.length)) (h : Sym M) : Fit s ps M := by
  induction ps with
  | nil =>
    apply Fit.nil
    intro x _ i
    exact nomatch (i : Empty)
  | cons p ps ih =>
    have g := hg p (by simp)
    obtain ⟨F,hF⟩ := interp s p g
    let A := fun t i j => F (fun x => M x i j) t
    have sy : Sym A := by
      intro t i j
      unfold A
      rw [show (fun x => M x i j) = (fun x => M x j i) from funext (fun x => h x i j)]
    obtain ⟨L,allL⟩ := enumD (ps.length+1)
    have u := peel L allL s p ps (I := D ps.length)
      (ih (fun t ht => hg t (by simp [ht]))) A sy
    cases u with
    | step w v tail e =>
      apply Fit.step w v tail
      intro x hx i j
      exact (hF (fun y => M y i j) x hx).symm.trans (e x hx i j)

def chord {I} (Y : Q → Mat I) (a b x : Q) (i j : I) :=
  Y a i j + (x-a)*((Y b i j - Y a i j)/(b-a))

theorem upper (s : R) (ps : List R) (g : ∀ p ∈ ps, Grid s p)
    (a b : Q) (ab : a ≠ b) (ha : a ∉ s) (hb : b ∉ s)
    (Y : Q → Mat (D ps.length)) (sy : Sym Y) :
    ∃ M, Fit s ps M ∧ ∀ x ∈ a::b::s, ∀ i j,
      Y x i j = chord Y a b x i j + (x-a)*(x-b)*M x i j := by
  let M := fun x i j => (Y x i j - chord Y a b x i j)/((x-a)*(x-b))
  refine ⟨M, synthesis s ps g M ?_, ?_⟩
  · intro x i j
    simp only [M,chord,sy x i j,sy a i j,sy b i j]
  · intro x hx i j
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · unfold M chord
      grind only
    · unfold M chord
      grind only
    · have xa : x ≠ a := fun e => ha (e ▸ hx)
      have xb : x ≠ b := fun e => hb (e ▸ hx)
      unfold M
      grind

theorem cell (a b p x w u v : Q) (ha : p ≠ a) (hb : p ≠ b) (h : x ≠ p) (hw : w ≠ 0) :
    -(w*(p-a)*(p-b))*(x-p) ≠ 0 ∧
    (x-a)*(x-b)*(w*u*v/(x-p)) =
    (x+p-a-b)*w*u*v - (-(w*(p-a)*(p-b))*u)*(-(w*(p-a)*(p-b))*v) /
      (-(w*(p-a)*(p-b))*(x-p)) := by
  refine ⟨by grind, ?_⟩
  have e (z : Q) : z*u*(z*v)/(z*(x-p)) = z*u*v/(x-p) := by
    by_cases hz : z = 0 <;> grind
  rw [e]
  grind

abbrev V := Nat → Q
abbrev Idx := Q × Nat
def axpy (t : Q) (v w : V) : V := fun j => t*v j + w j
def Lin (f : V → Q) := ∀ t v w, f (axpy t v w) = t*f v + f w

theorem count (n : Nat) (l : List Idx) (nd : l.Nodup) (v : Idx → V)
    (supp : ∀ i ∈ l, ∀ j, n ≤ j → v i j = 0)
    (sel : ∀ i ∈ l, ∃ f, Lin f ∧ f (v i) = 1 ∧ ∀ k ∈ l, i ≠ k → f (v k) = 0) :
    l.length ≤ n := by
  induction n generalizing l v with
  | zero =>
    cases l with
    | nil => exact Nat.le_refl _
    | cons i l =>
      obtain ⟨f,hf,h1,_⟩ := sel i (by simp)
      have e : axpy 1 (v i) (v i) = v i := by
        funext j
        simp [axpy,supp i (by simp) j (Nat.zero_le j),Rat.add_zero]
      have h := hf 1 (v i) (v i)
      rw [e,h1] at h
      grind only
  | succ n ih =>
    by_cases e : ∃ i ∈ l, v i n ≠ 0
    · obtain ⟨i,hi,hn⟩ := e
      let w := fun k => axpy (-(v k n)/v i n) (v i) (v k)
      have b := ih (l.erase i) (nd.erase i) w (by
        intro k hk j hj
        have kl := List.mem_of_mem_erase hk
        unfold w axpy
        by_cases eq : n = j
        · subst j
          rw [Rat.div_mul_cancel hn, Rat.neg_add_cancel]
        · rw [supp i hi j (by omega), supp k kl j (by omega), Rat.mul_zero, Rat.add_zero])
        (by
          intro k hk
          have kl := List.mem_of_mem_erase hk
          obtain ⟨f,hf,h1,h0⟩ := sel k kl
          have z := h0 i hi (fun E => nd.not_mem_erase (E ▸ hk))
          refine ⟨f,hf,?_,?_⟩
          all_goals unfold Lin at hf
          · simp only [w,hf,z,Rat.mul_zero,Rat.zero_add,h1]
          · intro j hj ne
            simp only [w,hf,z,Rat.mul_zero,Rat.zero_add,h0 j (List.mem_of_mem_erase hj) ne])
      rw [List.length_erase_of_mem hi] at b
      omega
    · refine Nat.le.step (ih l nd v ?_ sel)
      intro i hi j hj
      by_cases h : n = j
      · subst j
        exact Decidable.byContradiction (fun z => e ⟨i,hi,z⟩)
      · exact supp i hi j (by omega)

def gridRows (s : R) (d : Nat) : List Idx :=
  s.flatMap (fun t => (List.range d).map (fun j => (t,j)))

theorem rows (s : R) (d : Nat) (h : s.Nodup) :
    (gridRows s d).Nodup ∧ (gridRows s d).length = s.length*d := by
  induction s with
  | nil => simp [gridRows]
  | cons a s ih =>
    obtain ⟨ha,hs⟩ := List.nodup_cons.mp h
    obtain ⟨nd,len⟩ := ih hs
    change (((List.range d).map (fun j => (a,j))) ++ gridRows s d).Nodup ∧ _
    constructor
    · apply List.nodup_append.mpr
      refine ⟨List.Pairwise.map _ (fun i j ne eq => ne (congrArg Prod.snd eq))
        List.nodup_range, nd, ?_⟩
      simp only [gridRows,List.mem_map,List.mem_flatMap]
      grind
    · simp [gridRows] at len ⊢
      rw [len,Nat.add_mul]
      omega

theorem lower (d r : Nat) (s : R) (nd : s.Nodup) (b : Q) (hb : b ∉ s)
    (v : Idx → V) (A B : V → V)
    (reg : ∀ f, Lin f → ∃ g, Lin g ∧ Lin (fun u => g (B u)) ∧
      ∀ u : V, (∀ j, d+r ≤ j → u j = 0) → g (A u) = f u)
    (supp : ∀ i ∈ gridRows s d, ∀ j, d+r ≤ j → v i j = 0)
    (pin : ∀ i ∈ gridRows s d, ∀ j, j < d → v i j = if j = i.2 then 1 else 0)
    (ker : ∀ i ∈ gridRows s d, A (v i) = axpy (b-i.1) (B (v i)) (fun _ => 0)) :
    s.length*d ≤ d+r := by
  obtain ⟨hn,hl⟩ := rows s d nd
  rw [← hl]
  apply count _ _ hn v supp
  intro i hi
  have mem : i.1 ∈ s ∧ i.2 < d := by
    simp only [gridRows,List.mem_flatMap,List.mem_map,List.mem_range] at hi
    grind
  have bi : b ≠ i.1 := fun e => hb (e.symm ▸ mem.1)
  have sep (l : List Idx) :
      ∃ f, Lin f ∧ f (v i) = 1 ∧
        ∀ k ∈ gridRows s d, (i.2 ≠ k.2 ∨ (k ∈ l ∧ i ≠ k)) → f (v k) = 0 := by
    induction l with
    | nil =>
      refine ⟨fun u => u i.2, fun _ _ _ => rfl, by simp [pin i hi _ mem.2], ?_⟩
      intro k hk ne
      simp at ne
      simp [pin k hk _ mem.2,ne]
    | cons a l ih =>
      obtain ⟨f,hf,one,z⟩ := ih
      by_cases e : i.1 = a.1
      · refine ⟨f,hf,one,fun k hk h => z k hk ?_⟩
        simp only [List.mem_cons] at h
        grind
      obtain ⟨g,hg,hB,hA⟩ := reg f hf
      let F := fun u => (b-i.1)/(i.1-a.1) * ((b-a.1)*g (B u)-f u)
      have rel (k) (hk : k ∈ gridRows s d) : f (v k) = (b-k.1)*g (B (v k)) := by
        have h := hA (v k) (supp k hk)
        have zz := hg 1 (fun _ => 0) (fun _ => 0)
        have E : axpy 1 (fun _ => 0) (fun _ => 0) = fun _ => 0 :=
          funext (fun _ => by simp [axpy,Rat.add_zero])
        rw [E] at zz
        rw [ker k hk,hg] at h
        grind only
      refine ⟨F, ?_, ?_, ?_⟩
      · intro t u w
        have H := hB t u w
        unfold F
        rw [hf]
        grind only
      · have h := rel i hi
        unfold F
        grind only
      · intro k hk H
        have h := rel k hk
        by_cases ka : k.1 = a.1
        · unfold F
          grind only
        have hk' : k.1 ∈ s := by
          simp only [gridRows,List.mem_flatMap,List.mem_map] at hk
          grind
        have bk : b ≠ k.1 := fun u => hb (u.symm ▸ hk')
        have Z := z k hk (by simp only [List.mem_cons] at H; grind only)
        unfold F
        grind
  obtain ⟨f,hf,h1,h0⟩ := sep (gridRows s d)
  exact ⟨f,hf,h1,fun k hk ne => h0 k hk (.inr ⟨hk,ne⟩)⟩

end Ports
```