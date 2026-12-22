import re,sys
h=open('head.lean').read(); mid=open('mid.lean').read()
mid=mid.replace("  rw [hf] at ht; exact ht","  rw [hf] at ht; exact ht.symm")
mid=mid.replace("(ins s Sp (ins s I I)) O) (run","(ins s Sp (s :: ins s I I)) O) (run")
mid=mid.replace("(ins_sound B s I I (fun j hj => hU s j e (hI j hj)) hI)) hO h1","(fun a ha => by\n            cases ha with\n            | head => exact e\n            | tail _ ha => exact ins_sound B s I I (fun j hj => hU s j e (hI j hj)) hI a ha)) hO h1")
mid=mid[:mid.index("/-- Joiners: every")]
mid=re.sub(r"/-- Joins of generators, given.*?(?=def upTo)","",mid,flags=re.S)
mid+='''/-- Every listed joiner is a generator or a join p ||| g of earlier joiners. -/
def spOk (A : List Nat) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | t :: q => and (or (el t.1 A) (and (Nat.beq t.1 (t.2.1 ||| t.2.2))
      (and (el t.2.2 A) (or (el t.2.1 A) (el t.2.1 (q.map (·.1))))))) (spOk A q)

theorem sp_sound (A : List Nat) (P : Nat → Prop) (hA : ∀ g, g ∈ A → P g)
    (hP : ∀ a b, P a → P b → P (a ||| b)) : ∀ q, spOk A q = true → ∀ j, j ∈ q.map (·.1) → P j
  | [], _, _, h => nomatch h
  | t :: q, h, j, hj => by
    have ⟨h1, h2⟩ := and_t h
    have ih := sp_sound A P hA hP q h2
    cases hj with
    | tail _ hj => exact ih j hj
    | head =>
      cases or_t h1 with
      | inl h => exact hA _ (el_mem h)
      | inr h =>
        have ⟨h3, h4⟩ := and_t h
        have ⟨h5, h6⟩ := and_t h4
        show P t.1
        rw [Nat.eq_of_beq_eq_true h3]
        refine hP _ _ ?_ (hA _ (el_mem h5))
        cases or_t h6 with
        | inl h => exact hA _ (el_mem h)
        | inr h => exact ih _ (el_mem h)

def certOk (m : Nat) (ws A : List Nat) (sp fl r1 r2 : Rows) (c : Ct) : Bool :=
  and (Nat.ble 1 (wsum ws)) (and (spOk A sp) (and (eqL (r1.map (·.1)) (full m)) (and (eqL (r2.map (·.1)) (full m))
    (and (rowOk ws (wsum ws) fl r1) (and (rowOk ws (wsum ws) [] r2) (and (flOk (sp.map (·.1)) (r1.map (·.1)) fl)
      (run (sp.map (·.1)) r1 r2 c [] [])))))))

/-- FC property: in every union-closed family on [m] + [k] (all k) containing the sets in A,
one of the first `n` elements lies in at least half of the members. -/
def FC (m n : Nat) (A : List Nat) : Prop :=
  ∀ (k : Nat) (F : Nat → Bits k → Bool), UC k F → (∀ g, g ∈ A → F g (Bits.empty k) = true) →
    ∃ i, i < n ∧ card (full m) k F ≤ 2 * freq (full m) k F i

theorem cert_sound (m : Nat) (ws A : List Nat) (sp fl r1 r2 : Rows) (c : Ct)
    (h : certOk m ws A sp fl r1 r2 c = true) : FC m ws.length A := by
  intro k F hF hA
  have ⟨hW, h⟩ := and_t h
  have ⟨hs, h⟩ := and_t h
  have ⟨e1, h⟩ := and_t h
  have ⟨e2, h⟩ := and_t h
  have ⟨o1, h⟩ := and_t h
  have ⟨o2, h⟩ := and_t h
  have ⟨hf, hr⟩ := and_t h
  refine poonen_sufficiency ws (full m) (sp.map (·.1)) (Nat.le_of_ble_eq_true hW) ?_ k F hF ?_
  · intro B ⟨hU, hS⟩
    cases run_sound B _ r1 r2 hU hS c [] [] (fun _ h => nomatch h) (fun _ h => nomatch h) hr with
    | inl g => rw [← eqL_eq e1]; exact good_heavy B ws fl r1 _ o1 hf hS g
    | inr g => rw [← eqL_eq e2]; exact good_heavy B ws [] r2 _ o2 rfl hS g
  · exact sp_sound A (fun g => F g (Bits.empty k) = true) hA
      (fun a b ha hb => by have := hF a _ b _ ha hb; rw [union_self] at this; exact this) sp hs

/-! ## Upper layers: the all-n upper bound for min |S| >= k, empty set absent -/
def Bits.size : {n : Nat} → Bits n → Nat
  | _, .nil => 0
  | _, .cons true s => Nat.succ (Bits.size s)
  | _, .cons false s => Bits.size s
def layer (k : Nat) {n : Nat} (s : Bits n) : Bool := Nat.ble k s.size
/-- L n k = sum over j >= k of binomial(n, j), by Pascal recursion. -/
def L : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | n+1, 0 => L n 0 + L n 0
  | n+1, k+1 => L n (k+1) + L n k
def C2 : Nat → Nat
  | 0 => 0
  | n+1 => C2 n + n

theorem size_union : {n : Nat} → (s t : Bits n) → s.size ≤ (s.union t).size
  | _, .nil, _ => Nat.zero_le _
  | _, .cons true s, t => Nat.succ_le_succ (size_union s t.tl)
  | _, .cons false s, t => by
    have ih := size_union s t.tl
    show s.size ≤ (Bits.cons (t.hd) (s.union t.tl)).size
    cases t.hd with
    | true => exact Nat.le_succ_of_le ih
    | false => exact ih

theorem layer_uc (n k : Nat) (s t : Bits n) (h : layer k s = true) : layer k (s.union t) = true :=
  Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_ble_eq_true h) (size_union s t))

theorem layer_card : (n k : Nat) → cube n (fun s => ind (layer k s) 1) = L n k
  | 0, 0 => rfl
  | 0, _+1 => rfl
  | n+1, 0 => by
    show cube n (fun s => ind (layer 0 s) 1) + cube n (fun s => ind (layer 0 s) 1) = L n 0 + L n 0
    rw [layer_card n 0]
  | n+1, k+1 => by
    show cube n (fun s => ind (layer (k+1) s) 1) + cube n (fun s => ind (layer k s) 1) = L n (k+1) + L n k
    rw [layer_card n (k+1), layer_card n k]

theorem layer_freq0 : (n i : Nat) → i ≤ n →
    cube (n+1) (fun s => ind (layer 0 s) (ind (s.mem i) 1)) = L n 0
  | n, 0, _ => by
    show cube n (fun _ => 0) + cube n (fun s => ind (layer 0 s) 1) = L n 0
    rw [cube_zero, Nat.zero_add, layer_card]
  | 0, _+1, h => absurd h (Nat.not_succ_le_zero _)
  | n+1, i+1, h => by
    show cube (n+1) (fun s => ind (layer 0 s) (ind (s.mem i) 1)) + cube (n+1) (fun s => ind (layer 0 s) (ind (s.mem i) 1)) = L n 0 + L n 0
    rw [layer_freq0 n i (Nat.le_of_succ_le_succ h)]

theorem layer_freq : (n k i : Nat) → i ≤ n →
    cube (n+1) (fun s => ind (layer (k+1) s) (ind (s.mem i) 1)) = L n k
  | n, k, 0, _ => by
    have e : ∀ s : Bits n, ind (layer (k+1) s) 0 = 0 := fun s => by cases layer (k+1) s <;> rfl
    show cube n (fun s => ind (layer (k+1) s) 0) + cube n (fun s => ind (layer k s) 1) = L n k
    rw [cube_congr n e, cube_zero, Nat.zero_add, layer_card]
  | 0, _, _+1, h => absurd h (Nat.not_succ_le_zero _)
  | n+1, 0, i+1, h => by
    show cube (n+1) (fun s => ind (layer 1 s) (ind (s.mem i) 1)) + cube (n+1) (fun s => ind (layer 0 s) (ind (s.mem i) 1)) = L n 0 + L n 0
    rw [layer_freq n 0 i (Nat.le_of_succ_le_succ h), layer_freq0 n i (Nat.le_of_succ_le_succ h)]
  | n+1, k+1, i+1, h => by
    show cube (n+1) (fun s => ind (layer (k+2) s) (ind (s.mem i) 1)) + cube (n+1) (fun s => ind (layer (k+1) s) (ind (s.mem i) 1)) = L n (k+1) + L n k
    rw [layer_freq n (k+1) i (Nat.le_of_succ_le_succ h), layer_freq n k i (Nat.le_of_succ_le_succ h)]

theorem L0 : ∀ n, L n 0 = 2^n
  | 0 => rfl
  | n+1 => by show L n 0 + L n 0 = 2^n * 2; rw [L0 n, Nat.mul_two]
theorem L1 : ∀ n, L n 1 + 1 = 2^n
  | 0 => rfl
  | n+1 => by
    show L n 1 + L n 0 + 1 = 2^n * 2
    rw [Nat.add_right_comm, L1 n, L0 n, Nat.mul_two]
theorem L2 : ∀ n, L n 2 + (n + 1) = 2^n
  | 0 => rfl
  | n+1 => by
    show L n 2 + L n 1 + (n + 1 + 1) = 2^n * 2
    rw [Nat.add_add_add_comm, L2 n, L1 n, Nat.mul_two]
theorem L3 : ∀ n, L n 3 + (C2 n + n + 1) = 2^n
  | 0 => rfl
  | n+1 => by
    show L n 3 + L n 2 + (C2 n + n + (n + 1) + 1) = 2^n * 2
    have e : C2 n + n + (n + 1) + 1 = (C2 n + n + 1) + (n + 1) := Nat.add_right_comm _ _ _
    rw [e, Nat.add_add_add_comm, L3 n, L2 n, Nat.mul_two]

/-- All-n form of 11/16, 13/21, 19/33, 40/73: the family {S : 3 <= |S|} on n+1 points is
union-closed with 2^(n+1) - 1 - (n+1) - C(n+1,2) members, and every element has frequency 2^n - 1 - n. -/
theorem triple_layer_all_n (n : Nat) :
    (∀ s t : Bits (n+1), layer 3 s = true → layer 3 t = true → layer 3 (s.union t) = true) ∧
    cube (n+1) (fun s => ind (layer 3 s) 1) + (C2 (n+1) + (n+1) + 1) = 2^(n+1) ∧
    ∀ i, i ≤ n → cube (n+1) (fun s => ind (layer 3 s) (ind (s.mem i) 1)) + (n+1) = 2^n :=
  ⟨fun s t h _ => layer_uc _ 3 s t h, by rw [layer_card]; exact L3 (n+1),
   fun i hi => by rw [layer_freq n 2 i hi]; exact L2 n⟩

theorem triple_layer_values :
    (L 4 2, L 5 3) = (11, 16) ∧ (L 5 2, L 6 3) = (2*13, 2*21) ∧
    (L 6 2, L 7 3) = (3*19, 3*33) ∧ (L 7 2, L 8 3) = (3*40, 3*73) := ⟨rfl, rfl, rfl, rfl⟩

def allB (p : Nat → Bool) : List Nat → Bool
  | [] => true
  | a :: l => and (p a) (allB p l)
def beqB : Bool → Bool → Bool
  | true, b => b
  | false, b => nt b
/-- The custom operations agree with bitwise union on all masks for 5 points. -/
theorem lor_spec5 : allB (fun a => allB (fun b => allB (fun i =>
    beqB (bit i (lor a b)) (or (bit i a) (bit i b))) (upTo 5)) (upTo 32)) (upTo 32) = true := by decide +kernel

/-! ## Half-tight witnesses on 8 points (min nonempty size >= 2) -/
def pop (a : Nat) : Nat := sumL (fun i => ind (a.testBit i) 1) (upTo 8)
def tightOk (l : List Nat) : Bool :=
  and (allB (fun a => allB (fun b => el (a ||| b) l) l) l)
    (and (allB (fun i => Nat.beq (2 * sumL (fun a => ind (a.testBit i) 1) l) l.length) (upTo 8))
      (allB (fun a => or (Nat.beq a 0) (Nat.ble 2 (pop a))) l))
'''
mk=lambda s: sum(1<<(int(c)-1) for c in s if c!='0')
h=h.replace("/-! ## Weighted averaging",'''/-! ## Bitmask operations, defined without core `Nat.lor` / `Nat.testBit`
(those core definitions already depend on Classical.choice). Faithful for masks below 2^16. -/
def lorF : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | f+1, a, b => match b with
    | 0 => a
    | b'+1 => match a with
      | 0 => b'+1
      | a'+1 => (match (a'+1) % 2, (b'+1) % 2 with
          | 0, 0 => 0
          | _, _ => 1) + 2 * lorF f ((a'+1)/2) ((b'+1)/2)
def lor (a b : Nat) : Nat := lorF 16 a b
def bit (i a : Nat) : Bool := Nat.beq (a / 2^i % 2) 1

/-! ## Weighted averaging''',1)
def fx(x): 
    x=x.replace('(a ||| a\')','(lor a a\')').replace('a.testBit i','bit i a')
    x=re.sub(r"(f\.1|t\.2\.1|\bs|\ba|\bp) \|\|\| (f\.2\.1|t\.2\.2|a'|j|g|b)(?![\w.])",r"lor \1 \2",x)
    return x
h=fx(h);mid=fx(mid).replace("pt a (lor","pt a (lor").replace("Nat.beq t.1 (lor","Nat.beq t.1 (lor")
out=[h,mid]; names=[]
def cert(i,name):
    p=open(f'certs/p{i}.txt').read().split(); m=int(p[0]); w=list(map(int,p[2:2+m])); A=[mk(x) for x in p[2+m:]]
    f,t=open(f'certs/c{i}.txt').read().split('\n')[:2]; fl=eval(f)
    sp=[]; seen=set()
    for a in A: sp.append((a,0,0)); seen.add(a)
    k=0
    while k<len(sp):
        for g in A:
            j=sp[k][0]|g
            if j not in seen: seen.add(j); sp.append((j,sp[k][0],g))
        k+=1
    sp.reverse()
    fl=[(s,next(q[0] for q in sp if s|q[0]==s|j),x) for s,j,x in fl]
    W=sum(w); r1=[];r2=[]
    for a in range(2**m-1,-1,-1):
        c=2*sum(w[i] for i in range(m) if a>>i&1)-W; r2.append((a,max(c,0),max(-c,0)))
        d=c+sum(x for s,j,x in fl if s==a)-sum(x for s,j,x in fl if s|j==a); r1.append((a,max(d,0),max(-d,0)))
    L=lambda x:str(x).replace("'","")
    t=t.replace('.','Ct.')
    return f'''theorem {name} : FC {m} {m} {A} :=
  cert_sound {m} {w} {A}
    {L(sp)}
    {L(fl)}
    {L(r1)}
    {L(r2)}
    ({t}) (by decide +kernel)
'''
C={1:'size1_FC',2:'size2_FC',3:'fc_123_124_134',4:'fc_123_124_125',5:'fc_123_134_125',6:'fc_134_234_125',10:'fc_245_345_126_136',8:'fc_234_135_126',7:'fc_134_125_126'}
use=[int(x) for x in sys.argv[1].split(',')]
out.append("/-! ## Kernel-checked FC certificates (weights, flow, branch tree) -/\n")
for i in use: out.append(cert(i,C[i])); names.append(C[i])
T=[l.split(': ')[1].split() for l in open('ti82.txt') if l.startswith('TIGHT')]
for q,l in enumerate(T): out.append(f"theorem tight8_{q+1} : tightOk {[mk(x) for x in l]} = true := rfl\n"); names.append(f"tight8_{q+1}")
out.append("end Frankl\n")
for n in ['weighted_averaging','poonen_sufficiency','cert_sound','layer_uc','layer_card','layer_freq','triple_layer_all_n','triple_layer_values','lor_spec5']+names: out.append(f"#print axioms Frankl.{n}\n")
open(sys.argv[2],'w').write('\n'.join(out[:-len(names)-9])+'\n'+''.join(out[-len(names)-9:]))
