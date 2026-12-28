import sys; sys.path.insert(0,__file__.rsplit('/',1)[0])
from la import *
import itertools
cx={ 'filledTriangle':('A filled triangle',3,[(0,1),(1,2),(0,2)],[(0,1,2)]),
 'hollowSquare':('The 4-cycle without faces',4,[(0,1),(1,2),(2,3),(0,3)],[]),
 'hollowPentagon':('The 5-cycle without faces',5,[(0,1),(1,2),(2,3),(3,4),(0,4)],[]),
 'sphere':('The boundary of a tetrahedron',4,list(itertools.combinations(range(4),2)),list(itertools.combinations(range(4),3))),
 'disk':('The tetrahedron boundary with one face removed',4,list(itertools.combinations(range(4),2)),[(0,1,2),(0,1,3),(0,2,3)]),
 'annulus':('The tetrahedron boundary with two faces removed',4,list(itertools.combinations(range(4),2)),[(0,1,2),(0,1,3)])}
W={'filledTriangle':[6,0,0],'hollowSquare':[4,0,0,0],'hollowPentagon':[5,0,0,0,0],'sphere':[4,0,0,0,0,0],'disk':[0,0,0,0,0,12],'annulus':[0,8,0,0,0,0]}
out=[]
P=lambda s:out.append(s)
P('''import DiscreteHodgeExpanders.Simplicial

/-!
# Betti numbers and exact decompositions of small complexes

Every kernel dimension below comes from three matrix identities that the kernel
of Lean evaluates. By `hasDim_unique` no other value is possible.
-/

namespace DiscreteHodgeExpanders

/-- Betti number in degree 0, as the dimension of harmonic 0-cochains. -/
def Betti0 {n m p : Nat} (K : Complex2 n m p) (k : Nat) : Prop :=
  HasDim (fun f => mv K.cochain.L0 f = 0) k
/-- Betti number in degree 1, as the dimension of harmonic 1-cochains. -/
def Betti1 {n m p : Nat} (K : Complex2 n m p) (k : Nat) : Prop :=
  HasDim (fun w => mv K.cochain.L1 w = 0) k
/-- Betti number in degree 2, as the dimension of harmonic 2-cochains. -/
def Betti2 {n m p : Nat} (K : Complex2 n m p) (k : Nat) : Prop :=
  HasDim (fun g => mv K.cochain.L2 g = 0) k

/-- An explicit Hodge-Helmholtz decomposition together with its three energies. -/
def Splits {n m p : Nat} (K : Complex2 n m p) (w : Vec m) (f : Vec n) (g : Vec p) (h : Vec m)
    (a b c : Rat) : Prop :=
  mv K.cochain.L1 h = 0 ∧ w = K.cochain.grad f + K.cochain.curlT g + h ∧
    ip (K.cochain.grad f) (K.cochain.grad f) = a ∧
    ip (K.cochain.curlT g) (K.cochain.curlT g) = b ∧ ip h h = c

theorem Splits.energy {n m p : Nat} {K : Complex2 n m p} {w : Vec m} {f : Vec n} {g : Vec p}
    {h : Vec m} {a b c : Rat} (s : Splits K w f g h a b c) : ip w w = a + b + c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := s
  rw [h2, K.cochain.hodge_pythagoras f g h1, h3, h4, h5]
''')
for name,(doc,n,E,F) in cx.items():
    m,p=len(E),len(F)
    d0=[[Q((v==b)-(v==a)) for v in range(n)] for a,b in E]
    ix={e:i for i,e in enumerate(E)}
    d1=[[Q((e==ix[a,b])+(e==ix[b,c])-(e==ix[a,c])) for e in range(m)] for a,b,c in F]
    L0=mul(T(d0),d0); L1=mul(d0,T(d0))
    if F: L1=add(L1,mul(T(d1),d1))
    L2=mul(d1,T(d1)) if F else []
    P('/-- %s. -/\ndef %s : Complex2 %d %d %d where'%(doc,name,n,m,p))
    P('  src e := look [%s] e.val'%', '.join(str(a) for a,b in E))
    P('  tgt e := look [%s] e.val'%', '.join(str(b) for a,b in E))
    if F:
        for nm,g in (('ab',lambda t:ix[t[0],t[1]]),('bc',lambda t:ix[t[1],t[2]]),('ac',lambda t:ix[t[0],t[2]])):
            P('  %s t := look [%s] t.val'%(nm,', '.join(str(g(t)) for t in F)))
    else:
        for nm in ('ab','bc','ac'): P('  %s t := t.elim0'%nm)
    for fld in ('ordered','edge_inj','face_a','face_b','face_c','face_inj'): P('  %s := by decide'%fld)
    P('')
    bet=[]
    for d,L in ((0,L0),(1,L1),(2,L2)):
        if not L: k=0
        else:
            k,B,C,K=cert(L)
        bet.append(k)
        P('theorem %s_betti%d : Betti%d %s %d :='%(name,d,d,name,k))
        if L:
            P('  KernelCert.hasDim (B := %s)\n    (C := %s)\n    (K := %s)\n    (by decide +kernel)\n'%(lean(B),lean(C),lean(K)))
        else:
            P('  ⟨fun i => i.elim0, fun i => i.elim0, fun _ _ => funext (fun i => i.elim0),\n    fun _ _ => ⟨0, funext (fun i => i.elim0)⟩⟩\n')
    print(name,bet, 'chi',n-m+p, bet[0]-bet[1]+bet[2])
    w=[Q(x) for x in W[name]]
    # solve
    k,B,C,K=cert(L0); f=[r[0] for r in mul(K,mul(T(d0),[[x] for x in w]))]; f=[x-f[0] for x in f]
    gr=[sum(a*b for a,b in zip(r,f)) for r in d0]
    if F:
        k,B,C,K=cert(L2); g=[r[0] for r in mul(K,mul(d1,[[x] for x in w]))]
        cu=[sum(d1[t][e]*g[t] for t in range(p)) for e in range(m)]
    else: g=[];cu=[Q(0)]*m
    h=[a-b-c for a,b,c in zip(w,gr,cu)]
    en=[sum(x*x for x in v) for v in (gr,cu,h)]
    print('  w',w,'\n  f',f,'\n  g',g,'\n  h',lv(h),'en',lv(en),sum(x*x for x in w))
    P('theorem %s_split : Splits %s (vec %s) (vec %s) (vec %s)\n    (vec %s) %s :='%(name,name,lv(w),lv(f),lv(g),lv(h),' '.join('(%s)'%lv([x])[1:-1] for x in en)))
    P('  ⟨funext (by decide +kernel), funext (by decide +kernel), by decide +kernel,\n    by decide +kernel, by decide +kernel⟩\n')
P('''/-- The unit circulation on the hollow square is a nonzero harmonic flow orthogonal to
every gradient. -/
theorem hollowSquare_circulation :
    mv hollowSquare.cochain.L1 (vec [1, 1, 1, -1]) = 0 ∧ (vec [1, 1, 1, -1] : Vec 4) ≠ 0 ∧
      ∀ f, ip (hollowSquare.cochain.grad f) (vec [1, 1, 1, -1]) = 0 :=
  ⟨hollowSquare_split.1, fun e => absurd (congrFun e 0) (by decide +kernel),
    fun f => Cochain.grad_perp_harmonic _ f hollowSquare_split.1⟩

/-- The unit circulation on the hollow pentagon has the same properties. -/
theorem hollowPentagon_circulation :
    mv hollowPentagon.cochain.L1 (vec [1, 1, 1, 1, -1]) = 0 ∧
      (vec [1, 1, 1, 1, -1] : Vec 5) ≠ 0 ∧
      ∀ f, ip (hollowPentagon.cochain.grad f) (vec [1, 1, 1, 1, -1]) = 0 :=
  ⟨hollowPentagon_split.1, fun e => absurd (congrFun e 0) (by decide +kernel),
    fun f => Cochain.grad_perp_harmonic _ f hollowPentagon_split.1⟩

/-- A filled triangle carries no nonzero harmonic flow. -/
theorem filledTriangle_no_harmonic {w : Vec 3} (h : mv filledTriangle.cochain.L1 w = 0) : w = 0 :=
  hasDim_zero filledTriangle_betti1 h

/-- The tetrahedron boundary carries no nonzero harmonic flow. -/
theorem sphere_no_harmonic {w : Vec 6} (h : mv sphere.cochain.L1 w = 0) : w = 0 :=
  hasDim_zero sphere_betti1 h

/-- Removing one face still leaves no nonzero harmonic flow. -/
theorem disk_no_harmonic {w : Vec 6} (h : mv disk.cochain.L1 w = 0) : w = 0 :=
  hasDim_zero disk_betti1 h

/-- The first Betti number of the once punctured tetrahedron is not one. -/
theorem disk_betti1_ne_one : ¬ Betti1 disk 1 := fun h => by
  have := hasDim_unique disk_betti1 h
  omega

end DiscreteHodgeExpanders''')
open(sys.argv[1],'w').write('\n'.join(out)+'\n')
