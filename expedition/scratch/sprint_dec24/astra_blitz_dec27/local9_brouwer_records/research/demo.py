import sys,math,itertools,pathlib
n=int(sys.argv[1]);size=int(sys.argv[2]); rows=[int(x,16) for x in next(pathlib.Path('research/fin').glob(f'a{n}.*/current')).read_text().split()]
owner=[0]*math.comb(n,4)
for i,mask in enumerate(rows):
 for s in itertools.combinations([k for k in range(n) if mask>>k&1],4):
  k=sum(math.comb(a,b) for b,a in enumerate(s,1))
  if owner[k]!=0: raise ValueError(k)
  owner[k]=i+1
owner=[max(0,x-1) for x in owner]
def emit(name,data,w,chunk):
 print('def',name,'(i : Nat) : Nat :=')
 print('  let packed : Nat :=')
 def branch(a,b,lev):
  if b-a==1:
   z=sum(x<<(w*j) for j,x in enumerate(data[a*chunk:(a+1)*chunk]))
   print(' '*lev+hex(z),end='');return
  x=(a+b)//2
  print(' '*lev+f'(cond (Nat.ble {x*chunk} i)')
  branch(x,b,lev+2);print()
  branch(a,x,lev+2);print(')',end='')
 branch(0,(len(data)+chunk-1)//chunk,4)
 print(f'\n  (packed >>> ((i % {chunk}) * {w})) % {1<<w}\n')
print(open('deliverable/lean/Packing.lean').read())
print('open Packing\nset_option maxRecDepth 8000\nset_option maxHeartbeats 5000000\n')
emit('rows',rows,n,128)
emit('tag',owner,11,1024)
print(f'theorem part : run (rowOK {n} rows tag) 0 {size} = true := Eq.refl true\n#print axioms part')
