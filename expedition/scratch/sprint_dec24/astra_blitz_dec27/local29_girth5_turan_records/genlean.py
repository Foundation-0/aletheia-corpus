import sys
def pack(xs,k):return sum(x<<(k*i) for i,x in enumerate(xs))
def mk(path):
 f=open(path);n,m=map(int,next(f).split());A=[[]for i in range(n)]
 for l in f:
  i,j=map(int,l.split());A[i].append(j);A[j].append(i)
 for b in A:b.sort()
 D=[];R=[]
 for i,b in enumerate(A):
  D.append(len(b)+256*pack([j+256*A[j].index(i) for j in b],16))
  row=[0]*n
  for j in b:
   row[j]=i
   for k in A[j]:
    if i!=k:row[k]=j
  R.append(pack(row,8))
 assert max(D).bit_length()<=264
 return n,m,D,R,A
def lit(d):return '0x'+format(d,'x')
if __name__=='__main__':
 n,m,D,R,A=mk(sys.argv[1])
 print('def g : Nat :=',lit(pack(D,264)))
 print('def table : List Nat := [',',\n'.join(map(lit,R[::-1])),']')
 print(f'theorem test : check g {n} table {n} = true := by decide +kernel')
 print('#print axioms test')
