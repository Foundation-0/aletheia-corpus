def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): r[i+j]+=x*y
    return r
def div(a,b):
    a=a[:]; q=[0]*(len(a)-len(b)+1)
    for i in range(len(q)-1,-1,-1):
        q[i]=a[i+len(b)-1]
        for j,y in enumerate(b): a[i+j]-=q[i]*y
    return q
P={}
for n in range(1,106):
    f=[-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d==0: f=div(f,P[d])
    P[n]=f
print("import FiniteFieldsCyclotomy.Checker\nopen FiniteFieldsCyclotomy\nset_option maxRecDepth 100000\ndef T : List (List Int) := [")
print(",\n".join("  "+str(P[n]) for n in range(1,105)))
print("]")
print("""def en (d : Nat) : List Int := T.getD (d-1) []
set_option profiler true
example : ((List.range' 1 104).all fun n => leq 0 (lprodL 0 ((divisors n).map en)) (xPowSubOne n)) = true := by decide +kernel
example : ((List.range' 1 104).all fun n => leq 0 (lprodL 0 ((divisors n).reverse.map en)) (xPowSubOne n)) = true := by decide +kernel
""")
