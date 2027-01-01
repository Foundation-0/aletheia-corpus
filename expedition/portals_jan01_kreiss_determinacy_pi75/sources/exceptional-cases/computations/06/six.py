import verify as v
from verify import *
assert n==6
def invol(a):return tuple(a[i] for i in (5,1,4,3,2,0))
def D6(x):return twist(invol(x),-dot(x,d))
v.dual=D6
def C6():
 return [build('O',[O],[]),cartan(1)]+[build(str(i),[w(i)],[]) for i in (1,6,11,66,111,666)]
if __name__=='__main__':
 C=C6()
 for i,a in enumerate(C):
    for j,b in enumerate(C):
        for t in range(int(i<j and {i,j} not in ({2,3},{4,5},{6,7})),6):
            expected=0 if i==j and not t else None
            if i>=6 and j>=6 and t:
                expected=({3:6} if i==j else {2:4,5:10}).get(t)
            verify(a,b,t,expected)
 print("E6: all Ext groups checked.")
