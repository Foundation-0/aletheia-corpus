from common import *
S=[slices(m) for m in range(3)]
R=[[mrank(mat(S[m],x)) for x in range(256)] for m in range(3)]
M0=[mat(S[0],x) for x in range(256)]
def rows(m): return [(m>>(8*j))&255 for j in range(8)]
def cols(m): return [sum(((m>>(8*j+k))&1)<<j for j in range(8)) for k in range(8)]
def leftker(m):  # y (byte over j) with y^T M = 0 : sum_j y_j row_j = 0
    return [y for y in range(256) if all(1 for _ in [0]) and (lambda v: v==0)(__import__('functools').reduce(lambda a,j: a^(rows(m)[j] if y>>j&1 else 0), range(8),0))]
def rightker(m):
    return [z for z in range(256) if __import__('functools').reduce(lambda a,k: a^(cols(m)[k] if z>>k&1 else 0), range(8),0)==0]
res=[]
for x in range(1,256):
    if R[0][x]!=4: continue
    Y0=leftker(M0[x]); Z0=rightker(M0[x])
    sB=sum(R[1][y] for y in Y0 if y); sC=sum(R[2][z] for z in Z0 if z)
    res.append((x,len(Y0),sB,sC))
from collections import Counter
print(Counter((a,b,c) for _,a,b,c in res))
