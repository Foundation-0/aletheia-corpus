import itertools
def tuples(m1,m2,m3):
    out=[]
    for sx,sy,sz in itertools.product([1,-1],repeat=3):
        P=[(-sx*m1,sy*m2,-sz*m3),(sx*(m1-1),sy*m2,sz*m3),(sx*m1,-sy*(m2-1),-sz*m3),(-sx*m1,-sy*m2,sz*(m3-1))]
        M=[(-sx*m1,sy*m2,-sz*m3),(sx*(m1-1),-sy*m2,-sz*m3),(-sx*m1,-sy*(m2-1),sz*m3),(sx*m1,sy*m2,sz*(m3-1))]
        out+= [('P',P),('M',M)]
    return out
bad=0
R=12
for m1 in range(2,5):
  for m2 in range(2,5):
    for m3 in range(2,5):
      for name,T in tuples(m1,m2,m3):
        for eX in range(-R,R+1):
          for eY in range(-R,R+1):
            for eZ in range(-R,R+1):
              eC=2-eX-eY-eZ
              e=[eC,eX,eY,eZ]
              w=tuple(sum(e[i]*T[i][k] for i in range(4)) for k in range(3))
              if abs(w[0])<=m1 and abs(w[1])<=m2 and abs(w[2])<=m3:
                bad+=1
                if bad<10: print(m1,m2,m3,name,e,w)
print("bad",bad)
