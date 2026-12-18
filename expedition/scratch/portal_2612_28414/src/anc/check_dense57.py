from fractions import Fraction as Q
# sbar is the upper bound s-bar for s = x + y of Section 13 (Lemma 13.4(i)).
if not __debug__: raise RuntimeError("Enable assertions (do not run with -O).")
for p in 5,7:
 m=p-1
 for div in 1,0:
  for j,rr in enumerate(([Q(3),Q(220,67),Q(4)],[Q(4),Q(30,7),Q(5)],[Q(5),Q(6)],[Q(6),Q(7)],[Q(7),Q(8)])):
   if j+3>=p+1:continue
   for r in rr:
    sbar=max(Q(1),2-r/p) if div else Q(2)
    # For j==0 (3<=r<=4) the second term is the line (28-r)/69 of Lemma 13.4(i), written as the
    # chord through (220/67,24/67) and (280/79,28/79): (28-220/67)/69=24/67 and (28-280/79)/69=28/79.
    W=max(2-r/2,Q(24,67)+(r-Q(220,67))*(Q(28,79)-Q(24,67))/(Q(280,79)-Q(220,67))) if j==0 else max(2-2*r/5,r/15) if j==1 else Q(2,j+6)
    if not div:W=2*max(Q(1),2-r/m)/p
    v={'J0':sbar+max((3-2*sbar)/m,(p+1-r-sbar)/m,(p+3-r-2*sbar)/(2*m))}
    if div and j+3>=p-2:v['J1']=sbar+W
    else:v['J1']=sbar+max(2*(2-sbar)/m,2*(m-r)/m,2*(2-sbar+m-r)/(2*m-1))
    if p==7 and j==0:
     C=(5-r)/2;M=(6-r)/3
     v.update({'I2J0':sbar+(7-r)/6+max(2-sbar,4-r)/3,'I2J1':3*sbar/4+(M+5-r)/2,'I2J2':2*(sbar+C)/3+M})
    print(p,div,r,W, [(k,str(p*W-val))for k,val in v.items() if p*W-val<Q(1,100)])
    assert max(v.values())<=p*W
# Lemma fs-checks (ii): the constants of the case analysis against pW.
assert 5*Q(28,79)==Q(140,79)>Q(3,2) and 7*Q(28,79)==Q(196,79)>Q(7,3)
for r in (Q(3),Q(4)):  # nu not in pG, 3<r<4: pW >= 2 + 2(1-r/m)_+
 assert 5*(2*max(Q(1),2-r/4)/5)>=2 and 7*(2*max(Q(1),2-r/6)/7)==2*(2-r/6)>=Q(8,3)
 # the constants 3/2 (p=5) and 7/3 (p=7) for 3<r<4; the affine bounds are monotone in r
 assert Q(3,2)<2 and Q(7,3)<Q(8,3)
for r in (Q(4),Q(30,7),Q(5)):  # p = 7, 4 <= r < 5, nu in pG: W >= max(2-2r/5, r/15) >= 2/7
 assert max(2-2*r/5,r/15)>=Q(2,7)
print('constants 3/2, 7/3, 2 against pW: passed')
