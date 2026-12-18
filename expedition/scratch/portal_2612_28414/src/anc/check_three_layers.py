from fractions import Fraction as f
if not __debug__:raise RuntimeError("Enable assertions")
for d in [f(1,3),f(37,84),f(1,2)]:
 B=max((60*d-11)/144,d-f(1,3));b=2*B
 M=2*d-f(1,2);R=4*d-1;U=2*d-f(1,3);h=1-2*d;K=3*d-1+max(h/3,h-f(1,9))
 assert 3*b>d
 assert max(M-b,M+d-3*b)<=2*B
 assert d-(f(1,2)-d)/2<=4*B
 assert M+d-b<=6*B and 5*d-1<=12*B
 assert M+R/3<=6*B
 assert U+K+(K-6*B+M)/2<=9*B
 assert 3*d-f(2,3)+max(U/2,(U/2+3*d-1)/2)<=9*B
 assert 13*d/3-f(17,18)<=9*B
 print('§10',d,B)
