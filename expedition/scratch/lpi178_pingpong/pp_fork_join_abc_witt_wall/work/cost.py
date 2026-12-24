exec(open('est.py').read().split('if __name__')[0])
def evalcost(D,W,C):
    d,w,c=[F(i,3200) for i in [D,W,C]]
    q=ex((d+w)*L)
    z=ex(w*L)
    v=ex((d+c-w)*L)
    t=(c-2*w)*L
    b=ex(t)
    print('inputs',[(x*10**9//1) for x in [q,z,v,b,t]])
    def A(j):
        return (1-b**j)/j if j else t
    def term(j):
        return sum(comb(j,i)*(q**(j-i)*v**i*A(j-2*i))*(1 if j==2*i else 2) for i in range(j//2+1))
    I=sum((-1)**j*term(j)/factorial(j) for j in range(6))
    h=J=(d+w)*L-G+sum((-1)**(j-1)*q**j/(j*factorial(j)) for j in range(1,6))
    for j in range(1,3):
        h=(ex(q)-q*h)/j
        J+=(-v)**j*h/factorial(j)
    def P(k):
        a=q*z**(k-1)
        return sum((-1)**(j+1)*a**j/factorial(j)*(A(k*j)-v*A(k*j-1)+v*v/2*A(k*j-2)) for j in [1,2,3])
    for n in [40,48,52,60]:
        pole=sum(P(k) for k in range(2,n+1))+q*z**n/((n+1)*(1-z))
        print(n,[x*10**9//1 for x in [I,J,pole,I-J-3*pole]])
evalcost(6880,896,11733)
