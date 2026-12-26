from math import comb
def direct(p,s,h):
    M=p**(h+1)-p
    z=1
    ans=4-2*comb(M//p+s,s)
    for j in range(p+1):
        ans+=(-4)**(p-j)*comb(p,j)*comb(2*j,j)*z
        if j<p:
            for t in range(j*s+1,(j+1)*s+1):z=z*(M+t)//t
    return ans
if __name__=='__main__':
    for p,g in [(7,[4,5,6]),(17,range(9,17)),(29,[8,9]),(47,[8,9]),(79,[8]),(83,[5]),(127,[19,20,21,26,27,28,29,30,31])]:
        for s in g:
            print(p,s,[direct(p,s,h)%p**5 for h in range(1,5)])
