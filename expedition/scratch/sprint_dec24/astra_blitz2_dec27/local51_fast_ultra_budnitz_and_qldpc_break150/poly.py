def mul(*args):
 z=1
 for u in args:
    t=0
    while u:
        t^=z<<((u&-u).bit_length()-1)
        u&=u-1
    z=t
 return z
def rem(x,y):
 while x.bit_length()>=y.bit_length():x^=y<<(x.bit_length()-y.bit_length())
 return x
f=7;g=11
p=mul(4,g,g)^mul(3,f,g)^mul(3,3)
print(bin(p))
print([bin(j) for j in range(2,p+1) if not rem(p,j)])
print([j for j in range(1,300) if not rem((1<<j)^1,p)])
