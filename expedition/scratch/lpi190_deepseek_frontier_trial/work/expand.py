from collections import defaultdict

def mul(p, q):
    r = defaultdict(int)
    for (e1, e2, e3), c1 in p.items():
        for (f1, f2, f3), c2 in q.items():
            r[(e1+f1, e2+f2, e3+f3)] += c1*c2
    return {k: v for k, v in r.items() if v}

def add(*ps):
    r = defaultdict(int)
    for p in ps:
        for k, v in p.items():
            r[k] += v
    return {k: v for k, v in r.items() if v}

def scale(c, p):
    return {k: c*v for k, v in p.items() if c*v}

def show(name, p):
    print(name)
    for k, v in sorted(p.items()):
        print('  x^%d a^%d b^%d : %d' % (k[0], k[1], k[2], v))

ONE = {(0,0,0):1}
X = {(1,0,0):1}
A = {(0,1,0):1}
B = {(0,0,1):1}
AM = add(A, mul(B, X))  # a+bx

# box integrand: (x+1)(3-x)(a+bx)^2
box = mul(mul(add(X, ONE), add(scale(3, ONE), scale(-1, X))), mul(AM, AM))
show('box (x+1)(3-x)(a+bx)^2', box)

# coefficients in x:
for e in range(5):
    terms = [(k[1], k[2], v) for k, v in box.items() if k[0] == e]
    print('x^%d:' % e, terms)

# lowQ (x+1)(a+bx)^2
low = mul(add(X, ONE), mul(AM, AM))
print('--- low')
for e in range(4):
    print('x^%d:' % e, [(k[1],k[2],v) for k,v in low.items() if k[0]==e])

# upQ (3-x)(a+bx)^2
up = mul(add(scale(3, ONE), scale(-1, X)), mul(AM, AM))
print('--- up')
for e in range(4):
    print('x^%d:' % e, [(k[1],k[2],v) for k,v in up.items() if k[0]==e])

# q2 (a+bx)^2
q2 = mul(AM, AM)
print('--- q2')
for e in range(3):
    print('x^%d:' % e, [(k[1],k[2],v) for k,v in q2.items() if k[0]==e])

# q3 (a+bx+cx^2)^2
C = {(0,0,0):0}
