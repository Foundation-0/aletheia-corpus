#!/usr/bin/env python3
"""Independent exact replay of the tensor path, Gauss signs and transfer theorems."""
import base64
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from math import comb, gcd
import zlib

counts = Counter()


def check(section, condition, *detail):
    if not condition:
        raise ValueError(section, detail)
    counts[section] += 1


def tensor_path():
    # Embedded ASTRA121 integer_445_rank63.json and original DATA["445"].
    data = zlib.decompress(base64.b64decode(EXPORT))
    check("path", sha256(data).hexdigest() ==
          "c55b9bb48af6c550cc94fb96456ca716cf312a6fda56028993adc57a18bbfac5")
    obj = json.loads(data)
    terms = obj["terms"]
    dims = (16, 20, 20)
    check("path", len(terms) == 63 and all(tuple(map(len, t)) == dims for t in terms))
    target = sum(1 << ((4*i+j)*400 + (5*j+h)*20 + 4*h+i)
                 for i, j, h in product(range(4), range(4), range(5)))
    for i, j, k in product(*map(range, dims)):
        expect = (target >> (400*i+20*j+k)) & 1
        check("coefficients", sum(a[i]*b[j]*c[k] for a, b, c in terms) == expect)

    def indices(x):
        return [i for i in range(x.bit_length()) if (x >> i) & 1]

    def outer(t):
        return sum(1 << (400*i+20*j+k) for i, j, k in product(*map(indices, t)))

    rows = [list(t) for t in SEED]
    for step, expected in enumerate((3269, 3270, 3270, 3266, 3263)):
        if step:
            i, j = obj["flip_pairs_mode_2_zero_based"][step-1]
            check("path", rows[i][2] == rows[j][2])
            rows[i][0] ^= rows[j][0]
            rows[j][1] ^= rows[i][1]
        low = high = 0
        cols = []
        for t in rows:
            bit = outer(t)
            high ^= low & bit
            low ^= bit
            for leg, size in enumerate(dims):
                for h in range(size):
                    v = t[:]
                    v[leg] = 1 << h
                    cols.append(outer(v))
        rank, good = obstruction(cols, high, 2, 6400)
        check("path", low == target and rank == expected and good == (step == 4), step)
    check("path", rows == [[sum((x % 2) << i for i, x in enumerate(v))
                            for v in term] for term in terms])
    print("A path 3269-3270-3270-3266-3263 outcomes 00001 integer identities 6400")


def obstruction(cols, carry, p, dim):
    # Binary vectors are packed. Other primes use explicit coordinates.
    pivots = {}
    for col in list(cols) + [carry]:
        if p == 2:
            x = col
            while x and x.bit_length() in pivots:
                x ^= pivots[x.bit_length()]
            new = bool(x)
            if new:
                pivots[x.bit_length()] = x
        else:
            v = [a % p for a in col]
            if len(v) != dim:
                raise ValueError("dimension")
            new = False
            for i in range(dim):
                if v[i]:
                    if i not in pivots:
                        pivots[i] = [a * pow(v[i], -1, p) % p for a in v]
                        new = True
                        break
                    v = [(a-v[i]*b) % p for a, b in zip(v, pivots[i])]
    return len(pivots)-int(new), not new


def gauss():
    # Powers of x, with x^12 = x^6 + x^4 + x + 1.
    powers = []
    t = 1
    for _ in range(4095):
        powers.append(t)
        t = (t << 1) ^ (0x1053 if t & 2048 else 0)
    check("gauss", t == 1 and set(powers) == set(range(1, 4096)))
    c = [0]*35
    for i in range(4095):
        tr = 0
        for j in range(12):
            tr ^= powers[(i << j) % 4095]
        check("traces", tr in (0, 1))
        c[i % 35] += 1-2*tr
    for packet, sign in [([1,3,8,10,26,28,31,33], -1), ([1,6,11,16,21,26,28,31], 1)]:
        check("gauss", all(sum(t*a % 35 for a in packet) == 140
                           for t in range(35) if gcd(t, 35) == 1))
        poly = [1] + [0]*34
        for a in packet:
            poly = [sum(poly[(i-a*j) % 35]*v for j, v in enumerate(c)) for i in range(35)]
        poly[0] -= sign * 4096**4
        for s in (5, 7):
            poly = [poly[i]-poly[i-s] for i in range(35)]
        check("gauss", poly == [0]*35)
    print("C Gauss products in Z[X]/(X^35-1) certified both signs")


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def multiply(a, b, mod):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) % mod for col in cols] for row in a]


def power(a, e, mod):
    out = identity(len(a))
    while e:
        if e & 1:
            out = multiply(out, a, mod)
        a = multiply(a, a, mod)
        e >>= 1
    return out


def minus_id(a):
    return [[x-int(i == j) for j, x in enumerate(row)] for i, row in enumerate(a)]


def valuation(x, p, cap):
    e = 0
    while e < cap and x % p == 0:
        x //= p
        e += 1
    return e


def smith(a, p, k):
    # Row elimination in Z/p^k, picking a divisor of every entry.
    m = p**k
    a = [row[:] for row in a]
    result = []
    while a:
        v, i, j = min((valuation(x,p,k), i, j) for i, row in enumerate(a)
                      for j, x in enumerate(row))
        if v == k:
            return result + [k]*len(a)
        result.append(v)
        row = a.pop(i)
        inv = pow(row[j] // (p**v), -1, m)
        for r in a:
            mult = (r[j] // (p**v)) * inv
            r[:] = [(x - mult*y) % m for x, y in zip(r, row)]
            r.pop(j)
    return result


def companion(coeffs):
    # t^n + sum c_j t^j in the descending cyclic basis.
    n = len(coeffs)
    return [[-coeffs[n-1-i]] + [int(j == i+1) for j in range(1,n)] for i in range(n)]


def plus_id(a):
    return [[x+int(i == j) for j, x in enumerate(row)] for i, row in enumerate(a)]


def boundary_length(h, p, k):
    # Length for multiplication by h on Z_p[t]/((1+t)^p-1) modulo p^k.
    d = p-1
    alpha = valuation(h[0], p, k)
    b = [h[i]-h[d]*comb(p, i+1) for i in range(d)]
    beta = min([d*k] + [d*valuation(x,p,k)+i for i,x in enumerate(b)])
    gamma = min(d*valuation(x,p,k)+i for i,x in enumerate(h[1:]))
    r = max(0, k-alpha, (beta-gamma+d-1)//d)
    return k-r+beta


def clock_families():
    # Use direct modular multiplication on four entries, independently of Lucas powers.
    def defect(t, p, age):
        a,b,c,d = t
        w,x,y,z = 1,0,0,1
        m = p*p
        for _ in range(age):
            w,x,y,z = ((w*a+x*c) % m, (w*b+x*d) % m,
                       (y*a+z*c) % m, (y*b+z*d) % m)
        return carry((w-1,x,y,z-1),p)

    for m,p,age,expected in [(1,5,20,(0,625,0)), (2,13,28,(169,0,28392)),
                             (1,11,10,(121,2420,12100))]:
        counts_by_carry = Counter()
        ranks = [0]*3
        for i,j,k,l in product(range(p),repeat=4):
            v = defect((p*i,1+p*j,1+p*k,m+p*l),p,age)
            counts_by_carry[v] += 1
            a,b,c,d = v
            ranks[2 if (a*d-b*c) % p else int(any(v))] += 1
        check("clock", tuple(ranks) == expected, m,p,ranks)
        check("clock", set(counts_by_carry.values()) == {p**(4 if p == 5 else 2)})
        print("B m p",m,p,"lifts by rank",tuple(ranks))
    check("clock", defect((0,1,12,1),11,10) == (9,3,3,1))
    check("clock", defect((0,1,1,15),13,28) == (6,7,7,7))
    check("clock", defect((0,1,1,pow(2,13,169)),13,28) == (10,3,3,3))


def monomial_annihilator(l,t,p,k):
    # Is Ann(im E) precisely (z^(n-1)) over Z/p^k, with z acting by l?
    n = len(l)
    m = p**k
    y = [[x//p % m for x in row] for row in minus_id(power(t,p,p*m))]
    orbit = []
    for _ in range(n-1):
        orbit.append(flattened(y))
        y = multiply(l,y,m)
    return not any(map(any,y)) and obstruction(orbit,(0,)*(n*n),p,n*n)[0] == n-1


def penultimate():
    # chi = Phi - p*g. Compare the predicted exponents with direct elimination.
    cap = 8
    for p in (3,5,7):
        d = p-1
        phi = [comb(p,i+1) for i in range(d)]
        samples = list(product(range(3),repeat=d))
        samples.extend(tuple(int(i == j)*scale for i in range(d))
                       for j in range(d) for scale in (p,p**2,p**4))
        samples.extend((1+p**a,) + (p,)*(d-1) for a in (1,2,4))
        for g in samples:
            chi = [x-p*y for x,y in zip(phi,g)]
            l = companion(chi)
            t = plus_id(l)
            for k in (1,2,3):
                want = g[0] % p != 0 and all(x % (p**k) == 0 for x in chi)
                check("penultimate_ann", monomial_annihilator(l,t,p,k) == want,p,k,g)
            if g[0] % p:
                base = [1]*(d-1)+[1+valuation(chi[0],p,cap)]
            else:
                beta = min(d*valuation(x,p,cap)+i for i,x in enumerate(g))
                q,r = divmod(beta+1,d)
                base = [1+q]*(d-r)+[2+q]*r
            for age,shift in ((p,0),(2*p*p,1)):
                actual = smith(minus_id(power(t,age,p**cap)),p,cap)
                check("penultimate", actual == [min(cap,x+shift) for x in base],
                      p,g,age,actual,base)
    print("All size p-1 Smith tests passed")


def transfer():
    for p, n in [(5,3),(7,3),(7,5),(11,9)]:
        for a in (0, p, p**2, p**3, p**5):
            for b in (0, p, -p**2):
                l = companion([a]+[b]*(n-1))
                t = plus_id(l)
                for k in (1,2,3):
                    m = p**k
                    e = [[x//p % m for x in row] for row in minus_id(power(t,p,p*m))]
                    kills = not any(map(any,multiply(power(l,n-1,m),e,m)))
                    check("subcritical_ann", kills == (a % m == b % m == 0), p,n,k,a,b)
                for j in (0,1,2):
                    v = smith(minus_id(power(t,p**(1+j),p**8)),p,8)
                    expected = [1+j]*(n-1)+[min(8,1+j+valuation(a,p,8))]
                    check("subcritical", v == expected, p,n,a,b,j,v)
    for p in (3,5,7):
        # Include h=0, multiples of the Eisenstein factor and near cancellations.
        samples = [list(x) for x in product(range(9 if p == 3 else 2),repeat=p)]
        phi = [comb(p,i+1) for i in range(p)]
        samples += [[scale*y+int(i == r)*delta for i,y in enumerate(phi)]
                    for scale in (1,p,p*p) for r in range(p) for delta in (0,p,p**3)]
        for h in samples:
            f = [0]+phi[:-1]
            l = companion([x-p*y for x,y in zip(f,h)])
            t = plus_id(l)
            vals = smith(minus_id(power(t,p,p**7)),p,7)
            shifted = smith(minus_id(power(t,2*p*p,p**8)),p,8)
            check("boundary_age", shifted == [1+v for v in vals],p,h,shifted)
            for k in range(1,7):
                check("boundary", sum(min(k+1,e) for e in vals) ==
                      p + boundary_length(h,p,k),p,h,k,vals)
            # Test the monomials 1,...,z^(p-2) on the image independently.
            for k in (1,2,3):
                m = p**k
                ann = monomial_annihilator(l,t,p,k)
                chi = [x-p*y for x,y in zip(f,h)]
                a = -chi[-1]
                test = all(x % m == 0 for x in chi[:-1]) and h[1] % p != 0 and (
                    sum(x*a**i for i,x in enumerate(h)) % m == 0)
                check("annihilator", test == ann,p,k,h)
    print("B -> D Smith, boundary lengths and moving-action conductor tests passed")


def carry(values, p):
    if any(x % p for x in values):
        raise ValueError("residual equation fails")
    return tuple(x//p % p for x in values)


def flattened(a):
    return tuple(x for row in a for x in row)


def variations():
    for p,n in [(3,3),(5,3),(5,5),(7,3),(7,5)]:
        nmat = companion([0]*n)
        t = plus_id(nmat)
        mats = [power(nmat,i,p) for i in range(p)]
        def defect(t):
            return carry(flattened(minus_id(power(t,p,p*p))),p)
        base = defect(t)
        cols = []
        for i,j in product(range(n),repeat=2):
            h = [[0]*n for _ in range(n)]
            h[i][j] = 1
            terms = [flattened(multiply(multiply(mats[a],h,p),mats[p-1-a],p))
                     for a in range(p)]
            col = tuple(sum(entries) % p for entries in zip(*terms))
            u = [row[:] for row in t]
            u[i][j] += p
            check("derivatives", defect(u) == tuple((x+y)%p for x,y in zip(base,col)))
            cols.append(col)
        expected = [flattened(mats[i]) for i in range(p-n,n)]
        check("D", obstruction(cols,base,p,n*n) == (len(expected),n == p))
        check("D", all(obstruction(cols,c,p,n*n)[1] for c in expected))
        hist = Counter()
        for coeff in product(range(p),repeat=len(expected)):
            v = list(base)
            for a,col in zip(coeff,expected):
                v = [(x+a*y)%p for x,y in zip(v,col)]
            r = smith([v[i:i+n] for i in range(0,n*n,n)],p,1).count(0)
            hist[r] += 1
        target = ({0:1, **{r:(p-1)*p**(r-1) for r in range(1,n+1)}}
                  if n == p else {n-1:p**len(expected)})
        check("D", hist == target, hist)
        if (p,n) == (3,3):
            alt = [[-2,1,0],[-3,1,1],[0,0,1]]
            check("D", base == (0,1,1,0,0,1,0,0,0) and not any(defect(alt)))
            check("D", all((x-y) % 3 == 0 for x,y in zip(flattened(t), flattened(alt))))
            # An integer cube check without modular reduction.
            cube = [[sum(alt[i][j]*alt[j][k]*alt[k][r] for j,k in product(range(3),repeat=2))
                     for r in range(3)] for i in range(3)]
            check("D", cube == identity(3))
            actual = Counter()
            for h in product(range(3),repeat=9):
                u = [[x+3*h[3*i+j] for j,x in enumerate(row)] for i,row in enumerate(t)]
                actual[defect(u)] += 1
            check("D", len(actual) == 27 and set(actual.values()) == {729})
        print("D p n",p,n,"variation dimension",len(expected),"distinct carries by rank",sorted(hist.items()))


# ASTRA121 masks in the original archive order.
SEED = [[8192, 128, 526856], [8240, 70, 640], [8224, 393670, 512], [8352, 393472, 33280],
 [32768, 131072, 35072], [32778, 524928, 524544], [32777, 65542, 384], [45113, 6, 128],
 [32776, 721542, 256], [4864, 656, 525312], [45834, 640, 524288], [6400, 393224, 33792],
 [47520, 393216, 32768], [4352, 393884, 1024], [4096, 4, 3200], [1, 86034, 337],
 [8192, 160, 8], [32768, 32768, 8], [16389, 20496, 852305], [16388, 22608, 196945],
 [16390, 6208, 197041], [16438, 64, 131232], [512, 13072, 394244], [16916, 12368, 131136],
 [4096, 1, 8], [17920, 12544, 451588], [17408, 553216, 414724], [19456, 544768, 873476],
 [16, 12362, 610], [256, 1, 4], [18000, 12288, 188480], [18080, 256, 172032],
 [16464, 12296, 57954], [17538, 530688, 135168], [16448, 79880, 12898], [512, 560, 4],
 [18497, 86024, 4160], [1092, 26624, 135232], [18768, 8, 49216], [19461, 20480, 856128],
 [2048, 806920, 21508], [2048, 300040, 4], [16384, 1024, 11], [128, 334080, 12800],
 [32, 32, 2], [19466, 524288, 593920], [16576, 71680, 12976], [17157, 16, 786496],
 [3072, 5120, 5], [16448, 101376, 2], [16384, 4096, 913332], [546, 832, 131072],
 [19460, 101475, 1], [273, 26, 64], [2184, 851968, 4096], [2, 531008, 196864],
 [16, 32835, 2], [19461, 71779, 1], [19468, 39008, 1], [19471, 6240, 1], [16592, 32768, 2],
 [16582, 6144, 135344], [16585, 65536, 4240]]
EXPORT = (
    b"eNqtWdtOGzEQfecr0D7CWtpjsdD2re1nrKKIilRJBApK+tSq/14T9uKxZ8bjFCFYsuv18dzPTP40p+3j66b5Mty1d2"
    b"2/apvD8WlzDJ+br8Ou3a+udzd3t/umbb4N+3a7ut7f9Lfb8PF7eBo+bsPTXRNe+/m8e12/Pu6Op/XL4Wmz9uvfm+Nh"
    b"/ePxtHkKuw39Q9v7VTv0n9v+Ybx+Ctf7ru3vV2GDX5vjy+lt5dC10o/D2yW8RW9DemFeiWS1m244P90NZ7hasLEsYc"
    b"AxbyhCM8c8b8C+QLE7FdvNRwtnf//g8k3PJ8xO0FUdgGzLqH7UXRW6A3eUFJ63PbshKx6zEhQ+g4ZiTPCmdDCtFRbO"
    b"LgdtzSw3NFebnnHnFF5LsDMnwiSjAV1yeDkuI3vrSo+BOaW/P4do8KKnJ+GeK3K5D5PQosnBu9psIifJUovdydBCTC"
    b"xS+1JWU2KbSC3GNqi6nWzBOmxzWkEWM37cWja1Bgyrk/HBeklgOYjR/Q7tYNgRSq2Ja1VYjLSEZfXTmMnz9IzqAk4O"
    b"62tqCCp8p4TMaRzyrllGETVgUvdkpCiylQqSwZNAvRAftHzaZO848E4CH/GN6AIRSuGtlE20KDR3o0eINnwTxxPBMv"
    b"HH1QL7Cz8+kn45QFZPZLdL6BeULAMlfo3pDabi9BFBTgi5SlLrVO6mspDqXDS7sxwgtpF6AiRVWj3AcmaxPnsm/oU6"
    b"BFIKmHyj5ZxzUQVhT5rXIeVCfHnR63l3od9JpYzcYMRGwfMkDy0H2+wikAlURxq/zOYqj1OrIK3+otxphpUAObmjWH"
    b"BZXxaTmpgxC41cId7SAqMxgJS95u7GBqkovKOcsih9qiox1/GmLAwlCnRzVJtPe8N0x6VPUo1OqpJc//PoJVWNu3rF"
    b"f5GRYiXOdHMjaThRtncpzhzrIFk/zi0rp3aeSBZlF/K6FBhhS3nqQ/vz86a22lbk7yB1Jde9S0sNqtqrYudQ1/y1wz"
    b"iW8+kx/Rhhy6/zHDp0YipkuEkL2uCtkGPKYwYY20qFxTkfQ8tTnc7U7Vdl9kkLudKzQqFAx5UXQh6muQP86C2dsELr"
    b"2eyJRmkElTgH0/yWB9gj3Uoh/WRn8sfbS2pZ7zD43IfFOU80l6S7ELK56iOezseqz4bQrkQNpTFuxURcHhPYOgeGzF"
    b"cwbTqUclA0CnVsXenxidWdRCosmgQtahYPSQ1uGDp4Qgot9NWBD+Scz/DgMQbMud2LrRLHH8vI9kmCF3Epfby8pFzs"
    b"4XWmhnUSlkru0n/+r5zxs09Uiu3AylWkrRDyKh0B6qQ95eg1+NqXaBC/1ZjEX/29+geK3gLx"
)

if __name__ == "__main__":
    tensor_path()
    clock_families()
    variations()
    gauss()
    penultimate()
    transfer()
    print("PASS", sum(counts.values()), dict(sorted(counts.items())))
