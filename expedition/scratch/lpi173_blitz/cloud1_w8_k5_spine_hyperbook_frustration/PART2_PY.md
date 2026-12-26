```python
from itertools import combinations_with_replacement as multisets


def check(x):
    if not x:
        raise ValueError("certificate failed")


I = range(16)
E = [(a, b) for a in range(5) for b in range(a)]

cuts = [
    sum(((i >> a ^ i >> b) & 1) << k
        for k, (a, b) in enumerate(E))
    for i in I
]

P = [
    [
        min((i ^ j).bit_count(), 5 - (i ^ j).bit_count())
        for j in I
    ]
    for i in I
]


def F(m):
    return (
        (80 + 25*m) // 16
        - int(m % 16 in (0, 11) or m in (4, 9))
    )


seeds = """1111111111 0000000000000000
0100101010 0000000000100000
0100101010 0000000000200000
0101010100 0000000000000300
1000000011 0002010000010000
1000010001 0002000100000110
1000010011 0102000100011000
1000000011 0003000110110000
1000010011 0103000010100101
1100110011 1103000100200001
1010110011 0202101010100002
1010110011 0203000011100012
1000111111 0212200010100111
0100110110 1201010010211201
0100010011 0222011110201100
1110001111 1111111131101001
1100111001 2022220200202022
0110011101 2221122221102221"""

# Positive certificate families and negative boundary lifts.
for line in seeds.splitlines():
    a, b = line.split()
    s = int(a[::-1], 2)
    m = sum(map(int, b))

    for q in range(6):
        n = m + 16*q
        v = [
            (s ^ cuts[i]).bit_count()
            + sum((int(b[j]) + q)*P[i][j] for j in I)
            for i in I
        ]

        check(sum(v) == 80 + 25*n)
        check(min(v) == F(m) + 25*q)

        if q == 0 or m not in (4, 9):
            check(min(v) == F(n))
        else:
            check(min(v) == F(n) - 1)

# Verify the ten independent edge-character identities.
# Each page contributes -3 times its character.
# Each spine edge contributes either +8 or -8.
for k in range(10):
    w = [1 - 2*((x >> k) & 1) for x in cuts]
    check(sum(w) == 0)

    for j in I:
        check(
            sum(w[i]*P[i][j] for i in I)
            == -3*w[j]
        )

    for s in range(1024):
        check(
            sum(w[i]*(cuts[i] ^ s).bit_count() for i in I)
            == 8*(2*((s >> k) & 1) - 1)
        )

# Exhaust all candidate slack multisets for the four
# forbidden averaging targets.
#
# Residues 0 and 11 have total slack 0 and 3 respectively.
# Their obstruction is independent of the uniform block count.
#
# The two exceptional boundaries have slack 4 and 1.
# Any surviving edge correlations force a balanced spine,
# where a switch costs at most 2m.
for m in (0, 11, 4, 9):
    t = F(m) + 1

    for y in multisets(I, 80 + 25*m - 16*t):
        r = [
            sum(1 - 2*((cuts[i] >> k) & 1) for i in y) % 3
            for k in range(10)
        ]

        if 0 in r:
            continue

        s = sum((x == 2) << k for k, x in enumerate(r))
        check(m in (4, 9) and s in cuts and t > 2*m)

print("OK")
```

1. **Exact theorem:** Let \(G_m=K_5\vee mK_1\) for every integer \(m\ge0\).
2. Define \(A_m=\lfloor(80+25m)/16\rfloor\).
3. **\(F(G_m)=A_m-\mathbf1_{\{m\bmod16\in\{0,11\}\,\lor\,m\in\{4,9\}\}}\).**
4. Universal averaging gives \(16\ell\le80+25m\).
5. Residues \(0,11\pmod{16}\) permanently lose one unit.
6. The additional boundary exceptions are \(F(G_4)=10\) and \(F(G_9)=18\).
7. Eighteen explicit seed signings establish matching lower bounds.
8. Uniform sixteen-page blocks yield \(F(G_{m+16})=F(G_m)+25\) for \(m\ge10\).
9. Unit switching defect forces a balanced spine and \(m\ge25\).
10. Pure-`Init` Lean 4.36.0 passed with warnings as errors, and the independent integer oracle returned `OK`.