"""Independent finite falsification witnesses and arithmetic for the JL audit."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product

def need(test, message):
    if not test:
        raise ArithmeticError(message)

def phase_budget():
    # Compact schedule and a family of admissible integer successors.
    g, beta, alpha = Q(19, 128), Q(5, 16), Q(21, 32)
    a = g / Q(9, 8)
    need(a == Q(19, 144), 'support interpolation')
    need(1 - alpha - 2*g == Q(3, 64), 'light exponent')
    need(256*beta - 124*alpha == -Q(11, 8), 'wire exponent slope')
    need(2*3**129*2**124 <= 2**1408, 'wire coefficient using e<3')
    need(beta/2 - g == Q(1, 128), 'gate exponent margin')
    need(3*g - (Q(9, 8)-alpha)/2 >= g, 'end-run loss')
    words = list(product('LR', repeat=6))
    no_overlap = [w for w in words if 'RL' not in ''.join(w)]
    need(all(max(w.count('L'), w.count('R')) >= 3 for w in no_overlap), 'end-run length')
    need(len(no_overlap) == 7, 'monotone words')
    ell = 1024
    last = 0
    for n in range(64):
        following = 32*((9*ell)//256)
        need(35*ell <= 32*following <= 36*ell, 'level ratio')
        need((alpha*ell).denominator == (beta*ell).denominator == 1, 'sizes')
        if ell >= 2048:
            need(g*(following-ell) >= 27, 'descent factor')
        last += ell
        need(3*last <= 35*ell, 'Walsh depth')
        ell = following
    for name, start, multipliers in [('original', 1024, [Q(3, 2)]*9),
                                      ('compact', 304, [Q(37, 19)])]:
        exponent = Q(1,128) if name == 'original' else a
        log_constant = start
        for factor in multipliers:
            need(1 - 4*exponent >= Q(1,8), 'variance loss')
            need((2-factor)*exponent >= Q(1,256), 'entropy absorption')
            exponent *= factor
            log_constant = 9 + 2*log_constant
        b = Q(73,288)
        need(exponent-b >= Q(1,288) and exponent <= Q(1,2), 'final slack')
        need(4*b-1 == Q(1,72), 'tail series')
        print(name, 'a =', exponent, 'Q constant 2^', log_constant,
              'C0 = 9 * 2^', 48 + 4*log_constant)
    print('compact schedules = 64, switch patterns =', len(words),
          'without RL =', len(no_overlap), 'Walsh depths per p <=', Q(4*2*7*5*35,16*3))

def obstructions():
    energies = [(s+t)**2 for s,t in product((-1,1),repeat=2)]
    need(all(abs(y-2) == 2 for y in energies), 'two-block collision')
    print('diagonal JL two-block output energies =', energies, 'input = 2')
    # One nontrivial padded Cayley rotation on the second stride.
    for t in (Q(1), Q(1,2)):
        c,s = (1-t*t)/(1+t*t), 2*t/(1+t*t)
        need(c*c+s*s == 1, 'full rotation')
        full = ((1,0,0,0),(0,c,0,-s),(0,0,1,0),(0,s,0,c))
        for ni,no in ((2,3),(3,2)):
            cut = [row[:ni] for row in full[:no]]
            vectors = list(zip(*cut)) if no >= ni else cut
            error = max(abs(sum(a*b for a,b in zip(x,y)) - int(i==j))
                        for i,x in enumerate(vectors) for j,y in enumerate(vectors))
            need(error == s*s, 'crop witness')
        print('Hone t =', t, '2→3 and 3→2 Gram defects =', error)
    h = Q(1,10_000)
    # h/(1+h) < log(1+h) < h.
    need(h/2 < h < 4*h/(1+h)/2, 'Caelis radial branch')
    print('Caelis std(log r) <', h/2, 'and after fourth powers >', 2*h/(1+h))

def gram_ratio():
    def dot(u,v):
        return sum(a*b for a,b in zip(u,v))
    def scaled_det(rows):
        x,y,z = rows
        a,b,c = (dot(t,t) for t in rows)
        r,s,t = dot(x,y),dot(y,z),dot(z,x)
        return Q(a*b*c + 2*r*s*t - a*s*s - b*t*t - c*r*r, a*b*c)
    points = [v for v in product(range(-1,2),repeat=3) if any(v)]
    total = singular = 0
    for rows in combinations_with_replacement(points,3):
        before = scaled_det(rows)
        # Gram eigenvalues of diag(9,10,11)^2 range from 81 through 121.
        after = scaled_det([tuple(v*j for v,j in zip(row,(9,10,11))) for row in rows])
        need(81**2*before <= 121**2*after and 81**2*after <= 121**2*before,
             'normalised Gram transfer')
        total += 1
        singular += before == 0
    print('Caelis normalized determinant triples =', total, 'singular =', singular)

if __name__ == '__main__':
    phase_budget()
    obstructions()
    gram_ratio()
