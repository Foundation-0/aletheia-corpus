"""Standalone audit of the exported cells, using only Python's standard library."""
import cmath
import copy
from fractions import Fraction as Q
import hashlib
from itertools import product
import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
SQ = math.sqrt(3)
FAMILIES = {"triangular": (1, Q(1)), "kagome": (2, Q(0)), "braced 0.1": (2, Q(1, 10)),
            "braced 0.2": (2, Q(1, 5)), "every third 0.1": (3, Q(1, 10)), "hexagonal": (3, Q(0))}
HEX = "hexagonal"
THIRD = "every third 0.1"


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def near(a, b, message, tol=2e-9):
    require(math.isclose(a, b, rel_tol=tol, abs_tol=1e-13), message)


def vector(i, j):
    # Physical coordinates are (x, sqrt(3)*y).
    return Q(2*i+j, 2), Q(j, 2)


def network(name, weight=None):
    """Generate neighbours by the integer quadratic form, then remove or thin bars."""
    m, w = FAMILIES[name]
    if weight is not None:
        w = weight
    require(w >= 0, "negative thickness")
    vertices = list(product(range(m), repeat=2))
    def void(i, j):
        if name == HEX:
            return (i-j) % 3 == 0
        return m == 2 and i % 2 == j % 2 == 1
    edges = []
    for a in vertices:
        i, j = a
        for u, v in product(range(-1, 2), range(2)):
            if u*u+u*v+v*v != 1 or (v == 0 and u < 0):
                continue
            h, k = i+u, j+v
            b = h % m, k % m
            t = Q(1)
            if name == THIRD:
                if (i*v-j*u) % 3:
                    t = w
            elif void(i, j) or void(h, k):
                t = w
            if t:
                edges.append((a, b, h//m, k//m, *vector(u, v), t))
    return sorted({a for e in edges for a in e[:2]}), edges


def geometry(c):
    name, t = c["name"], c["T"]
    m = FAMILIES[name][0]
    require(c["period"] == m and 0 < t < .15, "period or slenderness")
    for pair, expected in zip(c["cell"], ((m, 0), (m/2, SQ*m/2)), strict=True):
        for x, y in zip(pair, expected, strict=True):
            near(x, y, "cell vectors")
    labels = []
    for x, y in c["nodes"]:
        j = round(y*2/SQ)
        i = round(x-j/2)
        near(x, i+j/2, "node x")
        near(y, SQ*j/2, "node y")
        labels.append((i, j))
    nodes, edges = network(name)
    require(sorted(labels) == nodes, "node set")
    expected = {(a, b, p, q): w for a, b, p, q, _, _, w in edges}
    for a, b, p, q, th in c["struts"]:
        require(all(type(i) is int for i in (a, b, p, q)) and
                0 <= a < len(nodes) and 0 <= b < len(nodes), "edge index")
        key = labels[a], labels[b], p, q
        require(key in expected, "wrong edge, wrap or multiplicity")
        near(th, t*float(expected.pop(key)), "edge thickness")
    require(not expected, "missing edge")
    return nodes, edges


def rank(rows):
    """Reduce a stream of rational rows against a dictionary of normalised pivots."""
    basis = {}
    for row in rows:
        v = list(map(Q, row))
        for i in range(len(v)):
            if v[i] == 0:
                continue
            if i not in basis:
                basis[i] = [a/v[i] for a in v]
                break
            v = [a-v[i]*b for a, b in zip(v, basis[i])]
    return len(basis)


def balanced(rays):
    # The coefficients of eps_xx, 2*sqrt(3)*eps_xy and eps_yy give all affine strains.
    for n in range(3):
        for axis in (0, 1):
            f = sum(w*(x*x, x*y, 3*y*y)[n]*(x, y)[axis] for x, y, w in rays)
            require(f == 0, "nonzero nodal force")


def algebra(name, nodes, edges):
    rows, weighted, tensor = [], [], {}
    stars = {a: [] for a in nodes}
    mass = sum(e[-1] for e in edges)
    for a, b, _, _, x, y, w in edges:
        require(x*x+3*y*y == 1 and w > 0, "unit direction or weight")
        stars[a].append((x, y, w))
        stars[b].append((-x, -y, w))
        row = [((i == b)-(i == a))*s for i in nodes for s in (x, 3*y)]
        rows.append(row)
        weighted.append([w*s for s in row])
    r = rank(rows)
    require(r == rank(zip(*rows)) == rank(weighted), "transpose or row scaling")
    j, b = len(nodes), len(edges)
    s, m = b-r, 2*j-r
    require(s-m == b-2*j, "Maxwell-Calladine")
    if name != HEX:
        for rays in stars.values():
            balanced(rays)
        for idx in product((0, 1), repeat=4):
            k = sum(idx)
            # For odd k the omitted factor sqrt(3) multiplies zero.
            entry = sum(e[-1]*e[-3]**(4-k)*e[-2]**k * 3**(k//2) for e in edges) / mass
            require(entry == (Q(3, 8), 0, Q(1, 8), 0, Q(3, 8))[k], "fourth moment")
            tensor["".join(str(i+1) for i in idx)] = str(entry)
        c11, c12, c22 = (Q(tensor[k]) for k in ("1111", "1122", "2222"))
        require(c11-c12*c12/c22 == c12/c22 == Q(1, 3), "free transverse contraction")
    return dict(j=j, b=b, rank=r, self_stress=s, modes=m, tensor_per_r=tensor)


def rotation():
    # A uniaxial trial with Poisson contraction 1/3 in three directions.
    # Coordinates are rational in the same scaled basis, even for oblique bars.
    directions = [vector(1, 0), vector(0, 1), vector(-1, 1)]
    bars = [(Q(1-3*i*i, 1+3*i*i), Q(2*i, 1+3*i*i), Q(i+1, 91)) for i in range(13)]
    trials = []
    for a, b in directions:
        trials.append(sum(w*((4*(x*a+3*y*b)**2-1)/3)**2 for x, y, w in bars))
    require(sum(trials) == sum(w for _, _, w in bars) == 1, "rotation average")
    return dict(exact_sum=str(sum(trials)), energies=list(map(float, trials)))


def overlap(name, nodes, edges):
    """Return A,B for union density A*z-B*z^2 where z = thick width / sqrt(3)."""
    m = FAMILIES[name][0]
    a = 2*sum(e[-1] for e in edges)/m**2
    if name == HEX:
        # Three 120-degree half-strip pairs at each of six vertices.
        return a, Q(1)
    correction = Q(0)
    for n in nodes:
        widths = [e[-1] for e in edges if e[0] == n]
        require(len(widths) in (2, 3), "line count")
        correction += sum(u*v for i, u in enumerate(widths) for v in widths[i+1:])
        if len(widths) == 3:
            # In two normal coordinates the third strip clips a rectangle by |u+v| <= c/2.
            u, v, c = widths
            def below(t):
                pos = lambda z: max(Q(0), z)**2
                return (pos(t)-pos(t-u)-pos(t-v)+pos(t-u-v))/2
            correction -= below((u+v+c)/2)-below((u+v-c)/2)
    return a, 4*correction/m**2


def add_square(matrix, form, scale):
    for i, a in form.items():
        for j, b in form.items():
            matrix[i][j] += scale*a*b


def combine(*items):
    result = {}
    for factor, form in items:
        for i, v in form.items():
            result[i] = result.get(i, 0) + factor*v
    return {i: v for i, v in result.items() if v}


def frame(nodes, edges, z, axis=0):
    """Exact unit-extension minimum, including free transverse and shear strains.
    All translations and rotations are in scaled coordinates. Index 0 is prescribed.
    Return E, nu, and the axial strain of every bar under this extension.
    """
    n = 3*len(nodes)+1
    h = [[Q(0)]*n for _ in range(n)]
    bars = []
    for a, b, p, q, x, y, w in edges:
        # u_affine = (ex*x + sqrt(3)*gamma*Y, ey*Y), Y = sqrt(3)*y.
        dx, dy = {axis: x, 2: 3*y}, {1-axis: y}
        for node, sign in ((a, -1), (b, 1)):
            idx = nodes.index(node)
            if idx:
                dx[3*idx], dy[3*idx+1] = sign, sign
        stretch = combine((x, dx), (3*y, dy))
        spin = combine((x, dy), (-y, dx))
        ra, rb = ({3*nodes.index(v)+2 if nodes.index(v) else n-1: Q(1)} for v in (a, b))
        # Twice bending energy = t^3 [(mean rotation - chord)^2 + difference^2/12].
        avg = combine((Q(1, 2), ra), (Q(1, 2), rb), (-1, spin))
        diff = combine((1, ra), (-1, rb))
        add_square(h, stretch, w*z)
        add_square(h, avg, 9*(w*z)**3)
        add_square(h, diff, 9*(w*z)**3/12)
        bars.append(stretch)
    # Eliminate in reverse order and recover the minimiser by substitution.
    for k in range(n-1, 0, -1):
        require(h[k][k] > 0, "frame pivot")
        for i in range(k):
            if h[i][k]:
                d = h[i][k]/h[k][k]
                for j in range(k):
                    h[i][j] -= d*h[k][j]
    u = [Q(1)]
    for k in range(1, n):
        u.append(-sum(h[k][i]*u[i] for i in range(k))/h[k][k])
    require(u[2] == 0, "unexpected extension-shear coupling")
    m = 1+max(i for i, _ in nodes)
    return 2*h[0][0]/m**2, -u[1], [sum(t*u[i] for i, t in bar.items()) for bar in bars]


def beam(c, s, length, t, axial_force=0.):
    """Quadrature of the cubic transverse displacement. Strain and end curvatures
    also give fibre stresses directly, without a force recovery matrix."""
    stretch = [-c/length, -s/length, 0., c/length, s/length, 0.]
    slope = [s/length, -c/length, 0., -s/length, c/length, 0.]
    def curvature(x):
        v = [a*(6-12*x)/length for a in slope]
        v[2], v[5] = (6*x-4)/length, (6*x-2)/length
        return v
    terms = [(t*length, stretch)]
    for x, weight in ((.5, 4/9), (.5-math.sqrt(.15), 5/18), (.5+math.sqrt(.15), 5/18)):
        terms.append((t**3*length*weight/12, curvature(x)))
        if axial_force:
            d = [a*6*x*(1-x) for a in slope]
            d[2], d[5] = 1-4*x+3*x*x, 3*x*x-2*x
            terms.append((axial_force*length*weight, d))
    k = [[sum(w*v[i]*v[j] for w, v in terms) for j in range(6)] for i in range(6)]
    return k, (stretch, curvature(0), curvature(1))


def eliminate(upper, rhs=None):
    """Sparse LDL* on the upper triangle. With no load, test positive definiteness."""
    for i, row in enumerate(upper):
        pivot = row.pop(i, 0).real
        if not pivot > 0:
            require(rhs is None, "singular crack patch")
            return False
        for k, a in row.items():
            f = a.conjugate()/pivot
            target = upper[k]
            for j, v in row.items():
                if j >= k:
                    target[j] = target.get(j, 0)-f*v
            if rhs is not None:
                rhs[k] -= f*rhs[i]
        row[i] = pivot
    if rhs is None:
        return True
    for i in reversed(range(len(upper))):
        row = upper[i]
        rhs[i] = (rhs[i]-sum(v*rhs[j] for j, v in row.items() if i != j))/row[i]
    return rhs


def check_phase(c, nodes, edges, z, ne):
    """Bracket the loss of positive definiteness at the exported Bloch wave vector."""
    suffix = "" if ne == 2 else "_refined"
    value = c["buckling"+suffix]
    axis, x, y = c["phase"+suffix]
    require(axis in (0, 1) and value > 0 and abs(x) <= .5 and abs(y) <= .5, "phase")
    require((x, y) == (.004, .0023) or all(abs(q*(12 if ne == 2 else 24) -
            round(q*(12 if ne == 2 else 24))) < 1e-12 for q in (x, y)), "phase grid")
    _, _, tension = frame(nodes, edges, z, axis)
    def positive(scale):
        remove = 2 if x == y == 0 else 0
        size = 3*(len(nodes)+(ne-1)*len(edges))-remove
        upper = [{} for _ in range(size)]
        for i, (a, b, p, q, dx, dy, w) in enumerate(edges):
            t = c["T"]*float(w)
            k, _ = beam(float(dx), SQ*float(dy), 1/ne, t, -scale*t*float(tension[i]))
            phase = cmath.exp(2j*math.pi*(p*x+q*y))
            chain = [nodes.index(a)] + [len(nodes)+i*(ne-1)+j for j in range(ne-1)] + [nodes.index(b)]
            for e in range(ne):
                ii = [3*r+j-remove for r in chain[e:e+2] for j in range(3)]
                for u, r in enumerate(ii):
                    if r < 0:
                        continue
                    for v, col in enumerate(ii):
                        if col < r:
                            continue
                        aij = k[u][v]
                        if e+1 == ne and (u < 3) != (v < 3):
                            aij *= phase if u < 3 else phase.conjugate()
                        upper[r][col] = upper[r].get(col, 0)+aij
        return eliminate(upper)
    require(positive(0) and positive(value*(1-2e-5)) and not positive(value*(1+2e-5)),
            "static eigenvalue bracket")


def boundary(x, y, E, nu):
    # Equivalent complex displacement, with the full angular factor.
    r, a = abs(complex(x, y)), math.atan2(y, x)
    f = math.sqrt(r/(2*math.pi))/E
    u = f*((3-nu)-(1+nu)*math.cos(a))*cmath.exp(.5j*a)
    return u.real, u.imag, -2*f*math.sin(.5*a)/r


def small_patch(c, width):
    """Tile by cell translations. Reassemble after actual deletions up to first heavy break."""
    name = c["name"]
    m = c["period"]
    _, edges = network(name)
    pos, members = {}, []
    for i, j in product(range(-12, 13), range(-9, 10)):
        for a, b, p, q, dx, dy, w in edges:
            start = i*m+a[0], j*m+a[1]
            end = (i+p)*m+b[0], (j+q)*m+b[1]
            x, y = start[0]+start[1]/2-.5, SQ*(start[1]/2-1/6)
            ex, ey = float(dx), SQ*float(dy)
            if max(abs(x), abs(y), abs(x+ex), abs(y+ey)) > 6:
                continue
            pos[start], pos[end] = (x, y), (x+ex, y+ey)
            if y*(y+ey) < 0 and x-y*ex/ey < 0:
                continue
            t = c["T"]*float(w)
            members.append((start, end, t, w == 1, *beam(ex, ey, 1., t)))
    rim = max(max(map(abs, v)) for v in pos.values())-width
    prescribed = {p: boundary(*v, c["E"], c["nu"]) for p, v in pos.items() if max(map(abs, v)) > rim}
    steps = []
    for _ in range(12):
        free = sorted({p for e in members for p in e[:2] if p not in prescribed}, key=lambda v: (v[1], v[0]))
        idx = {p: i*3 for i, p in enumerate(free)}
        h, f = [{} for _ in range(3*len(free))], [0.]*(3*len(free))
        for a, b, _, _, mat, _ in members:
            for i, p in enumerate((a, b)):
                if p in prescribed:
                    continue
                for k in range(3):
                    row = idx[p]+k
                    for j, q in enumerate((a, b)):
                        for l in range(3):
                            v = mat[3*i+k][3*j+l]
                            if q in prescribed:
                                f[row] -= v*prescribed[q][l]
                            elif idx[q]+l >= row:
                                col = idx[q]+l
                                h[row][col] = h[row].get(col, 0.)+v
        sol = eliminate(h, f)
        stresses = {}
        for i, (a, b, t, _, _, forms) in enumerate(members):
            if a in prescribed or b in prescribed:
                continue
            u = sol[idx[a]:idx[a]+3]+sol[idx[b]:idx[b]+3]
            ext, left, right = [sum(v*d for v, d in zip(row, u)) for row in forms]
            stresses[i] = ext+.5*t*max(abs(left), abs(right))
        worst = max(stresses, key=stresses.get)
        require(stresses[worst] > 0, "no positive stress")
        steps.append(1/stresses[worst])
        if members.pop(worst)[3]:
            return steps
    raise RuntimeError("no backbone fracture")


def counts(name, d):
    expected = {"triangular": (1, 3, 0, 3, 2), "kagome": (3, 6, 3, 3, 3),
                THIRD: (9, 27, 16, 11, 2), HEX: (6, 9, 8, 1, 4)}
    actual = tuple(d[k] for k in ("j", "b", "rank", "self_stress", "modes"))
    require(actual == expected.get(name, (4, 12, 6, 6, 2)), "wrong rank or nullity")


def hs(E, r):
    require(0 < r <= 1 and 0 < E <= r/(3-2*r), "Hashin-Shtrikman violation")


def pin_bound(E, r):
    require(0 <= E <= r/3, "isotropic pin bound")


def residual(backbone, w):
    require(w >= 0 and backbone >= Q(1, 3)/(1+w), "backbone bound")


def sweep_weights():
    # At fixed total centreline volume 1, independently remove all thin-line bars.
    table = {}
    for w in (Q(0), Q(1, 10**9), Q(1, 10), Q(1, 5), Q(1), Q(3), Q(10**9)):
        n, e = network("kagome", w)
        pre = algebra("kagome", n, e)
        counts("braced" if w else "kagome", pre)
        core = [bar for bar in e if all(not (i%2 and j%2) for i, j in bar[:2])]
        post = algebra("kagome", sorted({v for bar in core for v in bar[:2]}), core)
        counts("kagome", post)
        remaining = sum(b[-1] for b in core)/sum(b[-1] for b in e)
        require(remaining == 1/(1+w), "residual mass")
        residual(remaining/3, w)
        table[str(w)] = str(remaining/3)
    return table


def fracture(c):
    tips = c["K_tips"]
    require(c["complete"] is True and c["small_complete"] is True, "incomplete fracture")
    require(len(tips) == len(c["before_heavy"]) == len(c["end_on_plane"]) == c["period"], "tip coverage")
    require(all(type(v) is bool for v in c["end_on_plane"]), "tip flag")
    require(all(type(v) is int and v >= 0 for v in c["before_heavy"]), "break index")
    require(all(0 < c["K_first"] <= k <= h for k, h in tips), "load order")
    require(c["K_heavy"] == min(k for k, h in tips) and c["K_two"] == min(h for k, h in tips),
            "tip minima")
    lo, hi = c["K_small_patch"]
    require(0 < lo <= hi, "small patch order")
    if c["name"].startswith("braced"):
        require(min(c["before_heavy"]) > 0, "backbone broke first")
    elif c["name"] != THIRD:
        require(max(c["before_heavy"]) == 0 and c["K_first"] == c["K_heavy"], "spurious brace")
    return lo/c["K_heavy"]-1


def cell_check(c, exact):
    nodes, edges = geometry(c)
    name = c["name"]
    if name not in exact:
        d = algebra(name, nodes, edges)
        counts(name, d)
        exact[name] = d
    # A rational representative of the recorded thickness, not an exact solution
    # of the generally irrational quadratic equation for prescribed union area.
    z = Q(str(c["T"]/SQ))
    a, b = overlap(name, nodes, edges)
    r, rho = a*z, a*z-b*z*z
    near(r, c["rho_centreline"], "centreline volume")
    near(rho, c["rho"], "union volume")
    require(0 < rho < r < 1 and a-2*b*z > 0, "overlap regime")
    E, nu, _ = frame(nodes, edges, z)
    Ey, _, _ = frame(nodes, edges, z, 1)
    require(E == Ey, "anisotropic axial response")
    near(E, c["E"], "periodic modulus")
    near(nu, c["nu"], "periodic Poisson ratio")
    near(c["iso"], 1, "shear isotropy")
    hs(E, rho)
    hs(E, r)
    hs(c["E"], c["rho"])
    pin_bound(r/3, r)
    near(E*(3-2*rho)/rho, c["E_HS"], "reported HS fraction")
    # Honeycomb has no pin stiffness under relaxed extension.
    base = int(name != HEX)
    coefficient = (3*E/r-base)/(3*z*z)
    half = (6*frame(nodes, edges, z/2)[0]/r-base)/(3*z*z/4)
    require(0 < coefficient and abs(coefficient/half-1) < Q(1, 25), "bending order")
    for ne in (2, 3):
        check_phase(c, nodes, edges, z, ne)
    size = fracture(c)
    result = dict(A=str(a), B=str(b), rho_centreline=float(r), overlap=float(r-rho),
                  HS_union=float(E*(3-2*rho)/rho), HS_centreline=float(E*(3-2*r)/r),
                  bending=float(coefficient), bending_half=float(half), half_patch_change=size,
                  buckling_change=c["buckling_refined"]/c["buckling"]-1)
    if name.startswith("braced"):
        w = FAMILIES[name][1]
        post = frame(*network("kagome"), z)[0]
        residual(post/r, w)
        result["frame_after_loss"] = float(post)
        result["frame_fraction_left"] = float(post/E)
    return result


def patch_check(patch, values):
    near(patch["K_first"], values[0], "first load", 1e-8)
    near(patch["K_heavy"], max(values), "backbone load", 1e-8)
    require(patch["before_heavy"] == len(values)-1, "crack sequence")


def specimen_check(row):
    require(row["failed"] is False and 0 <= row["max_residual"] <= 1.01e-8, "unbalanced specimen")
    require(row["unchecked_stability"] == 0, "unchecked state")
    require(0 < row["at"] <= row["end"] <= .1 and 0 < row["first_increment"] <= row["end"],
            "specimen load history")
    require(min(row["peak"], row["sea"], row["E"]) > 0 and row["broken"] >= 0, "specimen measures")


def comparisons(data, cells):
    index = {}
    for row in data["specimens"]:
        specimen_check(row)
        key = tuple(row[k] for k in ("name", "mode", "notched", "cells", "elements"))
        require(key not in index, "duplicate specimen")
        index[key] = row
    require(len(index) == 25, "specimen coverage")
    result = {}
    for name in sorted(set(FAMILIES)-{THIRD}):
        trend = [cells[name, r] for r in (.03, .05, .1)]
        x, y = [[math.log(c[k]) for c in trend] for k in ("rho", "K_heavy")]
        avg = sum(x)/3
        slope = sum((i-avg)*j for i, j in zip(x, y))/sum((i-avg)**2 for i in x)
        loads = []
        for width, patch in zip((1.01, 2.01), data["patches"][name], strict=True):
            values = small_patch(trend[-1], width)
            patch_check(patch, values)
            loads.append(values)
        g, small, free = data["grips"][name]
        require(min(g, small, free) > 0, "grip values")
        near(g, index[name, "tension", 0, 8, 3]["E"], "grip probe", 1e-6)
        co, fine = (index[name, "compression", 0, 8, k] for k in (3, 5))
        mini, big = (index[name, "tension", 1, k, 3] for k in (8, 16))
        damage = data["damaged_stiffness"][name]
        require(len(damage) == 4 and all(0 < worst <= mean for mean, worst in damage), "damage order")
        if name != HEX:
            mean, low, high = data["damaged_toughness"][name]
            require(0 < low <= mean <= high, "damaged load order")
        result[name] = dict(fitted_slope=slope, endpoint_slope=(y[2]-y[0])/(x[2]-x[0]),
                            adjacent_slopes=[(y[i+1]-y[i])/(x[i+1]-x[i]) for i in range(2)],
                            small_patch_loads=loads, rim_change=max(loads[1])/max(loads[0])-1,
                            compression_peak_change=fine["peak"]/co["peak"]-1,
                            compression_work_change=fine["sea"]/co["sea"]-1,
                            notch_peak_change=big["peak"]/mini["peak"]-1,
                            grip_rotation_change=free/small-1, step_change=g/small-1)
    return result


def controls(cells, data, exact, comparisons):
    rejected = {}
    def reject(label, call, reason):
        try:
            call()
        except RuntimeError as exc:
            require(str(exc) == reason, f"{label} failed for the wrong reason")
            rejected[label] = reason
        else:
            raise RuntimeError("accepted control "+label)

    a = (Q(1), Q(0), Q(1))
    balanced([a, (-1, 0, 1)])
    reject("two unequal bars", lambda: balanced([a, (-1, 0, 2)]), "nonzero nodal force")
    reject("two bars at 120 degrees", lambda: balanced([a, (Q(-1, 2), Q(1, 2), 1)]), "nonzero nodal force")
    reject("deleted half line", lambda: balanced([a]), "nonzero nodal force")
    nodes, edges = network("braced 0.1")
    edges[0] = (*edges[0][:-1], 2*edges[0][-1])
    reject("periodic force imbalance", lambda: algebra("braced 0.1", nodes, edges), "nonzero nodal force")
    reject("negative brace", lambda: network("kagome", Q(-1)), "negative thickness")
    reject("lost mode", lambda: counts("kagome", dict(exact["kagome"], modes=2)), "wrong rank or nullity")
    reject("stretched bound", lambda: pin_bound(Q(34, 100), Q(1)), "isotropic pin bound")
    reject("above continuum bound", lambda: hs(Q(1, 27), Q(1, 10)), "Hashin-Shtrikman violation")
    reject("damaged backbone", lambda: residual(Q(0), Q(1, 10)), "backbone bound")
    src = cells["braced 0.1", .1]
    for label, change, msg in (
        ("cut bar", lambda c: c["struts"].pop(), "missing edge"),
        ("wrong image", lambda c: c["struts"][0].__setitem__(2, 3), "wrong edge, wrap or multiplicity"),
        ("one thick bar", lambda c: c["struts"][0].__setitem__(4, .1), "edge thickness"),
        ("moved joint", lambda c: c["nodes"][1].__setitem__(0, 1.01), "node x"),
        ("duplicate bar", lambda c: c["struts"].append(c["struts"][0]), "wrong edge, wrap or multiplicity"),
        ("mass relabelling", lambda c: c.update(rho=c["rho_centreline"]), "union volume"),
        ("wrong modulus", lambda c: c.update(E=c["E"]*1.001), "periodic modulus"),
        ("false buckling", lambda c: c.update(buckling=2*c["buckling"]), "static eigenvalue bracket"),
        ("false completion", lambda c: c.update(complete=False), "incomplete fracture"),
        ("altered minimum", lambda c: c.update(K_heavy=c["K_heavy"]*.99), "tip minima"),
        ("false break order", lambda c: c.update(before_heavy=[0, 0]), "backbone broke first")):
        copy_cell = copy.deepcopy(src)
        change(copy_cell)
        reject(label, lambda: cell_check(copy_cell, exact), msg)
    patch = dict(data["patches"]["kagome"][0], K_heavy=.3)
    reject("inflated toughness", lambda: patch_check(patch, comparisons["kagome"]["small_patch_loads"][0]),
           "backbone load")
    reject("unconverged", lambda: specimen_check(dict(data["specimens"][0], failed=True)), "unbalanced specimen")
    return rejected


def finite(x):
    if isinstance(x, dict):
        for v in x.values():
            finite(v)
    elif isinstance(x, list):
        for v in x:
            finite(v)
    elif isinstance(x, float):
        require(math.isfinite(x), "nonfinite data")


def unique(pairs):
    d = dict(pairs)
    require(len(d) == len(pairs), "duplicate JSON field")
    return d


def audit(raw):
    data = json.loads(raw, object_pairs_hook=unique)
    finite(data)
    cells = {(c["name"], c["rho"]): c for c in data["cells"]}
    expected = {(n, r) for n in FAMILIES for r in (.1, .05, .03) if r == .1 or n != THIRD}
    require(set(cells) == expected and len(cells) == len(data["cells"]), "cell coverage")
    exact, sweep = {}, {}
    for (name, rho), c in sorted(cells.items()):
        require(c["key"] == f"{name}@{rho}", "cell key")
        sweep[c["key"]] = cell_check(c, exact)
    trends = comparisons(data, cells)
    negatives = controls(cells, data, exact, trends)
    crossings = [flag for c in cells.values() for flag in c["end_on_plane"]]
    return dict(results_sha256=hashlib.sha256(raw).hexdigest(), exact=exact, cells=sweep,
                rotation_trials=rotation(), residual_E_per_r=sweep_weights(), comparisons=trends,
                rejected=negatives, rejection_count=len(negatives), attempted=len(negatives),
                off_plane=sum(not f for f in crossings), tip_runs=len(crossings),
                max_abs_ledger=max(abs(c["ledger"]) for c in data["specimens"]),
                verdicts={"pin_algebra": "VERIFIED", "finite_frames": "PARTIAL",
                          "fracture_limit": "PARTIAL", "dynamic_dispersion": "OBSTRUCTION"})


if __name__ == "__main__":
    source = Path(sys.argv[1]) if len(sys.argv) == 2 else ROOT/"results.json"
    require(len(sys.argv) <= 2, "usage: audit_verifier.py [results.json]")
    print(json.dumps(audit(source.read_bytes()), indent=2, sort_keys=True, allow_nan=False))
