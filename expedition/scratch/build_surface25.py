from itertools import combinations

def build_rotated_surface_code(L: int):
    # L x L data qubits indexed r*L + c (0 <= r, c < L), L odd
    n = L * L
    def q(r, c):
        return r * L + c

    hx = []
    hz = []
    # Bulk plaquettes: (r, c) for 0 <= r < L-1, 0 <= c < L-1
    # Checkerboard: (r + c) % 2 == 0 -> X plaquette, (r + c) % 2 == 1 -> Z plaquette
    for r in range(L - 1):
        for c in range(L - 1):
            mask = (1 << q(r, c)) | (1 << q(r, c + 1)) | (1 << q(r + 1, c)) | (1 << q(r + 1, c + 1))
            if (r + c) % 2 == 0:
                hx.append(mask)
            else:
                hz.append(mask)
    # Boundary weight-2 stabilizers:
    # Top/bottom boundaries get Z stabilizers where checkerboard continues with (r+c)%2==1
    # r = -1 -> (-1 + c) % 2 == 1 <=> c % 2 == 0 -> Z on (0, c), (0, c+1)
    # r = L-1 -> (L-1 + c) % 2 == 1 <=> c % 2 == 1 (since L odd => L-1 even) -> Z on (L-1, c), (L-1, c+1)
    for c in range(0, L - 1, 2):
        hz.append((1 << q(0, c)) | (1 << q(0, c + 1)))
    for c in range(1, L - 1, 2):
        hz.append((1 << q(L - 1, c)) | (1 << q(L - 1, c + 1)))
    # Left/right boundaries get X stabilizers where checkerboard continues with (r+c)%2==0
    # c = -1 -> (r - 1) % 2 == 0 <=> r % 2 == 1 -> X on (r, 0), (r+1, 0)
    # c = L-1 -> (r + L - 1) % 2 == 0 <=> r % 2 == 0 -> X on (r, L-1), (r+1, L-1)
    for r in range(1, L - 1, 2):
        hx.append((1 << q(r, 0)) | (1 << q(r + 1, 0)))
    for r in range(0, L - 1, 2):
        hx.append((1 << q(r, L - 1)) | (1 << q(r + 1, L - 1)))
    return n, hx, hz

def f2_rref(rows, n):
    mat = [r for r in rows]
    pivots = []
    r_idx = 0
    for col in range(n):
        bit = 1 << col
        found = -1
        for i in range(r_idx, len(mat)):
            if mat[i] & bit:
                found = i
                break
        if found == -1:
            continue
        mat[r_idx], mat[found] = mat[found], mat[r_idx]
        for i in range(len(mat)):
            if i != r_idx and (mat[i] & bit):
                mat[i] ^= mat[r_idx]
        pivots.append(col)
        r_idx += 1
    return mat[:r_idx], pivots

def in_rowspan(v, basis, pivots):
    cur = v
    for row, pc in zip(basis, pivots):
        if (cur >> pc) & 1:
            cur ^= row
    return cur == 0

def exact_distance(n, check_rows, stab_rows):
    # d = min wt(v in ker(check_rows) \ rowspan(stab_rows))
    sb, sp = f2_rref(stab_rows, n)
    for w in range(1, n + 1):
        for comb in combinations(range(n), w):
            v = 0
            for idx in comb:
                v |= 1 << idx
            ok = True
            for r in check_rows:
                if (v & r).bit_count() & 1:
                    ok = False
                    break
            if ok and not in_rowspan(v, sb, sp):
                return w, v
    return None, None

n, hx, hz = build_rotated_surface_code(5)
orth = all(((a & b).bit_count() & 1) == 0 for a in hx for b in hz)
bx, _ = f2_rref(hx, n)
bz, _ = f2_rref(hz, n)
rx, rz = len(bx), len(bz)
k = n - rx - rz
dx, vx = exact_distance(n, hz, hx)
dz, vz = exact_distance(n, hx, hz)
w_max = max(r.bit_count() for r in hx + hz)
stab_min = min(r.bit_count() for r in hx + hz)
print(f"Rotated surface L=5: n={n}, rx={rx}, rz={rz}, k={k}, orth={orth}")
print(f"dx={dx} (witness={vx}), dz={dz} (witness={vz}), w_max={w_max}, stab_min={stab_min}")
print("hx =", hx)
print("hz =", hz)
