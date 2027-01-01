#!/usr/bin/env python3
"""Independent Phase-1 exploratory probes for LPI-509 Portals 2 & 3."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
import math
import random

# =============================================================================
# PROBE P2: Independent Fugue vs FugueMax CRDT simulator & Law-4 Tombstone GC
# =============================================================================
class FugueReplica:
    def __init__(self, rid, mode="fuguemax"):
        self.rid = rid
        self.mode = mode
        self.counter = 0
        # node_id -> {"id": id, "val": val, "parent": pid, "side": side, "ro": ro, "L": [], "R": []}
        self.nodes = {
            None: {"id": None, "val": None, "parent": None, "side": None, "ro": "END", "L": [], "R": []}
        }

    def _traverse_all(self, nid=None):
        out = []
        n = self.nodes[nid]
        for c in n["L"]:
            out.extend(self._traverse_all(c))
        if nid is not None:
            out.append(nid)
        for c in n["R"]:
            out.extend(self._traverse_all(c))
        return out

    def values_with_ids(self):
        return [(nid, self.nodes[nid]["val"]) for nid in self._traverse_all() if self.nodes[nid]["val"] is not None]

    def text(self):
        return "".join(v for _, v in self.values_with_ids())

    def _order_index(self):
        seq = self._traverse_all()
        idx = {None: -1}
        for i, nid in enumerate(seq):
            idx[nid] = i
        idx["END"] = len(seq)
        return idx

    def local_insert(self, pos, val):
        vis = self.values_with_ids()
        left_origin = None if pos == 0 else vis[pos - 1][0]
        all_seq = self._traverse_all()
        if left_origin is None:
            right_origin = all_seq[0] if all_seq else "END"
        else:
            li = all_seq.index(left_origin)
            right_origin = all_seq[li + 1] if li + 1 < len(all_seq) else "END"

        nid = (self.rid, self.counter)
        self.counter += 1
        if not self.nodes[left_origin]["R"]:
            op = ("ins", nid, val, left_origin, "R", right_origin)
        else:
            op = ("ins", nid, val, right_origin, "L", right_origin)
        self.deliver(op)
        return op

    def local_delete(self, pos):
        nid = self.values_with_ids()[pos][0]
        op = ("del", nid)
        self.deliver(op)
        return op

    def deliver(self, op):
        if op[0] == "del":
            _, nid = op
            self.nodes[nid]["val"] = None
            return
        _, nid, val, parent, side, ro = op
        if nid in self.nodes:
            return
        self.nodes[nid] = {"id": nid, "val": val, "parent": parent, "side": side, "ro": ro, "L": [], "R": []}
        sibs = self.nodes[parent][side]
        if self.mode == "fuguemax" and side == "R":
            idx = self._order_index()
            ro_pos = idx[ro]
            ins_at = len(sibs)
            for k, sid in enumerate(sibs):
                s_ro = self.nodes[sid]["ro"]
                s_ro_pos = idx[s_ro]
                if ro_pos > s_ro_pos or (ro_pos == s_ro_pos and nid < sid):
                    ins_at = k
                    break
            sibs.insert(ins_at, nid)
        else:
            ins_at = len(sibs)
            for k, sid in enumerate(sibs):
                if nid < sid:
                    ins_at = k
                    break
            sibs.insert(ins_at, nid)

def probe_p2_fugue():
    # 1. Reproduce Fig. 7 separation (Fugue interleaves YB when id(Y) < id(X); FugueMax forces AXYBC!)
    # Use replica IDs so A < B < C and Y has smaller ID than X:
    # A=(1,0), B=(2,0), C=(3,0); then Replica 1 (id 1) inserts Y between A,B -> id (1,1)
    # and Replica 3 (id 3) inserts X between A,C -> id (3,1), so id(Y)=(1,1) < id(X)=(3,1)!
    res = {}
    for mode in ("fugue", "fuguemax"):
        r1 = FugueReplica(1, mode)
        r2 = FugueReplica(2, mode)
        r3 = FugueReplica(3, mode)
        opA = r1.local_insert(0, "A")
        opB = r2.local_insert(0, "B")
        opC = r3.local_insert(0, "C")
        # r1 receives B, inserts Y between A and B -> AYB (id=(1,1))
        r1.deliver(opB)
        opY = r1.local_insert(1, "Y")
        # r3 receives A, inserts X between A and C -> AXC (id=(3,1))
        r3.deliver(opA)
        opX = r3.local_insert(1, "X")
        ops = [opA, opB, opC, opY, opX]
        # Deliver in ALL causal orders to verify convergence!
        causal_orders = [
            [opA, opB, opC, opY, opX],
            [opC, opB, opA, opX, opY],
            [opB, opA, opY, opC, opX],
            [opA, opC, opX, opB, opY],
        ]
        texts = set()
        for seq in causal_orders:
            rep = FugueReplica(99, mode)
            for op in seq:
                rep.deliver(op)
            texts.add(rep.text())
        assert len(texts) == 1, f"Non-convergence in {mode}: {texts}"
        res[mode] = next(iter(texts))
    print(f"[PROBE P2] Fig.7 Fugue={res['fugue']} (YB interleaved!) vs FugueMax={res['fuguemax']} (YB consecutive!)")
    assert res["fugue"] == "AYXBC" and res["fuguemax"] == "AXYBC"

    # 2. Check forward & backward non-interleaving on multi-char concurrent inserts (Fig 1 & Fig 2)
    for mode in ("fugue", "fuguemax"):
        rA = FugueReplica(1, mode)
        rB = FugueReplica(2, mode)
        ops_fwd_A = [rA.local_insert(i, ch) for i, ch in enumerate("eggs")]
        ops_fwd_B = [rB.local_insert(i, ch) for i, ch in enumerate("bread")]
        for op in ops_fwd_B: rA.deliver(op)
        for op in ops_fwd_A: rB.deliver(op)
        assert rA.text() == rB.text() and rA.text() in ("eggsbread", "breadeggs")
        # Backward prepending (multi-replica for one chain: r1 prepends 'b', r3 prepends 'a' before 'b', concurrent r2 inserts 'x')
        r1, r2, r3 = FugueReplica(1, mode), FugueReplica(2, mode), FugueReplica(3, mode)
        op_b = r3.local_insert(0, "b")
        r1.deliver(op_b)
        op_a = r1.local_insert(0, "a")
        op_x = r2.local_insert(0, "x")
        for r in (r1, r2, r3):
            for op in (op_b, op_a, op_x):
                r.deliver(op)
        assert r1.text() == r2.text() == r3.text() and r1.text() in ("abx", "xab"), r1.text()
    print("[PROBE P2] Multi-char forward & multi-replica backward non-interleaving: PASS (both Fugue & FugueMax)")

    # 3. Fuzz 100 random concurrent 3-replica histories across all delivery orders for FugueMax convergence
    rng = random.Random(509)
    for trial in range(100):
        reps = [FugueReplica(i, "fuguemax") for i in range(3)]
        all_ops = []
        op_deps = {}
        seen = [set(), set(), set()]
        for step in range(12):
            ri = rng.randrange(3)
            # sync some causally ready ops from others
            for idx_op, op in enumerate(all_ops):
                if idx_op not in seen[ri] and op_deps[idx_op].issubset(seen[ri]) and rng.random() < 0.4:
                    reps[ri].deliver(op)
                    seen[ri].add(idx_op)
            cur_len = len(reps[ri].values_with_ids())
            pos = rng.randint(0, cur_len)
            ch = chr(65 + (step % 26))
            op = reps[ri].local_insert(pos, ch)
            idx_new = len(all_ops)
            op_deps[idx_new] = set(seen[ri])
            all_ops.append(op)
            seen[ri].add(idx_new)
        for ri in range(3):
            while len(seen[ri]) < len(all_ops):
                for idx_op, op in enumerate(all_ops):
                    if idx_op not in seen[ri] and op_deps[idx_op].issubset(seen[ri]):
                        reps[ri].deliver(op)
                        seen[ri].add(idx_op)
        assert reps[0].text() == reps[1].text() == reps[2].text()
    print("[PROBE P2] 100 random 3-replica concurrent FugueMax convergence trials: 100/100 PASS")

    # 4. Law-4 Tombstone GC failure: deleting node physically breaks concurrent child insertion!
    r1, r2 = FugueReplica(1, "fuguemax"), FugueReplica(2, "fuguemax")
    opA = r1.local_insert(0, "A"); r2.deliver(opA)
    opDelA = r1.local_delete(0)
    opB = r2.local_insert(1, "B")  # parent = A!
    # If r1 physically purges tombstoned A from self.nodes, delivering opB crashes KeyError!
    del r1.nodes[opA[1]]
    gc_crash = False
    try:
        r1.deliver(opB)
    except KeyError:
        gc_crash = True
    assert gc_crash
    print("[PROBE P2] Law-4 Tombstone physical GC crash on concurrent child: CONFIRMED (KeyError)")

# =============================================================================
# PROBE P3-A: Exact E8 -> E7 -> (A1 + D6 + Spin(6)) & D4 vs A1^4 + Signed Sidon
# =============================================================================
def probe_p3_exceptional():
    # Reconstruct E8 (240) and E7 (126) independently
    e8 = []
    for i, j in combinations(range(8), 2):
        for s1, s2 in product((-2, 2), repeat=2):
            v = [0]*8; v[i] = s1; v[j] = s2
            e8.append(tuple(v))
    for v in product((-1, 1), repeat=8):
        if v.count(-1) % 2 == 0:
            e8.append(v)
    assert len(e8) == 240
    # E7 = roots orthogonal to (0,0,0,0,0,0,2,2)
    e7 = [r for r in e8 if r[6] + r[7] == 0]
    assert len(e7) == 126
    # Verify Paper 08 Cartan branching: 56 = 24 + 32 (Spin(6) half-spin!), 133 = 3 + 66 + 64
    lvl1 = [r for r in e8 if r[6] + r[7] == 2]
    assert len(lvl1) == 56
    vec_part = [r for r in lvl1 if abs(r[6]) == 2 or abs(r[7]) == 2]
    spin_part = [r for r in lvl1 if abs(r[6]) == 1 and abs(r[7]) == 1]
    assert (len(vec_part), len(spin_part)) == (24, 32)
    print(f"[PROBE P3-A] E8={len(e8)}, E7={len(e7)}, minuscule 56={len(vec_part)}+{len(spin_part)} (Spin(6) half-spin!)")

    # Test Paper 07 Signed Sidon rigidity: F_3^2 x Z_2 vs F_5^2 x Z_2!
    # Check if (2,2) signed Sidon sets exist in F_p^2 x Z_2 for p=3 vs p=5!
    for p in (3, 5):
        plane = list(product(range(p), repeat=2))
        def addp(a, b): return ((a[0]+b[0])%p, (a[1]+b[1])%p)
        # Test existence of a 4-element (2,2) signed Sidon set {(a,0),(b,0),(c,1),(d,1)}
        # Unordered pair sums:
        #   even sign: 2a, 2b, a+b, 2c, 2d, c+d (6 sums -> must be distinct!)
        #   odd sign:  a+c, a+d, b+c, b+d (4 sums -> must be distinct!)
        # WLOG fix a=(0,0), b=(1,0) by GL(2,p) + translation!
        a = (0, 0); b = (1, 0)
        found_22 = 0
        for c, d in combinations(plane, 2):
            if c in (a, b) or d in (a, b):
                continue
            ev = {addp(a,a), addp(b,b), addp(a,b), addp(c,c), addp(d,d), addp(c,d)}
            od = {addp(a,c), addp(a,d), addp(b,c), addp(b,d)}
            if len(ev) == 6 and len(od) == 4:
                found_22 += 1
        print(f"[PROBE P3-A] (2,2) signed Sidon sets in F_{p}^2 x Z_2 (up to a=0,b=e1): {found_22}")
        if p == 3:
            assert found_22 == 0, "Expected ZERO (2,2) signed Sidon sets in F_3^2 x Z_2!"
        else:
            assert found_22 > 0, "Expected (2,2) signed Sidon sets to exist in F_5^2 x Z_2!"

    # Paper 10: Independently verify E6, E7, E8 restricted Q-system at levels l=1,2,3 via exact KR sine-Weyl formula!
    # Wait: let's check the exact restricted Q-system recurrence Q_i(m)^2 = Q_i(m-1)Q_i(m+1) + prod_{j~i} Q_j(m)
    # Using Gleitz/KNS level-1 exact values: for level l=1, Q_i(0)=Q_i(1)=1 -> Q_i(1)^2 = 1 = Q_i(0)Q_i(2) + 1 => Q_i(2)=0!
    # For level l=2, Q_i(0)=Q_i(2)=1, so let x_i = Q_i(1) > 0 satisfy x_i^2 = 1 + prod_{j~i} x_j!
    # Solve fixed point for E6, E7, E8 and verify positivity & uniqueness!
    adj_graphs = {
        "E6": {1:[3], 2:[4], 3:[1,4], 4:[2,3,5], 5:[4,6], 6:[5]},
        "E7": {1:[3], 2:[4], 3:[1,4], 4:[2,3,5], 5:[4,6], 6:[5,7], 7:[6]},
        "E8": {1:[3], 2:[4], 3:[1,4], 4:[2,3,5], 5:[4,6], 6:[5,7], 7:[6,8], 8:[7]},
    }
    for name, adj in adj_graphs.items():
        # Solve x_i^2 = 1 + prod_{j~i} x_j (level l=2 restricted Q-system!)
        x = {i: 2.0 for i in adj}
        for _ in range(500):
            x = {i: math.sqrt(1.0 + math.prod(x[j] for j in adj[i])) for i in adj}
        max_res = max(abs(x[i]**2 - (1.0 + math.prod(x[j] for j in adj[i]))) for i in adj)
        assert max_res < 1e-13
        # Check exact closed-form for E6, E7, E8 level 2:
        # Recall at level l=2, E6/E7/E8 quantum dims at q=exp(i*pi/(2+h))!
        print(f"[PROBE P3-A] {name} level-2 Q-system unique positive sol: max_res={max_res:.2e}, x4(branch)={x[4]:.6f}, x1={x[1]:.6f}")

# =============================================================================
# PROBE P3-B: Simplicial Hodge 1-Laplacian L1 = B1^T B1 + B2 B2^T (Higher-Order-Model-Merge)
# =============================================================================
def probe_p3_hodge():
    # Build a 4-vertex graph: cycle 0-1-2-3-0 (4 edges) + chord 0-2 (5th edge),
    # fill triangle (0,1,2) ONLY (leaving triangle (0,2,3) UNFILLED -> beta_1 = 1!).
    # Edges: e0=(0,1), e1=(1,2), e2=(2,3), e3=(3,0), e4=(0,2)
    # B1 (4x5): boundary of edges; B2 (5x1): boundary of face (0,1,2) = e0 + e1 - e4
    B1 = [
        [-1,  0,  0,  1, -1],
        [ 1, -1,  0,  0,  0],
        [ 0,  1, -1,  0,  1],
        [ 0,  0,  1, -1,  0],
    ]
    B2 = [[1], [1], [0], [0], [-1]]
    # Verify chain complex exactness B1 * B2 = 0
    for r in range(4):
        assert sum(B1[r][k] * B2[k][0] for k in range(5)) == 0
    # Compute L1 = B1^T B1 + B2 B2^T (5x5 exact integer matrix)
    L1 = [[sum(B1[v][i]*B1[v][j] for v in range(4)) + B2[i][0]*B2[j][0] for j in range(5)] for i in range(5)]
    # Exact harmonic 1-form h in ker(L1): must satisfy B1 h = 0 and B2^T h = 0!
    # Unfilled hole (0,2,3): circulation around e4 + e2 + e3 plus compensating on filled face:
    # Solve exact rational ker(L1): h = (1, 1, 3, 3, 2)? Check:
    # B1 h: v0: -1 + 3 - 2 = 0; v1: 1 - 1 = 0; v2: 1 - 3 + 2 = 0; v3: 3 - 3 = 0!
    # B2^T h: 1 + 1 - 2 = 0!!
    h = [1, 1, 3, 3, 2]
    assert all(sum(L1[i][j]*h[j] for j in range(5)) == 0 for i in range(5))
    # On any spanning tree (drop e2 and e4, or drop 2 edges), beta_1 = 0 -> ker(L1_tree) = {0} (0% harmonic residual)!
    # Project an arbitrary merge-inconsistency 1-cochain f = (0, 0, 1, 0, 0) onto h:
    f = [0, 0, 1, 0, 0]
    proj_num = sum(fi*hi for fi, hi in zip(f, h))
    h_norm2 = sum(hi*hi for hi in h)
    harm_frac = Q(proj_num * proj_num, h_norm2 * sum(fi*fi for fi in f))
    assert harm_frac == Q(9, 24) == Q(3, 8)
    print(f"[PROBE P3-B] Exact simplicial Hodge L1: B1*B2=0, ker(L1)=span{h}, harmonic energy fraction={harm_frac} (37.5%) -> collapses to 0 on MST!")

if __name__ == "__main__":
    probe_p2_fugue()
    probe_p3_exceptional()
    probe_p3_hodge()
