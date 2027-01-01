"""One clock at a time with the full registered state in one integer.

Two alternative layouts implement the same schedule. Parameters and the
node oracle are stateless. Observers are external to the simulated machine.
"""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import catalytic_sqrt_space as core
import williams_blocks as blocks
import packed_budget as budget


def check(ok, why):
    if not ok:
        raise ValueError(why)


class Machine:
    """Low bits hold d borrowed blocks then the target, low symbol first.

    Address zero denotes the root. Appending frame f sends a to 1+r*a+f.
    In both layouts the all-zero control word is the start instruction.
    """

    def __init__(self, plan, h, *, dense=True):
        check(type(h) is int and h >= 0, "invalid height")
        p = self.p = plan
        self.h, self.dense = h, dense
        self.q = p.ring.bits
        self.borrow = self.q * p.words * p.d
        self.data = self.borrow + self.q * p.words
        self.g = p.d * p.b
        self.stride = 2 * p.d + 1
        self.end = self.stride * p.N
        self.radix = 2 * p.d * p.N
        self.full = (1 << self.g) + 2 * p.d
        self.local = self.full * p.N + 1
        self.boundary = (self.radix**h - 1) // (self.radix - 1)
        self.halt = self.boundary * self.local + 2 * self.radix**h
        self.frame_bits = core.L(self.radix)
        self.depth_bits = core.L(h + 1)
        self.control = (self.halt.bit_length() if dense else self.g
                        + h * self.frame_bits + self.depth_bits + core.L(self.end+2))
        self.bits = self.data + self.control

    def _frames(self, addr):
        frames = []
        while addr:
            addr, f = divmod(addr-1, self.radix)
            frames.append(f)
        return frames[::-1]

    def _encode(self, addr, pc, counter):
        d = self.p.d
        if self.dense:
            if pc == self.end + 1:
                check(addr == counter == 0, "invalid halt")
                return self.halt
            if addr >= self.boundary:
                check(pc in (0, self.end) and counter == 0, "expected leaf")
                return self.boundary*self.local + 2*(addr-self.boundary) + int(pc != 0)
            z, stage = divmod(pc, self.stride)
            offset = stage + ((1 << self.g)-1 if stage > d else counter)
            return addr*self.local + z*self.full + offset
        stack = 0
        frames = self._frames(addr)
        for f in frames:
            stack = (stack << self.frame_bits) | f
        head = (pc << self.depth_bits) | len(frames)
        return (((head << (self.h*self.frame_bits)) | stack) << self.g) | counter

    def _decode(self, control):
        d = self.p.d
        if self.dense:
            check(control <= self.halt, "unused control")
            if control == self.halt:
                return 0, self.end + 1, 0
            offset = control - self.boundary*self.local
            if offset >= 0:
                index, exiting = divmod(offset, 2)
                return self.boundary+index, exiting*self.end, 0
            addr, local = divmod(control, self.local)
            z, stage = divmod(local, self.full)
            counter = 0
            if d <= stage < d + (1 << self.g):
                counter, stage = stage - d, d
            elif stage >= d + (1 << self.g):
                stage -= (1 << self.g)-1
            return addr, z*self.stride+stage, counter
        head, counter = divmod(control, 1 << self.g)
        head, stack = divmod(head, 1 << (self.h*self.frame_bits))
        pc, depth = divmod(head, 1 << self.depth_bits)
        addr = 0
        for i in reversed(range(depth)):
            f = (stack >> (i*self.frame_bits)) & ((1 << self.frame_bits)-1)
            addr = self.radix*addr + 1 + f
        return addr, pc, counter

    def pack(self, cells, addr, pc, counter):
        check(len(cells) == (self.p.d+1)*self.p.words and
              all(type(x) is int and 0 <= x < self.p.size for x in cells), "bad symbol")
        control = self._encode(addr, pc, counter)
        check(control.bit_length() <= self.control, "controller overflow")
        return (control << self.data) | sum(x << (self.q*i) for i, x in enumerate(cells))

    def start(self, tape):
        return self.pack(list(tape) + [0]*self.p.words, 0, 0, 0)

    def view(self, state):
        check(type(state) is int and 0 <= state < 1 << self.bits, "state overflow")
        cells = [(state >> (i*self.q)) & ((1 << self.q)-1)
                 for i in range((self.p.d+1)*self.p.words)]
        return cells, *self._decode(state >> self.data)

    def output(self, state):
        cells, _, pc, _ = self.view(state)
        if pc != self.end + 1:
            return None
        width = self.p.d*self.p.words
        return self.p.decode(cells[width:]), tuple(cells[:width])

    def location(self, nodes, root, addr):
        frames = self._frames(addr)
        check(len(frames) <= self.h, "height underreported")
        node, target, negative = core._resolve(nodes, root, self.p, frames)
        return node, target, negative, len(frames)

    def step(self, nodes, root, state):
        """Pure transition. Each clock performs at most one gate query."""
        cells, addr, pc, counter = self.view(state)
        p, d, ring = self.p, self.p.d, self.p.ring
        if pc == self.end + 1:
            return state
        u, y, minus, depth = self.location(nodes, root, addr)
        children, gate = nodes[u]
        a = len(children)
        check(a <= d and (not a or depth < self.h), "wrong shape")
        if pc == self.end:
            if addr == 0:
                return self.pack(cells, 0, self.end+1, 0)
            parent, frame = divmod(addr-1, self.radix)
            sample, part = divmod(frame, 2*d)
            inverse, j = divmod(part, d)
            if inverse:
                core._scale(cells, y, p.inverse[sample], p)
            resume = sample*self.stride + (2*d-j if inverse else j) + 1
            return self.pack(cells, parent, resume, 0)
        if a == 0:
            core._accumulate(cells, y, minus, p, gate(()), 1)
            return self.pack(cells, addr, self.end, 0)
        sample, stage = divmod(pc, self.stride)
        if stage == d:
            xs = tuple((counter >> (j*p.b)) & ((1 << p.b)-1) for j in range(a))
            weight = p.weight[sample]
            for j, x in enumerate(xs):
                start = ((y+1+j) % (d+1))*p.words
                for i, width in enumerate(p.widths):
                    digit = (x >> p.offsets[i]) & ((1 << width)-1)
                    w = core._basis(ring, cells[start+i], p.grid[width], digit)
                    weight = ring.mul(weight, w)
            core._accumulate(cells, y, minus, p, gate(xs), weight)
            counter += 1
            if counter == (1 << (a*p.b)):
                pc, counter = pc+1, 0
            return self.pack(cells, addr, pc, counter)
        inverse = int(stage > d)
        j = 2*d-stage if inverse else stage
        if j >= a:
            return self.pack(cells, addr, pc+1, 0)
        if not inverse:
            core._scale(cells, (y+1+j) % (d+1), p.points[sample], p)
        frame = 2*d*sample + inverse*d + j
        return self.pack(cells, 1 + self.radix*addr + frame, 0, 0)


def search_step(x, k, B, machine, state):
    """The B high bits hold the hypothesis. Return the next state and halt bit.

    The halt bit is a combinational output. Failure clears target and control
    while retaining the actual low bits of the borrow, with no reset copy.
    """
    check(machine.p.b == 2*k+1 and machine.p.d == 2 and machine.h == B-1,
          "wrong block dimensions")
    code, inner = divmod(state, 1 << machine.bits)
    check(0 <= code < 1 << B, "hypothesis overflow")
    result = machine.output(inner)
    if result is None:
        nxt = machine.step(blocks.BlockGraph(x, k, B, code), B-1, inner)
        return (code << machine.bits) | nxt, False
    if result[0] < 1 << (2*k):
        return state, True
    check(code+1 < 1 << B, "no valid hypothesis")
    return ((code+1) << machine.bits) | (inner & ((1 << machine.borrow)-1)), False


def _test_tree(nodes, root, p, h, tape):
    """Compare each clock to the separate fields and every return to the core."""
    gold = []
    pool = list(tape)
    answer = core.evaluate(nodes, root, p, pool, lambda *row: gold.append(row))
    check(pool == list(tape), "baseline restoration")
    legacy, dense = (Machine(p, h, dense=mode) for mode in (False, True))
    old, new = legacy.start(tape), dense.start(tape)
    check(dense.bits <= legacy.bits, "dense control grew")
    before = []
    ticks = calls = 0
    while True:
        obs = dense.view(new)
        check(obs == legacy.view(old), "layout divergence")
        cells, addr, pc, counter = obs
        check(dense.pack(*obs) == new and legacy.pack(*obs) == old, "state round trip")
        if pc == dense.end+1:
            break
        node, target, _, depth = dense.location(nodes, root, addr)
        if pc == 0:
            before.append(tuple(cells))
        if pc == dense.end:
            first, last = before.pop(), tuple(cells)
            low, high = target*p.words, (target+1)*p.words
            check(first[:low]+first[high:] == last[:low]+last[high:], "non-target change")
            check(gold[calls] == (node, depth, target, first, last), "return divergence")
            calls += 1
        old, new = legacy.step(nodes, root, old), dense.step(nodes, root, new)
        ticks += 1
    check(not before and calls == len(gold) == core.calls(nodes, root, p), "call count")
    check(dense.output(new) == legacy.output(old) == (answer, tuple(tape)), "output")
    return ticks, calls


def demo():
    ticks = returns = runs = 0
    for b, d, h, c, base in ((1,1,0,1,2), (1,2,2,1,2), (1,2,2,1,4),
                              (2,2,2,1,7), (2,2,1,2,8), (2,2,1,2,65521),
                              (3,2,1,2,2), (1,3,2,1,2)):
        width = (1 << b) - 1
        p = core.Plan(b, d, c, base)
        nodes = {0: ((), lambda xs: width), 1: ((), lambda xs: 1),
                 2: ((0, 1), lambda xs: (xs[0]*xs[1] ^ 1) & width),
                 3: ((2,), lambda xs: (xs[0]+1) & width)}
        root = (0, 2, 3)[h]
        for seed in (0, 5, 1021):
            tape = tuple((seed*(i+7)-1) % p.size for i in range(d*p.words))
            t, count = _test_tree(nodes, root, p, h, tape)
            ticks, returns, runs = ticks+t, returns+count, runs+1

    # Exercise a selector with all three inputs and an actual implicit graph.
    from implicit_endpoints import implicit
    dag, root, b, d, h = implicit(2, 1, (("put", 0, 0, 1), ("put", 1, 0, 0)), 0, (0,))
    p = core.Plan(b, d)
    gticks, greturns = _test_tree(dag, root, p, h, (7, 4, 2, 0, 5, 1))

    # Exhaust every dense control label at several small geometries.
    round_trips = 0
    for b,d,h in ((1,1,0), (1,1,3), (1,2,2), (2,2,2), (1,3,2)):
        m = Machine(core.Plan(b, d), h)
        check(m.bits == budget.space(b, d, h), "budget discrepancy")
        for code in range(m.halt+1):
            check(m._encode(*m._decode(code)) == code, "bad control code")
            round_trips += 1

    trials = movement_clocks = 0
    for x, k, B in ((0,1,3), (3,1,3), (1,2,2)):
        p = core.Plan(2*k+1, 2)
        m = Machine(p, B-1)
        check(m.bits+B == budget.block_space(B*k, k), "packed block cost")
        check(Machine(p, B-1, dense=False).bits+B == core.block_space(B*k, k),
              "separate block cost")
        tape = tuple((7*i+5) % p.size for i in range(2*p.words))
        state = m.start(tape)
        while True:
            state, done = search_step(x, k, B, m, state)
            movement_clocks += 1
            check(state.bit_length() <= m.bits+B, "search overflow")
            code, inner = divmod(state, 1 << m.bits)
            result = m.output(inner)
            if result is not None and not done:
                trials += 1
                check(result[1] == tape, "hypothesis changed tape")
            if done:
                check((code, result[0]) == blocks.direct(x, k, B), "movement oracle")
                break
    return dict(trees=runs, paired_clocks=ticks, audited_returns=returns,
                graph_clocks=gticks, graph_returns=greturns, control_codes=round_trips,
                hypotheses=trials, search_clocks=movement_clocks)


if __name__ == "__main__":
    print(json.dumps(demo(), sort_keys=True))
