"""blood-continuum-ai IR: a small typed SSA/CFG language over the reals.

The discipline follows blood's BIR (see THEOREMS.md section 1 for file:line citations): explicit
terminators, one type per register, declared effects (`needs`), marked loop headers, and a
structural pass that runs before any numeric reasoning and fails closed.
Differences from BIR: values are mathematical reals, and state crosses blocks only through block
parameters (BIR uses slots), so every block can be checked on its own.
"""
from fractions import Fraction as Q

ARITY = {"const": 1, "input": 2, "add": 2, "sub": 2, "mul": 2, "div": 2, "neg": 1, "le": 2, "lt": 2}
COMPARES = ("le", "lt")
EFFECT = {"div": "div", "input": "nondet"}          # instruction -> effect it needs
INF = float("inf")                                  # used only as the +/-infinity marker, never in sums


class IRInvalid(Exception):
    """Structural fault (the analogue of blood's BirFault)."""


class ProofInvalid(Exception):
    """A numeric obligation could not be proved (blood: ProofInvalid)."""


def rational(v):
    """Accept exact literal syntax only. Fraction(float) would preserve an earlier rounding."""
    if type(v) not in (str, int, Q):
        raise IRInvalid("expected an exact rational")
    try:
        return Q(v)
    except (ValueError, ZeroDivisionError) as exc:
        raise IRInvalid("invalid rational literal") from exc


def enc(v):
    if v == INF:
        return "inf"
    return "-inf" if v == -INF else str(rational(v))


class Reg:
    """Builder handle; operators append instructions to the owning block."""

    def __init__(self, blk, name):
        self.blk, self.name = blk, name

    def _bin(self, op, other, swap=False):
        a, b = self, self.blk.lift(other)
        return self.blk.emit(op, *((b.name, a.name) if swap else (a.name, b.name)))

    def __add__(self, o): return self._bin("add", o)
    def __radd__(self, o): return self._bin("add", o, True)
    def __sub__(self, o): return self._bin("sub", o)
    def __rsub__(self, o): return self._bin("sub", o, True)
    def __mul__(self, o): return self._bin("mul", o)
    def __rmul__(self, o): return self._bin("mul", o, True)
    def __truediv__(self, o): return self._bin("div", o)
    def __rtruediv__(self, o): return self._bin("div", o, True)
    def __neg__(self): return self.blk.emit("neg", self.name)
    def le(self, o): return self._bin("le", o)
    def lt(self, o): return self._bin("lt", o)


class Block:
    def __init__(self, bid, params, loop=None):
        self.id, self.loop = bid, loop
        self.params = [[p, "R"] for p in params]
        self.insts, self.term = [], None

    def regs(self):
        return [Reg(self, p) for p, _ in self.params]

    def lift(self, v):
        if isinstance(v, Reg):
            if v.blk is not self:
                raise IRInvalid("register from another block")
            return v
        return self.emit("const", str(rational(v)))

    def emit(self, op, *args, name=None):
        dst = name or "%" + str(len(self.insts))
        self.insts.append([dst, op, *args])
        return Reg(self, dst)

    def input(self, lo, hi):
        return self.emit("input", str(rational(lo)), str(rational(hi)))

    def name(self, label, reg):
        """Give `reg` a readable name (rename of the defining instruction)."""
        if reg.blk is not self or self.term is not None or not any(i[0] == reg.name for i in self.insts):
            raise IRInvalid("expected a local instruction before the terminator")
        for inst in self.insts:
            if inst[0] == reg.name:
                inst[0] = label
            for i in range(2, len(inst)):
                if inst[1] not in ("const", "input") and inst[i] == reg.name:
                    inst[i] = label
        reg.name = label
        return reg

    def _args(self, regs):
        return [self.lift(r).name for r in regs]

    def jump(self, target, *regs): self.term = ["jump", [target, self._args(regs)]]
    def ret(self, *regs): self.term = ["ret", self._args(regs)]
    def trap(self): self.term = ["trap"]

    def branch(self, cond, then, other):
        if cond.blk is not self:
            raise IRInvalid("branch condition from another block")
        self.term = ["branch", cond.name, [then[0], self._args(then[1:])], [other[0], self._args(other[1:])]]

    def choice(self, *edges):
        self.term = ["choice", *[[t, self._args(regs)] for t, *regs in edges]]

    def edges(self):
        """[(target, args, guard)] where guard is None or (condition register, truth value)."""
        t = self.term
        if t[0] == "jump":
            return [(*t[1], None)]
        if t[0] == "choice":
            return [(*e, None) for e in t[1:]]
        if t[0] == "branch":
            return [(*t[2], (t[1], True)), (*t[3], (t[1], False))]
        return []


class Program:
    """`pre` is the initial set {Winv y : y in box}; kind is "map" (iterate) or "flow" (vector field)."""

    def __init__(self, name, kind, pre, blocks, needs=(), pre_basis=None):
        self.name, self.kind, self.blocks = name, kind, list(blocks)
        self.needs = sorted(needs)
        if not self.blocks:
            raise IRInvalid("missing entry")
        n = len(self.blocks[0].params)
        self.pre_box = [(v if isinstance(v, tuple) else (v, v)) for v in pre]
        self.pre_box = [(rational(a), rational(b)) for a, b in self.pre_box]
        self.pre_basis = identity(n) if pre_basis is None else [[rational(v) for v in r] for r in pre_basis]
        self.by_id = {b.id: b for b in self.blocks}

    def to_json(self):
        return {
            "name": self.name, "kind": self.kind, "needs": self.needs,
            "pre": {"Winv": enc_mat(self.pre_basis), "box": [[enc(a), enc(b)] for a, b in self.pre_box]},
            "blocks": [{"id": b.id, "loop": b.loop, "params": b.params, "insts": b.insts, "term": b.term}
                       for b in self.blocks],
        }


def identity(n):
    return [[Q(int(i == j)) for j in range(n)] for i in range(n)]


def enc_mat(m):
    return [[enc(v) for v in row] for row in m]


def inverse(m):
    """Exact Gauss-Jordan inverse over Q."""
    n = len(m)
    if not n or any(len(row) != n for row in m):
        raise IRInvalid("expected a square matrix")
    a = [[rational(v) for v in row] + unit for row, unit in zip(m, identity(n))]
    for c in range(n):
        p = next((r for r in range(c, n) if a[r][c] != 0), None)
        if p is None:
            raise IRInvalid("singular basis")
        a[c], a[p] = a[p], a[c]
        a[c] = [v / a[c][c] for v in a[c]]
        for r in range(n):
            if r != c and a[r][c] != 0:
                a[r] = [x - a[r][c] * y for x, y in zip(a[r], a[c])]
    return [row[n:] for row in a]


def rpo(prog):
    """Reverse postorder from the entry block; deterministic."""
    seen, order = set(), []

    def visit(b):
        seen.add(b)
        for t, _, _ in prog.by_id[b].edges():
            if t not in seen:
                visit(t)
        order.append(b)
    visit(prog.blocks[0].id)
    return order[::-1]


def verify_structure(prog):
    """Structural/SSA/type/effect/region pass. Runs first; raises IRInvalid on the first fault."""
    if (prog.kind not in ("map", "flow") or not prog.blocks or len(prog.by_id) != len(prog.blocks)
            or not isinstance(prog.name, str) or len(set(prog.needs)) != len(prog.needs)):
        raise IRInvalid("bad kind or duplicate block id")
    n = len(prog.blocks[0].params)
    if (len(prog.pre_box) != n or len(prog.pre_basis) != n or
            any(rational(a) > rational(b) for a, b in prog.pre_box)):
        raise IRInvalid("bad initial set")
    inverse(prog.pre_basis)
    used = set()
    for b in prog.blocks:
        if (not isinstance(b.id, str) or not b.id or b.id == "pre" or not b.params
                or prog.by_id.get(b.id) is not b or b.loop is not None and b.loop not in prog.by_id):
            raise IRInvalid("bad block header")
        types = {}
        for name, ty in b.params:
            if not isinstance(name, str) or not name or name in types or ty != "R":
                raise IRInvalid(f"{b.id}: bad parameter {name}")
            types[name] = ty
        for inst in b.insts:
            if not isinstance(inst, list) or len(inst) < 2 or not isinstance(inst[0], str) or not inst[0]:
                raise IRInvalid("bad instruction")
            dst, op, args = inst[0], inst[1], inst[2:]
            if op not in ARITY or len(args) != ARITY[op]:
                raise IRInvalid(f"{b.id}: malformed {op}")
            if dst in types:
                raise IRInvalid(f"{b.id}: {dst} assigned twice")
            if op in ("const", "input"):
                literals = list(map(rational, args))
                if literals[0] > literals[-1]:
                    raise IRInvalid("empty input range")
            if op not in ("const", "input") and any(types.get(a) != "R" for a in args):
                raise IRInvalid(f"{b.id}: {op} needs defined real operands")
            types[dst] = "B" if op in COMPARES else "R"
            if op in EFFECT:
                used.add(EFFECT[op])
        if not isinstance(b.term, list) or not b.term:
            raise IRInvalid(f"{b.id}: missing terminator")
        kind = b.term[0]
        if kind == "choice":
            if len(b.term) < 2:
                raise IRInvalid("empty choice")
        elif len(b.term) != {"ret": 2, "jump": 2, "trap": 1, "branch": 4}.get(kind):
            raise IRInvalid("malformed terminator")
        if kind == "ret" and not isinstance(b.term[1], list):
            raise IRInvalid("malformed return")
        if kind in ("jump", "choice", "branch"):
            for edge in b.term[2 if kind == "branch" else 1:]:
                if not isinstance(edge, list) or len(edge) != 2 or not isinstance(edge[1], list):
                    raise IRInvalid("malformed edge")
        if b.term[0] == "choice":
            used.add("nondet")
        if b.term[0] == "branch" and types.get(b.term[1]) != "B":
            raise IRInvalid(f"{b.id}: branch needs a boolean")
        for t, args, _ in b.edges():
            if t not in prog.by_id or len(args) != len(prog.by_id[t].params):
                raise IRInvalid(f"{b.id}: bad edge to {t}")
            if any(types.get(a) != "R" for a in args):
                raise IRInvalid(f"{b.id}: edge passes an undefined or boolean value")
        if b.term[0] == "ret" and any(types.get(a) != "R" for a in b.term[1]):
            raise IRInvalid(f"{b.id}: ret of undefined value")
    if used != set(prog.needs):
        raise IRInvalid(f"effects used {sorted(used)} but declared {prog.needs}")
    order = {b: i for i, b in enumerate(rpo(prog))}
    for b in prog.blocks:
        for t, _, _ in b.edges():
            if b.id in order and order[t] <= order[b.id]:            # retreating edge
                if not (prog.by_id[t].loop == t and b.loop == t):
                    raise IRInvalid(f"{b.id}->{t}: back edge outside its declared loop region")
    if prog.kind == "flow" and (len(prog.blocks) != 1 or prog.blocks[0].term[0] != "ret"
                                or len(prog.blocks[0].term[1]) != len(prog.blocks[0].params)):
        raise IRInvalid("a flow is one block returning one derivative per state variable")


def run_block(block, state, inputs=()):
    """Exact concrete semantics of one block on rational inputs; ZeroDivisionError is a real fault."""
    env = {p: rational(v) for (p, _), v in zip(block.params, state, strict=True)}
    feed = iter(inputs)
    for inst in block.insts:
        dst, op, args = inst[0], inst[1], inst[2:]
        if op == "const":
            env[dst] = rational(args[0])
        elif op == "input":
            env[dst] = rational(next(feed, args[0]))
            if not rational(args[0]) <= env[dst] <= rational(args[1]):
                raise IRInvalid("input outside its declared range")
        elif op == "neg":
            env[dst] = -env[args[0]]
        elif op in ("add", "sub", "mul", "div", "le", "lt"):
            a, b = env[args[0]], env[args[1]]
            env[dst] = (a + b if op == "add" else a - b if op == "sub" else a * b if op == "mul"
                        else a / b if op == "div" else a <= b if op == "le" else a < b)
        else:
            raise IRInvalid("unknown instruction")
    return env


def step(block, env, choice=0):
    """Follow the terminator: (target, new state) or (None, returned values)."""
    if block.term[0] == "ret":
        return None, [env[a] for a in block.term[1]]
    if block.term[0] == "trap":
        raise ProofInvalid("trap reached")
    edges = block.edges()
    if block.term[0] == "branch":
        t, args, _ = edges[0 if env[block.term[1]] else 1]
    else:
        t, args, _ = edges[choice % len(edges)]
    return t, [env[a] for a in args]
