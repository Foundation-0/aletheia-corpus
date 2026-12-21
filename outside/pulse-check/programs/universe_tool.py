#!/usr/bin/env python3
"""Universe tool (ruling PB7, addendum r5i U1): builds the file of eligible menu entries from which the matching baseline draws.

Reads the discovery pack only (never the sealed pack). Uses the held-out program's own statistic and floor code, loaded by path
from this folder. Standard library only. Run with python3 -I -B. See INTERFACE.md section 7.

  python3 -I -B universe_tool.py --discovery <packdir> --out <universe.json> [--max-enumerate 2000000] [--max-accepted 200000]
                                 [--max-attempts 1000000] [--families F1,F2,...]
"""
import hashlib
import importlib.util
import itertools
import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
EXIT_OK, EXIT_INPUT = 0, 2
BINS = [0, 6, 12, 18]


def load_h():
    sp = importlib.util.spec_from_file_location("heldout_program", os.path.join(HERE, "heldout_program.py"))
    m = importlib.util.module_from_spec(sp)
    sys.modules["heldout_program"] = m
    sp.loader.exec_module(m)
    return m


H = load_h()
ROW_VARS = ["Author", "audit_category", "round", "hour_bin", "day"]
POST_VARS = ["agent", "hour_bin", "day"]
UNIT_NAMES = {"row": "audit row", "post": "post", "tagged": "tagged post", "pair": "pair", "term": "term"}
UNITS = {1: ["row", "post"], 2: ["tagged"], 3: ["row", "post"], 4: ["pair"], 5: ["post"], 6: ["row", "post"], 7: ["term"]}
FORMS = {1: ["cut", "groups"], 2: ["cut", "groups"], 3: ["cut", "bins"], 4: ["cut", "bins"], 5: ["none"],
         6: ["cut", "bins", "groups"], 7: ["cut", "bins", "whole"]}


def outcomes_for(f, unit):
    if f == 1:
        return ["VERIFIED", "PARTIAL", "FALSIFIED"] if unit == "row" else ["brief", "post_length>2000"]
    return [None]


def vars_of(unit):
    return ROW_VARS if unit == "row" else POST_VARS


def conc_vars(unit):
    return ["Author", "audit_category"] if unit == "row" else ["agent"]


def group_vars(f, unit):
    if f in (1, 2):
        return vars_of(unit)
    if f == 6:
        return ["Author"] if unit == "row" else ["agent"]
    return []


class Universe:
    def __init__(self, disc_dir):
        base = disc_dir.rstrip("/")
        self.board_sha = H.sha256_file(base + "/board.jsonl")
        self.audit_sha = H.sha256_file(base + "/audit.md")
        self.disc = H.Part(H.read_text(base + "/board.jsonl"), H.read_text(base + "/audit.md"), "discovery")
        self.ctx = H.Ctx(self.disc, self.disc)
        self.P = len(self.disc.posts)
        self._units = {}
        self._counts = {}
        self._f5 = None

    # ---- unit sets and counts
    def raw_units(self, unit):
        """Discovery units of a unit type, with attributes (used for the 15-unit filters)."""
        if unit not in self._units:
            if unit == "row":
                self._units[unit] = [H.attrs_row(r) for r in self.disc.rows]
            elif unit == "post":
                self._units[unit] = [H.attrs_post(p) for p in self.disc.posts]
            elif unit == "tagged":
                self._units[unit] = [u["attrs"] for u in H.tagged_units(self.disc, 1)]
            else:
                self._units[unit] = []
        return self._units[unit]

    def values(self, unit, var):
        """Values of a grouping variable with at least 15 discovery units of the unit type. Hour bins are numbers in the order 0, 6, 12, 18;
        every other value is text, listed in plain text order."""
        key = (unit, var)
        if key not in self._counts:
            cnt = {}
            for a in self.raw_units(unit):
                v = a.get(var)
                if v is not None:
                    cnt[str(v)] = cnt.get(str(v), 0) + 1
            if var == "hour_bin":
                vals = [b for b in BINS if cnt.get(str(b), 0) >= 15]
            else:
                vals = sorted(v for v, c in cnt.items() if c >= 15)
            self._counts[key] = vals
        return self._counts[key]

    def bins_with_units(self, unit):
        return self.values(unit, "hour_bin")

    # ---- entry evaluation
    def evaluate(self, e):
        """Returns (eligible, D, units_a, units_b) for an entry dict in patterns.json form."""
        pe = dict(e)
        pe["direction"] = "plus"
        pe["id"] = "P01"
        try:
            sp = H.validate_pattern(pe)
            cut = H.resolve_cut(sp, self.disc) if sp.form == "cut" else None
        except H.Refuse:
            return False, None, None, None
        f = sp.family
        if f == 5:
            return self.eval_f5(sp.ta, sp.tb)
        key = (f, sp.unit, sp.outcome, sp.conc_var)
        if key not in self._units:
            self._units[key] = H.part_units(sp, self.disc, self.ctx, 1)
        du = self._units[key]
        if du is None:
            return False, None, None, None
        if sp.form == "whole":
            n = len(du)
            share = (sum(u["payload"] for u in du) / n) if n else 0.0
            ok = n >= 20 and abs(share) >= 0.10 - 1e-9 and share != 0
            return ok, share, n, None
        fl = H.floor_check(sp, du, cut)
        D = fl.get("D")
        if D is None or D == 0:
            return False, D, fl.get("units_a"), fl.get("units_b")
        return bool(fl["met"]), D, fl["units_a"], fl["units_b"]

    def f5_setup(self):
        if self._f5 is None:
            posts = self.disc.posts
            cells = {}
            ncell = {}
            for p in posts:
                c = (p["agent"], p["hb"])
                ncell[c] = ncell.get(c, 0) + 1
            sets, bycell = {}, {}
            vs = set(self.ctx.vocab)
            for i, p in enumerate(posts):
                for tm in p["terms"]:
                    if tm in vs:
                        sets.setdefault(tm, set()).add(i)
                        d = bycell.setdefault(tm, {})
                        c = (p["agent"], p["hb"])
                        d[c] = d.get(c, 0) + 1
            self._f5 = (sets, bycell, ncell)
        return self._f5

    def eval_f5(self, x, y):
        sets, bycell, ncell = self.f5_setup()
        sx, sy = sets.get(x, set()), sets.get(y, set())
        both = len(sx & sy)
        cx, cy = bycell.get(x, {}), bycell.get(y, {})
        exp = sum(cx[c] * cy[c] / ncell[c] for c in cx if c in cy)
        if not (exp >= 5 - 1e-9 and exp > 0 and both / exp >= 2 - 1e-9):
            return False, both - exp, None, None
        D = both - exp
        return D != 0, D, None, None

    # ---- entry construction
    def entry(self, f, unit, outcome, form, gvar=None, ga=None, gb=None, cut=None, ba=None, bb=None, strat=None, k=None, ta=None, tb=None):
        return {"family": "F%d" % f, "unit": UNIT_NAMES[unit], "outcome": outcome, "form": form,
                "group_variable": gvar, "group_a": ga, "group_b": gb, "cut": cut, "hour_bin_a": ba, "hour_bin_b": bb,
                "stratifier": strat, "k": k, "term_a": ta, "term_b": tb}

    def finish(self, e):
        ok, D, ua, ub = self.evaluate(e)
        if not ok:
            return None
        e = dict(e)
        e["direction"] = "plus" if D > 0 else "minus"
        e["discovery_D"] = D
        e["units_a"] = ua
        e["units_b"] = ub
        return e


def text_pair(a, b):
    return (a, b) if str(a) <= str(b) else (b, a)


def vocab_of(u):
    return u.ctx.vocab


def enum_family(u, f):
    """Yields candidate entries in the order of addendum r5i: unit, outcome, form (F3: group variable), detail, stratifier, k."""
    P = u.P
    if f == 5:
        voc = vocab_of(u)
        for x, y in itertools.combinations(voc, 2):
            a, b = text_pair(x, y)
            yield u.entry(5, "post", None, "none", ta=a, tb=b)
        return
    for unit in UNITS[f]:
        for outcome in outcomes_for(f, unit):
            for form in FORMS[f]:
                gv_list = conc_vars(unit) if f == 3 else [None]
                for cgv in gv_list:
                    k_list = [1, 3] if f == 3 else [None]
                    details = []
                    if form == "cut":
                        details = [dict(cut=c) for c in range(2, P + 1)]
                    elif form == "groups":
                        for gvar in group_vars(f, unit):
                            vals = u.values(unit, gvar)
                            for x, y in itertools.combinations(vals, 2):
                                a, b = text_pair(x, y)
                                details.append(dict(gvar=gvar, ga=a, gb=b))
                    elif form == "bins":
                        bvals = u.bins_with_units(unit) if f == 3 else BINS
                        for x, y in itertools.combinations(bvals, 2):
                            a, b = text_pair(x, y)
                            details.append(dict(ba=a, bb=b))
                    else:
                        details = [dict()]
                    for d in details:
                        g = d.get("gvar")
                        if f in (1, 2):
                            sopts = [None] + [v for v in vars_of(unit) if v != g]
                        else:
                            sopts = [None]
                        for st in sopts:
                            for k in k_list:
                                yield u.entry(f, unit, outcome, form, gvar=(g if g is not None else cgv), ga=d.get("ga"), gb=d.get("gb"),
                                              cut=d.get("cut"), ba=d.get("ba"), bb=d.get("bb"), strat=st, k=k)


def draw_attempt(u, f, rnd):
    """One attempt of the sampler, in the call order of addendum r5i. Returns an entry (not yet tested) or None if rejected."""
    if f == 5:
        voc = vocab_of(u)
        if len(voc) < 2:
            return None
        a, b = text_pair(*rnd.sample(voc, 2))
        return u.entry(5, "post", None, "none", ta=a, tb=b)
    units = UNITS[f]
    unit = rnd.choice(units) if len(units) > 1 else units[0]
    outs = outcomes_for(f, unit)
    outcome = rnd.choice(outs) if len(outs) > 1 else outs[0]
    forms = FORMS[f]
    form = rnd.choice(forms) if len(forms) > 1 else forms[0]
    cgv = None
    if f == 3:
        cv = conc_vars(unit)
        cgv = rnd.choice(cv) if len(cv) > 1 else cv[0]
    g = ga = gb = cut = ba = bb = None
    if form == "cut":
        cut = rnd.randint(2, u.P)
    elif form == "groups":
        gl = group_vars(f, unit)
        g = rnd.choice(gl) if len(gl) > 1 else gl[0]
        vals = u.values(unit, g)
        if len(vals) < 2:
            return None
        ga, gb = text_pair(*rnd.sample(vals, 2))
    elif form == "bins":
        bvals = u.bins_with_units(unit) if f == 3 else BINS
        if len(bvals) < 2:
            return None
        ba, bb = text_pair(*rnd.sample(bvals, 2))
    strat = None
    if f in (1, 2):
        opts = [None] + [v for v in vars_of(unit) if v != g]
        strat = rnd.choice(opts)
    k = None
    if f == 3:
        k = rnd.choice([1, 3])
    return u.entry(f, unit, outcome, form, gvar=(g if g is not None else cgv), ga=ga, gb=gb, cut=cut, ba=ba, bb=bb, strat=strat, k=k)


def seed_for(f, attempt):
    key = "pulse-check|v1|MATCH|UNIV-F%d|NA|M|%d" % (f, attempt)
    return int.from_bytes(hashlib.sha256(key.encode("ascii")).digest()[:8], "big"), key


def build_family(u, f, max_enum, max_acc, max_att):
    entries = []
    attempts = 0
    over = False
    for cand in enum_family(u, f):
        attempts += 1
        e = u.finish(cand)
        if e is not None:
            entries.append(e)
            if len(entries) > max_enum:
                over = True
                break
    if not over:
        return {"mode": "enumerated", "attempts": attempts, "accepted": len(entries), "entries": entries}
    entries = []
    attempts = 0
    for a in range(1, max_att + 1):
        attempts = a
        seed, _ = seed_for(f, a)
        rnd = random.Random(seed)
        cand = draw_attempt(u, f, rnd)
        if cand is None:
            continue
        e = u.finish(cand)
        if e is not None:
            entries.append(e)
            if len(entries) >= max_acc:
                break
    return {"mode": "sampled", "attempts": attempts, "accepted": len(entries), "entries": entries}


def main(argv):
    names = {"--discovery": "discovery", "--out": "out", "--max-enumerate": "me", "--max-accepted": "ma",
             "--max-attempts": "mt", "--families": "fam"}
    try:
        o = {}
        i = 0
        while i < len(argv):
            if argv[i] not in names or i + 1 >= len(argv):
                raise H.InputError("bad argument %r" % argv[i])
            o[names[argv[i]]] = argv[i + 1]
            i += 2
        for k in ("discovery", "out"):
            if k not in o:
                raise H.InputError("missing --%s" % k)
        try:
            me, ma, mt = int(o.get("me", 2000000)), int(o.get("ma", 200000)), int(o.get("mt", 1000000))
        except ValueError:
            raise H.InputError("limits must be integers")
        fams = [int(x.strip().lstrip("F")) for x in o.get("fam", "F1,F2,F3,F4,F5,F6,F7").split(",")]
        try:
            u = Universe(o["discovery"])
        except OSError as e:
            raise H.InputError("cannot read the discovery pack: %s" % e.strerror)
        out = {"discovery_pack_sha256": {"board.jsonl": u.board_sha, "audit.md": u.audit_sha}, "families": {}}
        for f in fams:
            out["families"]["F%d" % f] = build_family(u, f, me, ma, mt)
        out["note"] = "sampled families are not exactly uniform over the eligible entries"
        with open(o["out"], "w", encoding="utf-8") as fh:
            fh.write(json.dumps(out, indent=1, sort_keys=True))
            fh.write("\n")
        for f in fams:
            r = out["families"]["F%d" % f]
            sys.stdout.write("F%d %s attempts %d accepted %d\n" % (f, r["mode"], r["attempts"], r["accepted"]))
        return EXIT_OK
    except (H.InputError) as e:
        sys.stderr.write("INPUT ERROR: %s\n" % e)
        return EXIT_INPUT


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
