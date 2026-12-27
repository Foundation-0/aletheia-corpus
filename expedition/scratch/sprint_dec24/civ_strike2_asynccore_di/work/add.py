def receipt_groups(m):
    """Additional named codes needed for the receiver completion network."""
    mac = "acc" in m["ports"]
    for name, bits in m["nets"].items():
        if re.fullmatch(r".*\.add(\.u)?\.r|fin\[\d\]\.u\.r", name):
            yield bits, "go" if mac else None
        if re.fullmatch(r"uz[ab]\.u[01]\.[pq]", name):
            yield bits, None
    if mac:
        for half in ("um.hi", "um.lo"):
            for b in zip(m["nets"][half+"0"], m["nets"][half+"1"]):
                yield list(b), "go"


def protect(nl):
    """Complete every fork into a potentially inactive C input at the receiving pin.

    The two readers of a di_pin are the local C input (no separate wire)
    and its return channel. All other routes can have independent delays.
    """
    from collections import defaultdict
    from graphlib import TopologicalSorter
    from copy import deepcopy
    nl = deepcopy(nl)
    m = nl["modules"][nl["top"]]
    cells, ports = m["cells"], m["ports"]
    consumers = defaultdict(list)
    for name, c in cells.items():
        for p, (b,) in c["connections"].items():
            if p not in ("q", "Y") and isinstance(b, int):
                consumers[b].append((name, p))
    fresh = max(b for x in list(m["nets"].values()) + [v["bits"] for v in ports.values()]
                for b in x if isinstance(b, int))
    fresh = max(fresh, max(consumers))
    def emit(ty, *args):
        nonlocal fresh
        fresh += 1
        pins = ("a", "b", "q") if ty == "c2" else ("A", "Y") if ty == "$_BUF_" else ("A", "B", "Y")
        cells["g%d" % len(cells)] = dict(type=ty, connections=dict(zip(pins, [[b] for b in (*args, fresh)])))
        return fresh
    def tree(terms, ty="c2"):
        while len(terms) > 1:
            terms = [emit(ty, a, b) for a,b in zip(terms[::2],terms[1::2])] + (terms[-1:] if len(terms)%2 else [])
        return terms[0]

    taps = {}
    for b, readers in sorted(consumers.items()):
        if len(readers) > 1:
            for key, p in readers:
                if cells[key]["type"] == "c2":
                    pin = emit("$_BUF_", b)
                    cells[key]["connections"][p] = [pin]
                    taps.setdefault(b, []).append(pin)
    groups = [(v["bits"][j:j+4], None) for p,v in ports.items() if v["direction"]=="input"
              for j in range(0,len(v["bits"]),4)]
    if "go" in m["nets"]:
        groups.append(([m["nets"][k][0] for k in ("go","skip")],None))
    for name, bits in m["nets"].items():
        hit = code_group(name)
        if hit and hit[0] > 1:
            groups += [(bits[j:j+hit[0]],hit[1]) for j in range(0,len(bits),hit[0])]
    groups.extend(receipt_groups(m))
    required, active = [], []
    for bits, cond in groups:
        if not any(b in taps for b in bits):
            continue
        if cond not in (None, "go"):
            raise ValueError("unexpected conditional receipt")
        responses = [tree(taps.pop(b,[b])) for b in bits if b != "0"]
        (active if cond else required).append(tree(responses, "$_OR_"))
    if taps:
        raise ValueError("uncovered fork pins " + str(list(taps)))
    if active:
        required.append(emit("$_OR_", tree(active), m["nets"]["skip"][0]))
    ports["done"]["bits"] = [emit("c2", ports["done"]["bits"][0], tree(required))]
    deps = {}
    for c in cells.values():
        d = c["connections"]
        y = d.get("Y", d.get("q"))[0]
        deps[y] = [v[0] for p,v in d.items() if p not in ("Y","q")]
    depth = {}
    for y in TopologicalSorter(deps).static_order():
        depth[y] = max((depth[b]+1 for b in deps.get(y,[])),default=0)
    nl["depth"] = max(depth.values())
    nl["pin_receipts"] = True
    return nl

