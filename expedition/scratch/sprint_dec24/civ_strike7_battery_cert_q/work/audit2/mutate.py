from pathlib import Path
p=Path('deliverable/mutation_tests.py')
s=p.read_text()
def sub(a,b):
 global s
 if s.count(a)!=1:raise ValueError(a)
 s=s.replace(a,b)
sub('Statement edits run twice: re-hashed by the attacker with pins active, and\nagain with every digest check disabled, where only the mathematics can object.', '''Run every case with and without trusted pins. Statement edits carry a new
checksum. The second run must reject them before checking that checksum.''')
sub('    target = b\'"onset_margin_K":"10"\'', '''    proof(k, "negative impulse component", ("cases", 1, "impulse_nodes_K", 0, 2), "-1")
    proof(k, "flat impulse clock", ("cases", 0, "h"), "0")
    proof(k, "steady rise below initial rise", ("cases", 0, "steady_rise_K", 2), "9")
    proof(k, "impulse wrong dimension", ("cases", 1, "impulse_nodes_K", 1), ["0"], SCHEMA)
    add(k, "statement", "weakened energy budget",
        put(("statement", "scenario", "cell1_release_J", 1), "3500000"), BIND)
    scene(k, "release floor changed", "cell1_release_J", ["3100000", "3600000"], BIND)
    scene(k, "negative initial rise", "initial_rise_K", ["-1", "10"])
    scene(k, "nonpositive cooling floor", "cooling_W_per_K", ["0", "11/5"])
    scene(k, "negative heat input", "heat_W", ["-1", "20"])
    add(k, "statement", "firewall threshold moved",
        put(("statement", "thresholds", "firewall_K"), "359"))
    add(k, "statement", "negative gap",
        put(case + (1, "conductance_W_per_K", 0), "-1"))
    add(k, "statement", "claimed release schedule restriction",
        lambda d: d["statement"]["scenario"].update(schedule="constant"), SCHEMA)

    k = "safe_basin"
    scene(k, "ambient floor quietly raised", "ambient_K", ["290", "6263/20"], BIND)
    scene(k, "favourable cooling change", "cooling_W_per_K", ["6", "11"], BIND)
    cell(k, "smaller capacity facilitates recovery", ("heat_capacity_J_per_K",), "5399", BIND)
    cell(k, "negative area", ("emissive_area_m2",), "-1")
    cell(k, "activation outside exp range", ("reactions", 0, "activation_J_per_mol"), "9"*60)
    cell(k, "negative reaction heat", ("reactions", 1, "heat_J"), "-1")
    add(k, "statement", "version drift", put(("statement", "version"), "2"), SCHEMA)
    add(k, "statement", "reordered kinetics", swap_items(("statement", "cell", "reactions"), 1, 2))
    rates = ("statement", "rate_brackets_per_s")
    add(k, "statement", "non-onset row removed", cut(rates, 0), BIND)
    add(k, "statement", "onset row removed", cut(rates, 4))
    add(k, "statement", "duplicate rate row", put(rates, lambda r: [r[1]] + r[1:]))
    add(k, "statement", "excess rate rows", put(rates, lambda r: r + r[:1]), SCHEMA)
    add(k, "statement", "rates silently reordered", swap_items(rates, 0, 1), BIND)
    add(k, "statement", "lower bound negative", put(rates + (0, "lower"), "-1"))
    add(k, "statement", "vacuous positive bracket", put(rates + (0, "upper"), "999"), BIND)
    add(k, "statement", "zero sample temperature", put(rates + (0, "T"), "0"))
    add(k, "statement", "tiny sample temperature", put(rates + (0, "T"), "1/" + "9"*60))

    k = "outage_bracket"
    claim(k, "onset free through next node", "stays_below_onset_for_outage_up_to_s", "4742")
    claim(k, "looser outage peak", "recoverable_peak_below_K", "421", BIND)
    claim(k, "outage point detached from entry", "no_return_from_K", "421")
    claim(k, "delay rounded down", "runaway_delay_at_most_s", "646")
    proof(k, "escape face outside physical range", ("corridor", 0, "z", 0), "2")
    proof(k, "reactant beyond unity", ("tube", 0, "enclosure", 2, 1), "2")
    proof(k, "nonpositive temperature", ("tube", 0, "enclosure", 0, 0), "0")
    proof(k, "empty corridor", ("corridor",), [])
    k = "linear_blindness"
    claim(k, "escape from 430 K rounded up", "escape_rate_at_least_K_per_s", "99/1000")
    claim(k, "weaker restoration rate", "escape_rate_at_least_K_per_s", "9/100", BIND)
    proof(k, "fraction decreasing at switch", ("corridor", -1, "z", 0), "0")
    proof(k, "missing tube data", ("tube", 0, "next"), [], SCHEMA)
    proof(k, "oversized tube", ("tube",), ["x"] * 5001, SCHEMA)
    claim("pack_baseline", "looser cell 2 onset", "cell2_onset_crossed_by_s", "116", BIND)

    target = b'"onset_margin_K":"10"\'''')
sub('            ("nested list for a number", b\'["10"]\')]:',r'''            ("nested list for a number", b'["10"]'), ("bare minus zero", b"-0"),
            ("bare minus zero decimal", b"-0.0"), ("bare exponential zero", b"0E+100"),
            ("zero fraction", b'"0/7"'), ("negative zero fraction", b'"-0/3"'),
            ("unit denominator", b'"10/1"'), ("padded denominator", b'"10/01"'),
            ("embedded space", b'"1 0"'), ("space before slash", b'"1 /2"'),
            ("denominator underscore", b'"1/1_0"'), ("slash plus", b'"1/+2"'),
            ("escaped NUL", b'"10\\u0000"'), ("unpaired surrogate", b'"\\ud800"'),
            ("infinity signed string", b'"+Infinity"'), ("exponent string", b'"1e1"'),
            ("huge bare exponent", b"1e-" + b"9"*100000),
            ("huge bare integer", b"9"*100000),
            ("huge denominator", b'"1/' + b"9"*100000 + b'"'),
            ("61 numerator digits", b'"' + b"9"*61 + b'"'),
            ("61 denominator digits", b'"1/' + b"9"*61 + b'"')]:''')
sub('    raw("deep nesting",',r'''    raw("escaped duplicate in tube",
        swap_text(b'"h":', b'"\\u0068":"1","h":'), "linear_blindness")
    raw("duplicate escaped reaction key",
        swap_text(b'"heat_J":', b'"heat_\\u004a":"1","heat_J":'))
    raw("duplicate in impulse data",
        swap_text(b'"label":', b'"la\\u0062el":"x","label":'), "pack_firewall")
    raw("bare boolean in proof", swap_text(b'"7863/20"', b"false"))
    raw("null in proof", swap_text(b'"7863/20"', b"null"))
    raw("oversized structure", lambda d: b"[" + b'"x",'*100001 + b'"x"]')
    raw("depth just outside limit", lambda d: b"["*17+d+b"]"*17)
    raw("deep nesting",''')
sub('    """Verdicts with pins active and with all digest checks disabled."""','    """Run both paths even when only proof data changed."""')
sub('    if case[2] == "proof":\n        return pinned, pinned     # statement untouched, so the pins do not intervene','''    module.PINS = {}
    # Never let a checksum stand in for an expected mathematical rejection.
    def unexpected_hash(_):
        raise RuntimeError("mutation reached checksum")
    module.digest_of = unexpected_hash''')
sub('def special(name):','def special(name, bound):')
sub('    basin = original("safe_basin")','''    basin = original("safe_basin")
    if not bound:
        module.PINS = {}''')
sub('module.verify_bytes(basin, True, "outage_bracket")','module.verify_bytes(basin, bound, "outage_bracket")')
s=s.replace('module.verify_bytes(dump(doc))','module.verify_bytes(dump(doc), bound)')
sub('    if name.startswith("paired:"):', '''    if name == "substituted pin and re-hashed scenario":
        doc = json.loads(basin)
        doc["statement"]["scenario"]["heat_W"][1] = "199"
        rehash(doc)
        if bound:
            module.PINS["safe_basin"] = doc["statement_sha256"]
        return module.guarded(lambda: module.verify_bytes(dump(doc), bound))[0], BIND
    if name.startswith("paired:"):''')
sub('        found = {k: json.loads(original(k))["statement"] for k in module.KINDS}', '''        found = {k: module.verify_bytes(original(k), bound, k)[1]
                 for k in ("pack_baseline", "pack_firewall")}''')
sub('        else:\n            found["pack_baseline"]["scenario"]["cooling_W_per_K"] = "1"', '''        elif name.endswith("capacity"):
            found["pack_baseline"]["cell"]["heat_capacity_J_per_K"] = "5401"
        elif name.endswith("rise"):
            found["pack_baseline"]["scenario"]["initial_K"] = "310"
        else:
            found["pack_baseline"]["scenario"]["cooling_W_per_K"] = "1"''')
sub('    return module.guarded(lambda: module.verify_bytes(basin))[0], MATH','''    elif name == "sabotage: reciprocal endpoints exchanged":
        original_rate = module.Kinetics.rate
        module.Kinetics.rate = lambda self, i, T, side: original_rate(self, i, T, not side)
    else:
        raise RuntimeError("unknown sabotage")
    return module.guarded(lambda: module.verify_bytes(basin, bound))[0], MATH''')
sub('           "true but weaker claim, re-hashed",','''           "substituted pin and re-hashed scenario", "paired: baseline capacity",
           "paired: baseline rise", "sabotage: reciprocal endpoints exchanged",
           "true but weaker claim, re-hashed",''')
sub('    if len(set(digests.values())) != 1:', '''    for _, out, _ in outputs.values():
        report = json.loads(out)
        expected = [k + ".json" for k in load_checker().KINDS] + ["paired_comparison"]
        if (report["overall"] != "ACCEPT" or [r["file"] for r in report["results"]] != expected
                or any(r["verdict"] != "ACCEPT" for r in report["results"])):
            problems.append("incomplete genuine report")
    if len({o[1] for o in outputs.values()}) != 1:''')
sub('    with ProcessPoolExecutor(workers) as pool, ThreadPoolExecutor(3) as shells:\n        control = shells.submit(controls, ThreadPoolExecutor(3))','''    with ProcessPoolExecutor(workers) as pool, ThreadPoolExecutor(4) as shells:
        control = shells.submit(controls, shells)''')
sub('        extra = [pool.submit(special, s) for s in SPECIAL]', '''        extra = [[pool.submit(special, s, bound) for bound in (True, False)] for s in SPECIAL]''')
sub('            runs += 1 if case[2] == "proof" else 2','            runs += 2')
sub('            got, want = future.result()\n            runs += 1\n            rows.append((name, [got], got == want))','''            results = [f.result() for f in future]
            runs += 2
            rows.append((name, [v for v, _ in results], all(v == w for v, w in results)))''')
sub('            dict.fromkeys(verdicts))))','            verdicts)))')
p.write_text(s)
