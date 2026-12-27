p='../deliverable/check_fusion_certificate.py';s=open(p).read()
a=s.index("    h = Fraction(1, 2**int(exponent))\n    top, wtop");b=s.index("    need(top <= previous, \"worst traj")
new='''    exponent = int(exponent)
    slow = Tube(growth[1], wall[1], coil, push, law, limit)
    fast = Tube(growth[1], wall[0], coil, push, law, limit)
    held = nearest(-limit)
    need(Fraction(held, ONE) == -limit, "voltage limit is off the grid")
    worst, quick = slow.start(safe, safe), fast.start(safe, safe)
    clock, previous = Fraction(0), None
    need(faces and faces[0][0] <= 0, "entry strip misses the origin")
    for low, face in faces:
        after = slow.move(slow.propagator("free", exponent), worst.c + [held, ONE], worst)
        quick = fast.move(fast.propagator("free", exponent), quick.c + [held, ONE], quick)
        w = (quick.bounds([0, 1, 0])[0], worst.bounds([0, 1, 0])[1])
        x = (after.bounds([0, 0, 1])[0], worst.bounds([0, 0, 1])[1])
        need(worst.bounds([1, 0, 0])[0] + after.bounds([0, 1, 0])[0] > 0,
             "comparison field changes sign")
        need(previous is None or low <= previous, "entry strip has a gap")
        need(all(form(outer, v) <= 1 for v in product((low, face), w, x)),
             "entry strip leaves the outer ellipsoid")
        need(law[0] * face + law[1] * w[0] + law[2] * x[0] >= limit,
             "recovery law is not saturated outside the ellipsoid")
        worst, previous = after, face
        top = worst.bounds([1, 0, 0])[1]
        need(top <= peak and face > -gap, "upper comparison solution fails the peak bound")
        clock += Fraction(1, 2**exponent)
'''
s=s[:a]+new+s[b:]
s=s.replace('''    need(top <= peak, "peak bound fails")
    # Remaining''','''    # Remaining''')
# decay bounds: only upper needed
a=s.index("def decay_bounds");b=s.index("def recovery_upgrade")
s=s[:a]+'''def decay_factor(ratio):
    """Upper bound on exp(-ratio), ratio >= 0: reciprocal of a partial sum."""
    term = total = Fraction(1)
    for k in range(1, 26):
        term = term * ratio / k
        total += term
    return 1 / total


'''+s[b:]
s=s.replace("    left = decay_bounds(wait * decay / 10)[1]**10\n","    left = decay_factor(wait * decay)\n").replace("wait * decay <= 40","wait * decay <= 20")
s+='''

# ------------------------------------------------------ literal study contract
CONTRACT = {}
RULES = {"linear_blindness": linear_blindness, "baseline_basin": baseline_basin,
         "bracket_adverse": bracket, "bracket_favorable": bracket,
         "bracket_nominal": bracket, "recovery_upgrade": recovery_upgrade}


def check_contract(kind, statement):
    if statement != CONTRACT[kind]:
        raise BindingMismatch("statement differs from the reviewed study")


def show(value):
    return str(value)


def verify(raw, expected=None, pinned=True):
    """Return (verdict, report). Never raises on bad input."""
    report = {}
    try:
        kind, statement, tag, proof = decode(raw)
        report["kind"] = kind
        if expected is not None and kind != expected:
            raise BindingMismatch("certificate kind does not match its file name")
        if pinned:
            digest = digest_of(statement)
            report["statement_sha256"] = digest
            if tag != digest or digest != PINS.get(kind):
                raise BindingMismatch("statement digest is not the reviewed digest")
        report["claims"] = {k: show(v) for k, v in RULES[kind](statement, proof).items()}
        check_contract(kind, statement)
        if not pinned and tag != digest_of(statement):
            raise BindingMismatch("statement checksum is wrong")
        verdict = "ACCEPT" if pinned else "ACCEPT_UNBOUND"
    except SchemaReject as exc:
        verdict, report["reason"] = "SCHEMA_REJECT", str(exc)
    except BindingMismatch as exc:
        verdict, report["reason"] = "BINDING_MISMATCH", str(exc)
    except MathReject as exc:
        verdict, report["reason"] = "MATH_REJECT", str(exc)
    except Exception as exc:  # fail closed
        verdict, report["reason"] = "EXEC_ERROR", type(exc).__name__
    report["verdict"] = verdict
    return verdict, report


def cross_check(reports, statements):
    """The upgrade must quote exactly the escape thresholds that were proved."""
    quoted = statements["recovery_upgrade"]["baseline_escape_m"]
    for name in ("adverse", "favorable", "nominal"):
        if reports["bracket_" + name]["claims"]["escape_m"] != quoted[name]:
            raise MathReject("upgrade quotes a different " + name + " escape threshold")
    witness = rational(statements["linear_blindness"]["initial_displacement_m"])
    if not rational(quoted["nominal"]) <= witness <= rational(
            statements["recovery_upgrade"]["claims"]["safe_m"]):
        raise MathReject("witness is outside the recovered range")
    same = [s.get("gain", s.get("baseline_gain")) for s in statements.values()]
    limits = [s["voltage_limit_m_per_s"] for s in statements.values()]
    gaps = [s["wall_clearance_m"] for s in statements.values()]
    if any(v != row[0] for row in (same, limits, gaps) for v in row):
        raise MathReject("certificates use different hardware or baseline gains")
    if statements["baseline_basin"]["basin_shape"] != statements["recovery_upgrade"]["handover_shape"]:
        raise MathReject("handover set is not the certified baseline basin")
    box = statements["recovery_upgrade"]["uncertainty"]
    if statements["baseline_basin"]["uncertainty"] != box:
        raise MathReject("certificates use different uncertainty boxes")
    growth, wall, push = box["growth_per_s"], box["wall_time_s"], rational(box["disturbance_m_per_s"])
    corners = {"adverse": (growth[1], wall[1], push), "favorable": (growth[0], wall[0], -push)}
    for name in ("adverse", "favorable", "nominal"):
        plant = statements["bracket_" + name]["plant"]
        g, t, d = plant["growth_per_s"], plant["wall_time_s"], rational(plant["disturbance_m_per_s"])
        if name in corners and (g, t, d) != corners[name]:
            raise MathReject("bracket plant is not the stated corner")
        if not (rational(growth[0]) <= rational(g) <= rational(growth[1])
                and rational(wall[0]) <= rational(t) <= rational(wall[1]) and abs(d) <= push
                and plant["coil_time_s"] == box["coil_time_s"]):
            raise MathReject("bracket plant is outside the uncertainty box")
    witness_plant = statements["linear_blindness"]["plant"]
    if any(statements["bracket_nominal"]["plant"][k] != v for k, v in witness_plant.items()):
        raise MathReject("witness plant is not the nominal plant")


def main(argv=None):
    parser = argparse.ArgumentParser(description="Verify FusionCert-Q certificates.")
    parser.add_argument("files", nargs="*")
    parser.add_argument("--all", action="store_true",
                        help="check every published certificate and their agreement")
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--unbound", action="store_true",
                        help="diagnostic: do not consult the trusted digests")
    args = parser.parse_args(argv)
    if args.all == bool(args.files):
        parser.error("give certificate files or --all")
    paths = ([HERE / "certificates" / (k + ".json") for k in KINDS] if args.all
             else [Path(f) for f in args.files])
    reports, statements, worst = {}, {}, "ACCEPT"
    results = []
    for path in paths:
        try:
            with open(path, "rb") as handle:
                raw = handle.read(MAX_BYTES + 1)
        except OSError:
            verdict, report = "EXEC_ERROR", {"verdict": "EXEC_ERROR", "reason": "unreadable file"}
        else:
            expected = path.stem if path.stem in KINDS else None
            verdict, report = verify(raw, expected, not args.unbound)
            if verdict in ("ACCEPT", "ACCEPT_UNBOUND"):
                reports[report["kind"]] = report
                statements[report["kind"]] = json.loads(raw)["statement"]
        results.append({"file": path.name, **report})
        if worst in ("ACCEPT", "ACCEPT_UNBOUND"):
            worst = verdict
    summary = {"certificates": results}
    if args.all:
        agreement = "SKIPPED"
        if len(reports) == len(KINDS):
            try:
                cross_check(reports, statements)
                agreement = "PASS"
            except MathReject as exc:
                agreement, worst = "FAIL: " + str(exc), "MATH_REJECT"
        summary["agreement"] = agreement
    summary["verdict"] = worst
    if args.json:
        print(json.dumps(summary, sort_keys=True, indent=1))
    else:
        for row in results:
            print(row["verdict"], row["file"], row.get("reason", ""))
        if args.all:
            print("agreement", summary["agreement"])
        print(worst)
    return EXIT[worst]


if __name__ == "__main__":
    sys.exit(main())
'''
open(p,'w').write(s)
