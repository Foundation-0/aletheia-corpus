from pathlib import Path
import json
p=Path('check_fusion_certificate.py')
s=p.read_text().replace('THEOREMS.md','METHODS.md')
pins=[f'    "{f.stem}": "{json.loads(f.read_bytes())["statement_sha256"]}",' for f in sorted(Path('certificates').glob('*.json'))]
s=s.replace('PINS = {\n}', 'PINS = {\n'+'\n'.join(pins)+'\n}').replace('CONTRACT = {}',Path('../work/audit/contract').read_text())
s=s.replace('    if len(raw) > MAX_BYTES:', '''    if type(raw) is not bytes:
        raise SchemaReject("expected a byte string")
    if len(raw) > MAX_BYTES:''')
s=s.replace('    plant = numbers(plant, "growth_per_s", "wall_time_s", "coil_time_s")','''    *plant, d = numbers(plant, "growth_per_s", "wall_time_s", "coil_time_s", "disturbance_m_per_s")
    need(d == 0, "linear comparison requires zero disturbance")''')
s=s.replace('    kind, version, plant, limit, gap, gain, cost, start, claims = record(', '    kind, version, plant, limit, gap, gain, cost, start, claims, replay = record(').replace('"gain", "cost", "initial_displacement_m", "claims")','"gain", "cost", "initial_displacement_m", "claims", "replay")')
s=s.replace('    # The gain is the exact', '''    nl, ns, tl, ts = numbers(replay, "linear_steps", "saturated_steps", "linear_end_s", "saturated_end_s")
    need(len(linear) == nl and len(saturated) == ns, "witness step count changed")
    need(all(sum(Fraction(1, 2**e) for _, e in path) == end
             for path, end in ((linear, tl), (saturated, ts))), "witness horizon changed")

    # The gain is the exact''')
s=s.replace('    need(0 < start < gap,','    need(gain[0] * start > limit, "initial demand does not saturate")\n    need(0 < start < gap,')
s=s.replace('    kind, version, plant, limit, gap, gain, claims = record(', '    kind, version, plant, limit, gap, gain, claims, replay = record(').replace('        "gain", "claims")','        "gain", "claims", "replay")')
s=s.replace('    need(0 < ceiling < gap,','    need(escape <= through < ceiling < gap,')
s=s.replace('    below, above = pieces', '''    counts = numbers(replay, "safe_steps", "escape_steps")
    need([sum(len(steps) for _, _, steps in rows) for rows in pieces] == counts,
         "bracket step count changed")
    below, above = pieces''')
s=s.replace('    kind, version, box, limit, gap, base, law, shape, wide, escapes, claims = record(', '    kind, version, box, limit, gap, base, law, shape, wide, escapes, claims, replay = record(').replace('"capture_shape", "baseline_escape_m", "claims")','"capture_shape", "baseline_escape_m", "claims", "replay")')
s=s.replace('    need(0 < safe and min(escapes)', '''    count, duration = numbers(replay, "entry_steps", "entry_end_s")
    need(len(faces) == count and Fraction(len(faces), 2**int(exponent)) == duration,
         "entry horizon changed")
    need(0 < safe and min(escapes)''')
s=s.replace('<= peak**2 and peak < gap,','<= peak**2 and 0 < peak < gap,')
s=s.replace('        prop = self.propagator("free", exponent)\n        lo, hi', '        need(ulo <= uhi, "empty mixed voltage enclosure")\n        prop = self.propagator("free", exponent)\n        lo, hi')
s=s.replace('        if pinned:\n            digest = digest_of(statement)', '        digest = digest_of(statement)\n        if pinned:')
s=s.replace('        report["claims"] = {k: show(v) for k, v in RULES[kind](statement, proof).items()}\n        check_contract(kind, statement)\n        if not pinned and tag != digest_of(statement):\n            raise BindingMismatch("statement checksum is wrong")','''        check_contract(kind, statement)
        if tag != digest:
            raise BindingMismatch("statement checksum is wrong")
        fields = statement.copy()
        fields.pop("scope")  # exact model, policy and axis already checked
        report["claims"] = {k: show(v) for k, v in RULES[kind](fields, proof).items()}''')
s=s.replace('    if any(statements["bracket_nominal"]["plant"][k] != v for k, v in witness_plant.items()):','    if statements["bracket_nominal"]["plant"] != witness_plant or rational(witness_plant["disturbance_m_per_s"]) != 0:')
s=s.replace('    parser = argparse.ArgumentParser(description=', '    parser = argparse.ArgumentParser(allow_abbrev=False, description=')
s=s.replace('    if args.all == bool(args.files):','    if not args.files:\n        args.all = True\n    if args.all and args.files:')
p.write_text(s)
