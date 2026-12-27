from pathlib import Path
import json,textwrap
from fractions import Fraction
p=Path('fusion_cert_engine.py')
s=p.read_text().replace('    statement["replay"] = {"safe_steps": sum(len(t["steps"].split()) for t in below),\n                           "escape_steps": len(words.split())}', '''    def duration(tile):
        return sum(Q(1, 2**int(word[1:])) for word in tile["steps"].split())

    statement["replay"] = {"safe_steps": sum(len(t["steps"].split()) for t in below),
                           "escape_steps": len(words.split()),
                           "tile_end_s": [duration(t) for t in below + above]}''')
p.write_text(s)
# Independently sum the reviewed schedules as integer ticks.
literal = '# Durations of safe tiles in axis order, followed by the escape tile.\nHORIZONS = {\n'
for f in sorted(Path("certificates").glob("bracket*")):
    data=json.loads(f.read_bytes())["proof"]
    times=[]
    for row in data["safe_cover"]+data["escape_cover"]:
        ticks=sum(1<<(20-int(word[1:])) for word in row['steps'].split())
        times.append(str(Fraction(ticks,1<<20)))
    lines=textwrap.wrap(" ".join(times),width=88)
    literal+='    "' + f.stem[8:] + '": (\n        "'+' "\n        "'.join(lines)+'").split(),\n'
literal+='}\n\n\n'
p=Path('check_fusion_certificate.py')
s=p.read_text().replace('def case(name,',literal+'def case(name,')
s=s.replace('replay={"safe_steps": below, "escape_steps": above})','replay={"safe_steps": below, "escape_steps": above, "tile_end_s": HORIZONS[name]})')
s=s.replace('    counts = numbers(replay, "safe_steps", "escape_steps")\n    need([sum(len(steps) for _, _, steps in rows) for rows in pieces] == counts,', '''    ns, ne, ends = record(replay, "safe_steps", "escape_steps", "tile_end_s")
    need([sum(len(steps) for _, _, steps in rows) for rows in pieces] == [rational(ns), rational(ne)],''')
s=s.replace('    below, above = pieces\n','''    below, above = pieces
    need([sum(Fraction(1, 2**e) for _, e in steps) for _, _, steps in below + above]
         == vector(ends, len(below) + len(above)), "tile horizon changed")
''')
p.write_text(s)
p=Path('mutation_tests.py')
s=p.read_text().replace('    # Keep the length, remove nearly all elapsed time, and force a genuine\n    # endpoint test after valid modes. The proof must still reach its target.', '''    # Preserve the number of steps while removing most of the elapsed time.''')
s=s.replace('"replay.safe_steps": "1",','"replay.safe_steps": "1", "replay.tile_end_s.0": "1/32",')
p.write_text(s)
