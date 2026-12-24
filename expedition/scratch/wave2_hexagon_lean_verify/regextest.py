import re
line = '{"in":2606,"str":{"pre":0,"str":"propext"}}'
STR_RE = re.compile(r'^\{"in":(\d+),"str":\{"pre":(\d+),"str":"((?:[^"\\]|\\.)*)"\}$')
m = STR_RE.match(line)
print("match:", m.groups() if m else None)
# simpler alternative
S2 = re.compile(r'^\{"in":(\d+),"str":\{"pre":(\d+),"str":"(.*)"\}$')
m2 = S2.match(line)
print("match2:", m2.groups() if m2 else None)
