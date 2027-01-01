"""Read-only check of E8 generation. Run with argument 8 and assertions on."""
from generate8 import *
assert n == 8 and __debug__
p = Path(__file__).with_name("single8.cert")
tokens = Counter(json.loads(line)[0] for line in p.read_text().splitlines())
assert tokens == Counter(l=10112, r=3773, k=228, d=6)
S = set()
replay(p.name, S, 2)
G = {twist(x,14) for x in anchors(7,1449)}
assert len(S)==14913 and len(G)==240 and G <= S
print("All 240 targets verified without two-degree generation.")
