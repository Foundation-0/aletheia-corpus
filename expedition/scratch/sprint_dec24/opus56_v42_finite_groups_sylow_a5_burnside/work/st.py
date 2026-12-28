import json,collections
for f in ("certificates.json","mutants.json"):
    d=json.load(open(f)); c=collections.Counter(x["code"] for x in d); print(f,len(d),len(c),sorted(c.items()))
    print(sorted(collections.Counter(x["kind"] for x in d).items()))
