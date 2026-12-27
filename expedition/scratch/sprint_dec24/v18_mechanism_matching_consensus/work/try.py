import importlib.util,sys,json
sp=importlib.util.spec_from_file_location("v","[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v18_mechanism_matching_consensus/deliverable/verify_mechanism_consensus.py");V=importlib.util.module_from_spec(sp);sp.loader.exec_module(V)
g=V.genuine();bad=0
for n,c in g.items():
    r=V.CK.verdict(json.dumps(c))
    if r!=("accepted",[]): print("GENUINE",n,r,json.dumps(c)[:300]);bad+=1
pairs=set();alone=set()
for t in V.tampered(g):
    r=V.CK.verdict(json.dumps(t["certificate"]))
    if r!=("rejected",t["expected"]): print("TAMPER",t["name"],r,"expected",t["expected"])
    for x in r[1]: pairs.add((t["certificate"]["kind"],x))
    if len(r[1])==1: alone.add((t["certificate"]["kind"],r[1][0]))
for m in V.malformed(g):
    r=V.CK.verdict(m["text"])
    if r!=("refused",m["expected"]): print("MALFORMED",m["name"],r,m["expected"])
print(len(g),len(V.tampered(g)),len(V.malformed(g)),len(pairs),len(alone),sorted(pairs-alone))
for n in ("clarke_two_items","clarke_two_bidders","clarke_third_bidder","clarke_project","rebate_auction","rebate_project","unbalanced_auction","unbalanced_project","unbalanced_trade","settled_auction","settled_trade","receiver_complete","receiver_shortened","acceptance_unequal","acceptance_nine_rounds","lattice_pairs","unique_common_taste"): print(n,json.dumps(g[n]))
print(json.dumps(g["attack_three"]))
