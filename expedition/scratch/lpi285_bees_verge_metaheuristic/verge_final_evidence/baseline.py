import sys,json,multiprocessing as mp
sys.path[:0]=sys.argv[1:3]
import bench_verge_bees_aco as b,bench_verge_aco_obstructions as a
def base(seed):
    out={}
    for su, names in a.SUITES.items():
        cost=0
        ok=0
        for name in names:
            ls=a.build(name,seed)
            r=a.P.solve(ls,sum(l.n for l in ls),a.P.rng_for("run", seed, name, a.FULL),**a.ARMS[a.FULL])
            a.P.require(a.P.firewall(ls,r["certs"])==r["solved"],"bad replay")
            cost+=r["evals"];ok+=r["solved"]
        out[su.split("_")[0]]={a.FULL:[cost,ok]}
    for su in [*"ABCD",*b.BRIDGE]:
        res={}
        for arm in [b.FULL,'verge_greedy_local','bees_canonical']:
            z=b.job((su,arm,seed,b.BUDGET.get(su,6000),b.TUNED.get(su),b.BRIDGE.get(su)))
            res[arm]=[z['score'],int(z["hit"] is not None)]
        out[su]=res
    return out
if __name__=="__main__":
    with mp.get_context("fork").Pool(10) as p:
        rows=p.map(base,range(20261222,20261242))
    print(json.dumps({su:{arm:[r[su][arm] for r in rows] for arm in rows[0][su]} for su in rows[0]},sort_keys=True))
