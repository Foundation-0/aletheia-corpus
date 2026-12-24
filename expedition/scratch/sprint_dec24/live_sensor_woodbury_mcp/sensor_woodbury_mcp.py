"""Offline replay. No hardware or benchmark library is opened here."""
from hashlib import sha256
import json
import math
from pathlib import Path
import random
from statistics import fmean as mean, median, pstdev

ACTIONS = [[2048,8], [1024,4], [512,2], [32768,8]]
HAZ = ["thermal_zone7", "pkg_W", "gpu_W", "vram"]
TIERS = ["L1d", "L2", "LLC", "DRAM"]
P = 7
METHODS = ["static_blind", "random_poll", "all_sensors_poll", "shuffled_sensor_null", "woodbury_mcp"]
ROOT = Path(__file__).resolve().parent


def require(test, message):
    if not test:
        raise ValueError(message)


def dot(x, y):
    return sum(a*b for a,b in zip(x,y))


def mv(m, x):
    return [dot(row,x) for row in m]


def eye(n):
    return [[float(i==j) for j in range(n)] for i in range(n)]


def solve(m, b):
    n = len(b)
    a = [list(r)+[y] for r,y in zip(m,b)]
    for i in range(n):
        j = max(range(i,n), key=lambda j:abs(a[j][i]))
        a[i], a[j] = a[j], a[i]
        pivot = a[i][i]
        require(abs(pivot)>1e-12, "singular system")
        a[i] = [v/pivot for v in a[i]]
        for j in range(n):
            if j!=i:
                a[j] = [v-a[j][i]*w for v,w in zip(a[j],a[i])]
    return [r[-1] for r in a]


def schur(cov, a, s):
    require(s>0 and math.isfinite(s), "T4a invalid sensor noise")
    u = mv(cov,a)
    d = s+dot(a,u)
    require(d>0, "invalid Schur complement")
    return d/s, u, d


def update(mu, cov, a, s, value):
    # Exact scalar Gaussian conditioning. One matrix-vector product and one outer product.
    ratio, u, d = schur(cov,a,s)
    residual = (value-dot(a,mu))/d
    return ([x+v*residual for x,v in zip(mu,u)],
            [[x-v*w/d for x,w in zip(row,u)] for row,v in zip(cov,u)], ratio)


def quantile(xs,q):
    return sorted(xs)[round((len(xs)-1)*q)]


def watts(start, end, wrap):
    return 1000*((end[2]-start[2])%wrap)/(end[0]-start[0])


def value(k,obs,wrap):
    t,ns,x = obs[k]
    if k=="pkg_W":
        return watts(*x,wrap)
    if k=="gpu_W" or (k.endswith("_input") and "/temp" in k) or k.startswith("thermal_zone"):
        return x/1000
    if k=="vram":
        return x[0]/2**20
    if k=="util":
        return x[0]
    if k=="smi":
        return float(x.split(",")[0])
    if k in ("cpu","io","memory"):
        return float(x.split()[1].split("=")[1])
    if k=="meminfo":
        return float(x.split("MemAvailable:")[1].split()[0])/1024
    if k in ("chase","scan","touch"):
        return ns/1000
    return x


def target(row,wrap):
    post = row["post"]
    panel = list(row["panel"].values())
    return [post["temp"][2]/1000, watts(panel[0]["start"],panel[-1]["end"],wrap),
            post["gpu_W"][2]/1000, post["vram"][2][0]/2**20,
            row["tier"], row["obs"]["scan"][1]/1000, row["panel"]["0"]["ns"]/1000]


def column(xs):
    return mean(xs), pstdev(xs) or 1.0


def fit(trace):
    train = trace["rows"][:trace["split"][0]]
    wrap = trace["host"]["wrap"]
    targets = [target(row,wrap) for row in train]
    stats = [column(x) for x in zip(*targets)]
    z = [[(v-m)/sd for v,(m,sd) in zip(y,stats)] for y in targets]
    # Direct safety measurements have their own standardized axes. Train proxy
    # loadings for the other sensors using ridge regression (train only).
    gram = [[mean(r[i]*r[j] for r in z)+.15*(i==j) for j in range(P)] for i in range(P)]
    prior = eye(P)
    for i in range(4):
        prior[i][i] = (1.6,1.4,1.2,1.0)[i]
    for i in range(4,P):
        for j in range(4,i):
            prior[i][j] = prior[j][i] = gram[i][j]*.95
    sensors = {}
    for k in sorted(trace["catalog"]["paths"]):
        raw = [value(k,r["obs"],wrap) for r in train]
        cost = median(r["obs"][k][1] for r in train)/1000
        m,sd = column(raw)
        if k in HAZ:
            i = HAZ.index(k)
            m,sd = stats[i]
            a = eye(P)[i]
            s = max(.025, mean(((v-m)/sd-r[i])**2 for v,r in zip(raw,z)))
        else:
            y = [(x-m)/sd for x in raw]
            a = solve(gram,[mean(v*r[i] for v,r in zip(y,z)) for i in range(P)])
            s = max(.025, mean((v-dot(a,r))**2 for v,r in zip(y,z)))
            if min(raw)==max(raw):
                s = 1.
            if k=="scan":
                a = eye(P)[5]
        sensors[k] = dict(a=a,s=s,m=m,sd=sd,cost=cost,
                          eig=.5*math.log(schur(prior,a,s)[0])/cost)
    # Median paired runtimes, indexed by inferred working-set regime.
    times = [[median(r["panel"][str(i)]["ns"] for r in train if r["tier"]==t)
              for i in range(len(ACTIONS))] for t in range(4)]
    return dict(prior=prior, sensors=sensors, stats=stats, wrap=wrap, times=times,
                limits=[trace["host"]["crit"]/1000,trace["host"]["pl1"]/1e6,
                        quantile([y[2] for y in targets],.95),train[0]["obs"]["vram"][2][1]/2**20])


def spectral_step(diag, candidates):
    # The safety block starts diagonal and contains direct unit observations.
    # Its eigenvalues after a direct poll remain exactly the diagonal entries.
    def worst(c):
        k,i,s = c
        after = diag.copy()
        after[i] *= s/(s+diag[i])
        return (max(after),sum(after),k)
    return min(candidates,key=worst)[0]


def design(model, method, budget, rng):
    sensors = model["sensors"]
    remaining = list(sensors)
    cov = model["prior"]
    chosen = []
    if method=="random_poll":
        rng.shuffle(remaining)
    if method=="passive_only":
        remaining = [k for k in remaining if k not in ("scan", "touch", "chase")]
    while remaining:
        feasible = [k for k in remaining if sensors[k]["cost"]<=budget]
        if not feasible:
            break
        direct = [(k,HAZ.index(k),sensors[k]["s"]) for k in feasible if k in HAZ]
        if method in ("random_poll","all_sensors_poll"):
            k = feasible[0]
        elif direct and method!="det_only":
            k = spectral_step([cov[i][i] for i in range(4)],direct)
        else:
            def gain(k):
                b = sensors[k]
                return .5*math.log(schur(cov,b["a"],b["s"])[0])/b["cost"]
            k = max(feasible,key=gain)
            if gain(k)<1e-10:
                break
        b = sensors[k]
        chosen.append(k)
        remaining.remove(k)
        budget -= b["cost"]
        _,cov,_ = update([0.]*P,cov,b["a"],b["s"],0.)
    return chosen


def policy(model, method):
    rng = random.Random(473)
    cache = {}
    cadence = 1
    step = 0

    def decide(row, matched_budget=None):
        nonlocal cadence,step
        # Fast safety polls each frame. Secondary polls can be deferred one frame.
        budget = 900 if step%max(1,cadence)==0 else 550
        if matched_budget is not None:
            budget = matched_budget
        if method=="all_sensors_poll":
            budget = math.inf
        if method=="static_blind":
            budget = 0
        if budget not in cache or method=="random_poll":
            cache[budget] = design(model,method,budget,rng)
        polls = cache[budget]
        step += 1
        mu,cov = [0.]*P,model["prior"]
        for k in polls:
            b = model["sensors"][k]
            y = (value(k,row["obs"],model["wrap"])-b["m"])/b["sd"]
            mu,cov,_ = update(mu,cov,b["a"],b["s"],max(-5,min(5,y)))
        theta = [m+sd*v for (m,sd),v in zip(model["stats"],mu)]
        limits = model["limits"]
        tier = max(0,min(3,round(theta[4])))
        pressure = mu[5]>.75
        risk = (theta[0]>=limits[0]-4 or theta[1]>=.90*limits[1] or
                theta[2]>limits[2] or theta[3]>.90*limits[3])
        # Saturation of standardized innovations must never hide a hard limit.
        for k,limit in zip(HAZ,(limits[0]-2,limits[1],limits[2]*1.25,limits[3]*.9)):
            if k in polls and value(k,row["obs"],model["wrap"])>=limit:
                risk = True
        cadence = 1 if risk or pressure else 2
        options = [1,2] if risk else [0,1,2] if pressure else range(len(ACTIONS))
        action = min(options,key=lambda i:model["times"][tier][i])
        if method=="static_blind":
            action,cadence = 0,0
        return dict(action=action, tile_size=ACTIONS[action][0], active_rank_r=ACTIONS[action][1],
                    cache_tier=TIERS[tier], polling_cadence=cadence, theta_hat=theta, polls=polls,
                    budget_us=budget if math.isfinite(budget) else None)
    return decide


def det(m):
    a = [row[:] for row in m]
    result = 1.
    for i in range(len(a)):
        require(a[i][i]>0, "nonpositive determinant pivot")
        result *= a[i][i]
        for j in range(i+1,len(a)):
            scale = a[j][i]/a[i][i]
            for k in range(i,len(a)):
                a[j][k] -= scale*a[i][k]
    return result


def sequential(prior, measurements):
    mu, cov, product = [0.]*len(prior),prior,1.
    for a,s,y in measurements:
        mu,cov,ratio = update(mu,cov,a,s,y)
        product *= ratio
    return mu,cov,product


def batch_check(prior, measurements, result):
    # Independent normal equations in information form.
    n = len(prior)
    precision = [solve(prior,e) for e in eye(n)]
    rhs = [0.]*n
    for a,s,y in measurements:
        for i in range(n):
            rhs[i] += a[i]*y/s
            for j in range(n):
                precision[i][j] += a[i]*a[j]/s
    mu,cov,product = result
    expected = [solve(precision,rhs)]+[solve(precision,e) for e in eye(n)]
    error = max(abs(x-y) for r,w in zip([mu]+cov,expected) for x,y in zip(r,w))
    require(error < 1e-8, "batch mismatch")
    require(math.isclose(product,det(prior)*det(precision),rel_tol=1e-8), "product mismatch")
    return error


def measurements(model, obs, keys):
    for k in keys:
        b = model["sensors"][k]
        v = (value(k,obs,model["wrap"])-b["m"])/b["sd"]
        yield b["a"],b["s"],max(-5,min(5,v))


def null_gate(blind, shuffled):
    require(shuffled>=blind, "null beats blind")


def stale(samples, expected):
    require(all(x[0]<y[0] for x,y in zip(samples,samples[1:])), "stale timestamp")
    if expected and len(samples)>=8:
        require(len({s[2] for s in samples})>1, "stuck sensor")


def noise_audit(declared, observed):
    require(all(s>=v/100 for s,v in zip(declared,observed)), "understated noise")


def fault_tests(model, cal, test):
    passed = []
    def catches(name,reason,fn,*args):
        try:
            fn(*args)
        except ValueError as exc:
            require(str(exc)==reason, name+" wrong detector")
            passed.append(name)
        else:
            raise RuntimeError(name+" escaped")

    # Compare a fixed design, without allowing a different selection to mask SEIG-4.
    keys = ["thermal_zone7","pkg_W","touch","chase"]
    data = [list(measurements(model,r["obs"],keys)) for r in cal]
    truth = [[(v-m)/sd for v,(m,sd) in zip(target(r,model["wrap"]),model["stats"])] for r in cal]
    observed = [mean((v-dot(a,z))**2 for (a,_,v),z in zip(col,truth)) for col in zip(*data)]
    nominal = [s for a,s,v in data[0]]
    noise_audit(nominal,observed)
    bad = [s/10000 for s in nominal]
    noise_ratio = sequential(model["prior"],[(a,s/10000,y) for a,s,y in data[0]])[2]
    nominal_ratio = sequential(model["prior"],data[0])[2]
    require(noise_ratio>nominal_ratio, "noise fault failed to inflate determinant")
    catches("SEIG-4","understated noise",noise_audit,bad,observed)
    catches("T4a","T4a invalid sensor noise",sequential,eye(2),[([1,0],1,1),([2,0],0,2)])

    # A single-slot trap. Only the first coordinate has a planted spike.
    prior = [[9.,0.],[0.,1.]]
    candidates = [("thermal",0,1.),("other",1,.01)]
    options = {k:sequential(prior,[(eye(2)[i],s,[5.,0.][i])]) for k,i,s in candidates}
    pure = max(options,key=lambda k:options[k][2])
    safe = spectral_step([9.,1.],candidates)
    worst = lambda k:max(options[k][1][i][i] for i in range(2))
    require((pure,safe)==("other","thermal") and worst(pure)>worst(safe)
            and options[pure][0][0]<4<=options[safe][0][0], "T4c missed")
    passed.append("T4c")
    samples = [r["obs"]["thermal_zone7"] for r in cal]
    stale(samples,True)
    frozen = [[t,dt,samples[0][2]] for t,dt,v in samples]
    catches("stuck","stuck sensor",stale,frozen,True)
    catches("stale","stale timestamp",stale,[samples[0]]*len(samples),True)
    mu,cov,prod = sequential(model["prior"],data[0])
    batch_check(model["prior"],data[0],(mu,cov,prod))
    cov[0][0] += .01
    catches("Woodbury","batch mismatch",batch_check,model["prior"],data[0],(mu,cov,prod))
    catches("null","null beats blind",null_gate,1.,.99)
    # Deliberately injected reading, kept out of the host trace and all metrics.
    r = next(r for r in test if policy(model,"woodbury_mcp")(r)["polling_cadence"]==2)
    control = policy(model,"woodbury_mcp")(r)
    require(control["active_rank_r"]==8,"expected unrestricted control")
    v = r["obs"]["vram"]
    fake = dict(r["obs"],vram=[v[0],v[1],[v[2][1],v[2][1],0,0]])
    decision = policy(model,"woodbury_mcp")({"obs":fake})
    require(decision["active_rank_r"]<=4 and decision["polling_cadence"]==1, "VRAM guard")
    passed.append("VRAM")
    for k,x in [("thermal_zone7",99000),("gpu_W",25000)]:
        t,ns,_ = r["obs"][k]
        injected = {**r["obs"],k:[t,ns,x]}
        d = policy(model,"woodbury_mcp")({"obs":injected})
        require(d["active_rank_r"]<=4 and d["polling_cadence"]==1,k+" missed")
        passed.append(k)
    return dict(detected=passed,SEIG4_product_inflation=noise_ratio/nominal_ratio,
                T4c_worst=[worst(pure),worst(safe)],T4c_estimate=[options[k][0][0] for k in (pure,safe)])


def validate(trace):
    rows = trace["rows"]
    require(trace["version"]==1 and trace["actions"]==ACTIONS and
            trace["split"]==[64,96,len(rows)] and len(rows)==160, "bad split")
    paths = set(trace["catalog"]["paths"])
    previous = trace["raw_ns"]
    for row in rows:
        obs = row["obs"]
        require(set(obs)==paths and bool(row["pulse"])==row["loaded"],"incomplete frame")
        require(all(t>previous and dt>0 for t,dt,v in obs.values()),"sensor time")
        last = max(t+dt for t,dt,v in obs.values())
        panel = row["panel"]
        require(set(panel)==set(map(str,range(len(ACTIONS)))), "incomplete panel")
        checks = []
        for task in panel.values():
            t0,t1 = task["start"],task["end"]
            require(last<t0[0]<=task["t"]<task["t"]+task["ns"]<=t1[0] and
                    0<=t1[2]<trace["host"]["wrap"] and 0<=t0[2]<trace["host"]["wrap"],"panel time/energy")
            last = t1[0]
            checks.extend(task["check"])
        require(len(checks)==4*len(ACTIONS) and len(set(checks))==1,"output differs")
        require(all(t>last for t,dt,v in row["post"].values()),"post time")
        previous = max(t+dt for t,dt,v in row["post"].values())
    require(trace["peak_kib"]<2**21 and trace["exit_vram"][2][0]<50*2**20,"resource bound")


def atlas(trace,model):
    rows = trace["rows"]
    sensors = model["sensors"]
    keys = sorted(sensors,key=lambda k:-sensors[k]["eig"])
    result = {}
    for rank,k in enumerate(keys,1):
        reads = [r["obs"][k] for r in rows]
        idle,load = [[value(k,r["obs"],model["wrap"]) for r in rows if r["loaded"]==b]
                     for b in (False,True)]
        b = sensors[k]
        result[k] = dict(source=trace["catalog"]["paths"][k], median_us=median(x[1] for x in reads)/1000,
                         idle_mean=mean(idle),load_mean=mean(load),idle_sd=pstdev(idle),load_sd=pstdev(load),
                         delta=mean(load)-mean(idle),rank=rank if b["eig"] else None,
                         nats_per_us=b["eig"],budget_cost=b["cost"])
    return result


def permutation(n,seed):
    rng = random.Random(seed)
    p = list(range(n))
    while any(i==j for i,j in enumerate(p)):
        rng.shuffle(p)
    return p


def decisions(model,method,rows,budgets=None,seed=324):
    p = policy(model,method)
    indices = permutation(len(rows),seed) if method=="shuffled_sensor_null" else range(len(rows))
    return [p(rows[j],budgets[i] if method=="random_poll" else None) for i,j in enumerate(indices)]


def score(model,method,cal,test,cal_ds,ds):
    wrap = model["wrap"]
    cal_y = [target(r,wrap) for r in cal]
    test_y = [target(r,wrap) for r in test]
    # Affine calibration of runtime, with nonnegative slope and physical floor.
    x = [d["theta_hat"][-1] for d in cal_ds]
    y = [t[-1] for t in cal_y]
    mx,my = mean(x),mean(y)
    slope = max(0,sum((u-mx)*(v-my) for u,v in zip(x,y))/(sum((v-mx)**2 for v in x) or 1))
    pred = [max(0,my+slope*(d["theta_hat"][-1]-mx)) for d in ds]
    rmse = math.sqrt(mean((p-t[-1])**2 for p,t in zip(pred,test_y)))
    # Relative hot/high power events, plus absolute GPU power excursion and VRAM limits.
    limits = model["limits"]
    def cutoffs(samples):
        return [quantile(v,.90) for v in list(zip(*samples))[:2]]+[1.25*limits[2],.9*limits[3]]
    actual,alarm = cutoffs(cal_y),cutoffs([d["theta_hat"] for d in cal_ds])
    labels = [any(v>c for v,c in zip(t,actual)) for t in test_y]
    alerts = [any(v>c for v,c in zip(d["theta_hat"],alarm)) for d in ds]
    hits = sum(a and b for a,b in zip(labels,alerts))
    times,edp,costs,overruns = [],[],[],0
    for r,d in zip(test,ds):
        task = r["panel"][str(d["action"])]
        ms = task["ns"]/1e6
        energy_mj = ((task["end"][2]-task["start"][2])%wrap)/1000
        times.append(ms)
        if all(a["end"][2]!=a["start"][2] for a in r["panel"].values()):
            edp.append(energy_mj*ms)
        us = sum(r["obs"][k][1] for k in d["polls"])/1000
        costs.append(us)
        if d["budget_us"] is not None:
            nominal = sum(model["sensors"][k]["cost"] for k in d["polls"])
            require(nominal<=d["budget_us"]+1e-8,"budget mismatch")
            overruns += us>d["budget_us"]
        else:
            require(len(d["polls"])==len(model["sensors"]), "incomplete all-poll")
    return dict(rmse_us=rmse,events=sum(labels),
                hazard_coverage=[sum(k in d["polls"] for d in ds) for k in HAZ],alerts=sum(alerts),hits=hits,
                recall=hits/sum(labels) if any(labels) else None,
                alarm=alarm, event_cutoffs=actual, slope=slope,
                mean_work_ms=mean(times), edp_n=len(edp), mean_edp_mJ_ms=mean(edp),mean_poll_us=mean(costs),
                tax_pct=mean(costs)/(10*mean(times)),work_plus_poll_ms=mean(times)+mean(costs)/1000,
                over_budget=overruns,actions=[sum(d["action"]==i for d in ds) for i in range(len(ACTIONS))],
                tier_hits=sum(d["cache_tier"]==TIERS[r["tier"]] for d,r in zip(ds,test)))


def diagnostics(model,cal,test,cal_live,live,blind):
    # Bootstrap whole balanced blocks. This preserves pairing and adjacency within a block.
    rng = random.Random(101)
    pairs = []
    for d,r in zip(live,test):
        panel = r["panel"]
        selected = panel[str(d["action"])]
        def edp(a):
            return ((a["end"][2]-a["start"][2])%model["wrap"])/1000*a["ns"]/1e6
        valid = all(a["end"][2]!=a["start"][2] for a in panel.values())
        pairs.append(((selected["ns"]-panel["0"]["ns"])/1e3,
                      edp(selected)-edp(panel["0"]) if valid else None))
    blocks = [pairs[j:j+8] for j in range(0,len(pairs),8)]
    boot = []
    for _ in range(4096):
        sample = [r for b in rng.choices(blocks,k=len(blocks)) for r in b]
        boot.append([mean(x for x in v if x is not None) for v in zip(*sample)])
    ci = [[quantile(v,.025),quantile(v,.975)] for v in zip(*boot)]
    # Secondary negative control. Freeze the fitted controller and calibration,
    # then reassign whole held-out sensor windows, preserving all sensor covariances.
    nulls = []
    for seed in range(100):
        ds = decisions(model,"shuffled_sensor_null",test,seed=seed)
        nulls.append(score(model,"shuffled_sensor_null",cal,test,cal_live,ds)["rmse_us"])
    probes = {}
    for key in ("touch","chase"):
        def only(rows):
            return [dict(theta_hat=[0.]*6+[r["obs"][key][1]/1000],action=0,
                         budget_us=900,polls=[key],cache_tier="unknown") for r in rows]
        probes[key] = score(model,key,cal,test,only(cal),only(test))["rmse_us"]
    ablations = {}
    for method in ("det_only","passive_only"):
        ablations[method] = score(model,method,cal,test,decisions(model,method,cal),
                                  decisions(model,method,test))
    return dict(paired_delta_ci95_us_mJms=ci, shuffled_rmse_range_us=[min(nulls),max(nulls)],
                shuffled_wins=sum(v<blind["rmse_us"] for v in nulls),
                single_probe_rmse_us=probes, ablations=ablations)


def evaluate(trace):
    validate(trace)
    model = fit(trace)
    n,m,_ = trace["split"]
    cal,test = trace["rows"][n:m],trace["rows"][m:]
    faults = fault_tests(model,cal,test)
    cal_live = decisions(model,"woodbury_mcp",cal)
    live = decisions(model,"woodbury_mcp",test)
    require(live==[r["live"] for r in test],"live choices did not replay")
    require(all(set(HAZ)<=set(d["polls"]) for d in live),"safety coverage")
    errors = []
    for row,d in zip(test,live):
        obs = list(measurements(model,row["obs"],d["polls"]))
        prior = model["prior"]
        errors.append(batch_check(prior,obs,sequential(prior,obs)))
    scores = {}
    for method in METHODS:
        def run(rows,baseline):
            return decisions(model,method,rows,[d["budget_us"] for d in baseline])
        scores[method] = score(model,method,cal,test,run(cal,cal_live),run(test,live))
    blind = scores["static_blind"]
    null = scores["shuffled_sensor_null"]
    null_gate(blind["rmse_us"],null["rmse_us"])
    null_gate(blind["work_plus_poll_ms"],null["work_plus_poll_ms"])
    nv = [k for k,p in trace["catalog"]["paths"].items() if p.startswith("NVML/")]
    return dict(faults=faults, batch_max_error=max(errors),scores=scores,
                diagnostics=diagnostics(model,cal,test,cal_live,live,blind),
                live_mean_control_us=mean(r["control_ns"] for r in test)/1000,
                nvml_bundle_median_us=median(sum(r["obs"][k][1] for k in nv) for r in trace["rows"])/1000,
                atlas=atlas(trace,model))


def main():
    p = ROOT/"host_sensor_trace.json"
    raw = p.read_bytes()
    digest = sha256(raw).hexdigest()
    require(p.with_suffix(".sha256").read_text().strip()==digest+"  "+p.name,"trace digest")
    result = evaluate(json.loads(raw))
    print(json.dumps(dict(trace_sha256=digest,**result),sort_keys=True,allow_nan=False,indent=2))


if __name__=="__main__":
    main()
