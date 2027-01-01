#!/usr/bin/env python3
"""CPU audit. Run with NumPy and SciPy. Synthetic models, cached analytic FLOP counter only."""
import json
import math
from pathlib import Path
import runpy

import numpy as np
import scipy
from scipy.linalg import solve_triangular, svdvals
from scipy.special import lambertw
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import shortest_path

TOL = 1e-4
BASE = Path(__file__).resolve().parent


def chain(n, a=1.0):
    return np.diag(np.broadcast_to(a, n-1), -1)


def add_tree(j, n, gain=0.5, leaf_scale=1.0):
    """Last n nodes of j become leaves. Reduce adjacent pairs bottom-up."""
    assert n & (n-1) == 0
    m = len(j)
    v = np.zeros((m+n-1, m+n-1))
    v[:m, :m] = j
    level = np.arange(m-n, m)
    while len(level) > 1:
        k = len(level)//2
        v[m + np.arange(2*k)//2, level] = gain * np.broadcast_to(leaf_scale, 2*k)
        level = np.arange(m, m+k)
        m, leaf_scale = m+k, 1.
    return v


def fork_join(n):
    j = np.zeros((2*n-1, 2*n-1))
    i = np.arange(1, 2*n-1)
    j[i, (i-1)//2] = 1
    return add_tree(j, n)


def chain_band(n):
    return 4*math.sin(math.pi/(4*n+2))**2, 4*math.cos(math.pi/(2*n+1))**2


def band(d):
    sv = svdvals(d)
    return sv[-1]**2, sv[0]**2


def coeff(l, u):
    root = math.sqrt(u/l)
    rho = (root-1)/(root+1)
    return 4/(math.sqrt(l)+math.sqrt(u))**2, rho**2, rho


def hb_budget(r, tau):
    t = 0
    while (1+(1+r)*t)*r**t > tau:
        t += 1
    return t


def settle(j, n, force=1.):
    """b = -beta grad C. g is the exact local error at equilibrium.
    Audit with an oracle band and triangular solve. HB matvecs use only sparse edges.
    """
    L = len(j)
    d = np.eye(L)-j
    l, u = band(d)
    eta, mu, r = coeff(l, u)
    b = np.zeros(L)
    b[-1] = force
    g = solve_triangular(d.T, b)
    assert min(g) > 0
    t2 = hb_budget(r, TOL)
    tc = math.ceil(math.acosh(1/TOL)/math.log(1/r))
    guard = hb_budget(r, TOL*min(g[:n])/np.linalg.norm(g))
    dist = shortest_path(csr_matrix(j != 0), indices=L-1, directed=True, unweighted=True)
    d = csr_matrix(d)
    dt = d.T.tocsr()
    x = prev = np.zeros(L)
    last, first_reached = 0, None
    e = d @ x
    for t in range(1, guard+1):
        x, prev = x+mu*(x-prev)+eta*(b-dt@e), x
        e = d @ x
        if first_reached is None and e[0] != 0:
            first_reached = t
        rel = np.max(np.abs((e[:n]-g[:n])/g[:n]))
        if rel > TOL:
            last = t
        if t == t2:
            assert np.linalg.norm(e-g)/np.linalg.norm(g) <= TOL*1.0001
    assert last < guard and first_reached == dist[0]+1
    return dict(nodes=L, edges=int(np.count_nonzero(j)), to_root=int(max(dist)), lo=l, hi=u,
                kappa=u/l, hb_uniform_2norm=t2, chebyshev_band=tc,
                hb_leaf_settled=last+1, hb_leaf_guard=guard,
                first_nonzero_tick=first_reached, leaf_rel_at_guard=rel,
                all_edge_applications=2*int(np.count_nonzero(j))*(last+1),
                leaf_grad_first=g[0], leaf_grad_last=g[n-1])


def linear():
    data = {}
    for n in (16, 32, 64, 128, 256):
        # Same scalar task mean(theta) for sum_chain, direct_mean, corrected_skip.
        w = np.full(n, .5)
        w[-1] = 1.
        graphs = dict(sum_chain=chain(n), direct_mean=add_tree(chain(n,0),n),
                      corrected_skip=add_tree(chain(n,.5),n,leaf_scale=w),
                      skip_half=add_tree(chain(n,.5),n), skip_unit=add_tree(chain(n),n),
                      norm_tree=add_tree(chain(n,0),n,1/math.sqrt(2)))
        rows = {name:settle(j,n,1/n if name=='sum_chain' else 1.) for name,j in graphs.items()}
        theta = np.cos(np.arange(n)*.37)
        for name in ('sum_chain','direct_mean','corrected_skip'):
            row = rows[name]
            d = np.eye(row['nodes'])-graphs[name]
            v = np.zeros(len(d))
            v[:n] = theta
            assert abs(solve_triangular(d,v,lower=True)[-1]*(1/n if name=='sum_chain' else 1)-theta.mean()) < 1e-12
            v.fill(0)
            v[-1] = 1/n if name=='sum_chain' else 1
            assert np.allclose(solve_triangular(d.T,v)[:n],1/n,atol=1e-14,rtol=0)
        for name, l0 in [('sum_chain',n),('norm_tree',n.bit_length())]:
            assert np.allclose([rows[name]['lo'],rows[name]['hi']],chain_band(l0),rtol=2e-12,atol=0)
        j = fork_join(n)
        l, u = band(np.eye(len(j))-j)
        rows['fork_join'] = dict(nodes=len(j), kappa=u/l, lo=l, hi=u)
        # Factorized residual iteration, with one reverse tree pass then
        # parallel serial-body sweeps. Compare to the corrected function's exact 1/n.
        g = csr_matrix(graphs["corrected_skip"].T)
        b = np.eye(1, g.shape[0], g.shape[0]-1).ravel()
        e = np.zeros_like(b)
        h = n.bit_length()-1
        for t in range(1, h+n+1):
            e = b+g@e
            if t>h:
                rel = np.max(np.abs(e[:n]*n-1))
                assert rel == (.5**(t-h) if t-h < n else 0.)
                if rel <= TOL:
                    rows['corrected_skip']['adjoint_ticks'] = t
                    rows['corrected_skip']['active_adjoint_edges'] = 2*(n-1)+(t-h-1)*(n-1)
                    break
        data[n] = rows
    return data


def qwen_model():
    # Comparison matrices, no estimates from real weights.
    rstar = .75
    for _ in range(6):
        rstar -= (rstar**2+rstar**3-1)/(2*rstar+3*rstar**2)
    rows = []
    for r in (.60, rstar, .80, .90):
        j = chain(84,r)
        j[3*np.arange(28)+2,3*np.arange(28)] = r
        d = np.eye(len(j))-j
        l,u = band(d)
        z = np.zeros(84)
        z[-1]=1
        delta = solve_triangular(d.T,z)
        assert np.isclose(delta[2],(r*r+r**3)**27,rtol=1e-12,atol=0)
        rows.append(dict(edge=r, block_transfer=r*r+r**3, first_stream=delta[2],
                         lo=l,hi=u, kappa=u/l, comparison_worst=svdvals(2*np.eye(84)-d)[0]**2/l))
    f = runpy.run_path(str(BASE/'raw_t0/n6/relint/repo/qwen3/cost/compute_flops.py'))['compute_all_flops']()
    costs = {}
    bp = f['bp']['total']
    for mode in ('tanpc','dpc'):
        a = f[mode]
        fixed = a['total']-a['relaxation']
        tick = sum(a['one_full_tick'].values())
        costs[mode] = dict(full=a['total']/bp, fixed=fixed/bp,
                           tick_TF=tick/1e12, seven_full_ticks=(fixed+7*tick)/bp,
                           tick_budget_for_10x_speedup=(a['total']/10-fixed)/tick)
    c = np.array([[0,0,.6],[.6,0,0],[.6,.6,0]])
    return dict(bp_TF=bp/1e12,costs=costs,rstar=rstar,base_at_cap=62+84*math.log10(.6),
                base_at_transition=62+84*math.log10(rstar), comparison=rows,
                depth_free_kappa_at_06=(svdvals(np.eye(3)+c)[0]/svdvals(np.eye(3)-c)[-1])**2)


def nonlinear():
    # z_i = theta_i + 0.5*tanh(z_{i-1}), binary mean above.
    n = 128
    th = .32*np.sin(.3*np.arange(n)+.1)
    m = add_tree(chain(n,0),n)
    def forward(p):
        x = np.zeros(len(m))
        x[0] = p[0]
        for i in range(1,n):
            x[i] = p[i]+.5*np.tanh(x[i-1])
        for i in range(n,len(x)):
            x[i] = m[i] @ x
        return x
    def derivative(x):
        j = m.copy()
        i = np.arange(1,n)
        j[i,i-1] = .5*(1-np.tanh(x[i-1])**2)
        return j
    def err(x):
        e = x-m@x
        e[:n] -= th
        e[1:n] -= .5*np.tanh(x[:n-1])
        return e
    def loss(p):
        return (forward(p)[-1]-1)**2/2
    x0 = forward(th)
    assert np.linalg.norm(err(x0)) < 1e-14
    j = derivative(x0)
    d = np.eye(len(j))-j
    b = np.zeros(len(j))
    b[-1] = x0[-1]-1
    bp = solve_triangular(d.T,b)[:n]
    fd = np.array([(loss(th+v)-loss(th-v))/2e-5 for v in np.eye(n)*1e-5])
    diff = lambda a: np.linalg.norm(a-bp)/np.linalg.norm(bp)
    assert diff(fd) < 1e-8
    eta, mu, _ = coeff(*band(d))
    def live(beta,method):
        v = prev = np.zeros(len(d))
        for t in range(2000):
            x = x0+v
            jx = derivative(x)
            e = err(x) if method=='EP' else v-jx@v
            g = e-jx.T@e
            g[-1] += beta*(x[-1]-1)
            residual = np.linalg.norm(g)/abs(beta)
            if residual < 1e-11 and np.linalg.norm(v-prev)/abs(beta)<1e-11:
                return -e[:n]/beta, t, residual
            v, prev = v+mu*(v-prev)-eta*g, v
        raise AssertionError('unsettled live relaxation')
    tests = {}
    for mode in ('EP','DeltaPC'):
        rows = []
        for beta in (.1,.05,.025,.0125,.00625):
            pos,t,res = live(beta,mode)
            neg,tn,rn = live(-beta,mode)
            rows.append(dict(beta=beta, ticks_plus=t,ticks_minus=tn,max_residual=max(res,rn),
                             one_sided=diff(pos), centered=diff((pos+neg)/2)))
        assert rows[-1]['one_sided'] < .1*rows[0]['one_sided']
        assert rows[-1]['centered'] < .01*rows[0]['centered']
        tests[mode] = rows
    return dict(n=n, fd_relative=diff(fd), tangent=settle(j,n,-b[-1]), live=tests)


def scan(a,b):
    """All inclusive prefixes of x_i = b_i+a_i*x_{i-1}, x_{-1}=0.
    Pair compression followed by recovery of omitted nodes.
    """
    if len(a)==1:
        return b.copy()
    x = scan(a[1::2]*a[::2], b[1::2]+a[1::2]*b[::2])
    y = np.empty_like(b)
    y[1::2] = x
    y[0] = b[0]
    y[2::2] = b[2::2]+a[2::2]*x[:-1]
    return y


def schur_baoab():
    # Nonconstant frozen Jacobians on a nonlinear chain. Nonuniform mass check.
    n = 128
    x = np.zeros(n)
    for i in range(1,n):
        x[i] = np.tanh(x[i-1])+.01*math.cos(.4*i)
    a = 1-np.tanh(x[:-1])**2
    d = np.eye(n)-chain(n,a)
    rhs = np.zeros(n)
    rhs[-1] = 1.
    adj = scan(np.r_[0.,a[::-1]],rhs[::-1])[::-1]
    sol = scan(np.r_[0.,a],adj)
    assert np.max(abs(d@sol-adj)) < 1e-12
    s = np.geomspace(1.,4.,n)
    mass = 1/s**2
    hess = d.T@(mass[:,None]*d)
    l,u = band(d*s[None,:]/s[:,None])
    eta,mu,_ = coeff(l,u)
    h = math.sqrt(4/(l+u))
    p = h*rhs/2
    z = y = prev = np.zeros(n)
    diffs = []
    for t in range(300):
        p = p-h/2*(hess@z-rhs)
        z = z+(h/2)*p/mass
        p = mu*p
        z = z+(h/2)*p/mass
        p = p-h/2*(hess@z-rhs)
        y,prev = y+mu*(y-prev)+eta*(rhs-hess@y)/mass,y
        diffs.append(np.max(abs(z-y)))
    assert max(diffs) < 1e-8
    return dict(n=n,scan_levels_per_solve=2*(n.bit_length()-1),
                scan_stationarity_inf=np.max(abs(d.T@(d@sol)-rhs)),
                scan_gradient_inf=np.max(abs(d@sol-solve_triangular(d.T,rhs))),
                baoab_max_abs_position_difference=max(diffs), mass_range=[mass.min(),mass.max()])


def scales():
    rows = []
    for n in (16,64,84,128,256):
        for logR in (0.,math.log(n),.5*(n-1)):
            q = math.exp(-logR/(n-1))
            l,u = band(np.eye(n)-chain(n,q))
            rows.append(dict(n=n,ln_R=logR,edge=q,kappa=u/l))
    # Deliberately aligned 62 decades, stored as a split v. x*=1 and a positive nudge.
    n = 84
    a = 10**(62/(n-1))
    s = np.geomspace(1e-62,1.,n)
    v = .05*np.arange(1,n+1)
    merged = (1+s*v).astype('f')-np.float32(1)
    e = np.diff(np.r_[np.float32(0),v.astype('f')])
    expected = .05
    assert max(abs(e-expected)) < 1e-6
    frontier = []
    for N in (16,64,128,256):
        gain = 1.5
        # Gauge budget R=a^N. The clipped gauge allows growth at the ends.
        k = N/lambertw(N).real
        i = np.arange(N+1)
        t = np.minimum(gain**i,np.maximum(gain**(i-N),np.sqrt(k)*np.exp(-i/k)))
        scale = gain**i/t
        assert scale.min() >= 1-1e-14 and scale.max() <= gain**N*(1+1e-14)
        l,u = band(np.eye(N+1)-chain(N+1,t[1:]/t[:-1]))
        l0,u0 = chain_band(N+1)
        frontier.append(dict(N=N,K=k,matched_kappa=u0/l0,clipped_kappa=u/l))
    return dict(unit_chain=rows, expanding=frontier, aligned_gain=a, merged_zero_count=int(np.sum(merged==0)),
                split_max_relative_error=float(max(abs(e-expected))/expected),
                s_underflows=int(np.sum(s.astype('f')==0)))

if __name__ == '__main__':
    print(json.dumps(dict(numpy=np.__version__,scipy=scipy.__version__,tol=TOL,
                          chains_and_skips=linear(),qwen_comparison=qwen_model(),
                          nonlinear=nonlinear(),scan_and_baoab=schur_baoab(),gauge=scales()),
                     indent=2,allow_nan=False))
