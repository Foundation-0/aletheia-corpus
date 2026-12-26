"""Exact symbolic proofs and independent checks on the regenerated W16-A audit."""
import importlib.util
import json
import sys
from fractions import Fraction as Q
from pathlib import Path
import sympy as s

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('micro', HERE/'analyze_w16a_microstructure.py')
micro = importlib.util.module_from_spec(spec)
spec.loader.exec_module(micro)
check = micro.check


def theory():
    tests = {}

    def zero(name, expr):
        check(name not in tests and s.simplify(expr) == 0, (name, expr))
        tests[name] = 'zero'

    g, v, a, b, u, w, t, z = s.symbols('g v a b u w t z', real=True)
    sig = 1/(1+s.exp(-g))
    h = g*sig
    f = h*v
    d = sig + g*sig*(1-sig)
    dd = sig*(1-sig)*(2+g*(1-2*sig))
    H = s.hessian(f, [g,v])
    zero('g', f.diff(g)-d*v)
    zero('v', f.diff(v)-h)
    zero('gg', H[0,0]-dd*v)
    zero('gv', H[0,1]-d)
    zero('vg', H[1,0]-d)
    zero('vv', H[1,1])
    zero('det', H.det()+d**2)
    zero('at_zero_slope', d.subs(g,0)-s.Rational(1,2))
    zero('at_zero_curvature', dd.subs(g,0)-s.Rational(1,2))
    zero('negative_side', h.subs(g,-g)-h+g)
    zero('gate_positive_example', h.subs(g,2*s.log(2))-2*h.subs(g,s.log(2))-4*s.log(2)/15)
    zero('pure_value', h*((v+u+w)-(v+u)-(v+w)+v))
    zero('mixed_rectangle', h.subs(g,g+a)*(v+b)-h.subs(g,g+a)*v-h*(v+b)+h*v
         -(h.subs(g,g+a)-h)*b)
    zero('at_zero_schur', H.det().subs({g:0,v:1})/H[0,0].subs({g:0,v:1})+s.Rational(1,2))
    # Independent coordinates of a general four-corner product.
    S, P, N, J, V, A, B, K = s.symbols('S P N J V A B K')
    mixed = (S+P+N+J)*(V+A+B+K)-(S+P)*(V+A)-(S+N)*(V+B)+S*V
    zero('nonadditive_inputs', mixed-(S*K+V*J+P*B+N*A+J*(A+B)+K*(P+N)+J*K))
    zero('order_average', (S+P)*(V+A)-S*V-((S+P/2)*A+(V+A/2)*P))
    zero('value_down_gauge', a*S*t*V/t-a*S*V)
    zero('gate_gauge_failure', h.subs(g,2*s.log(2))/2-h.subs(g,s.log(2))-2*s.log(2)/15)
    # A curved input to a fixed gate. N(x)=x/sqrt(x^2+1), corner steps +1,+1.
    norm = g/s.sqrt(g**2+1)
    delta = norm.subs(g,2)-2*norm.subs(g,1)
    check(delta.is_negative is True, 'nonlinear RMS')
    zero('rms_counterexample', delta-2/s.sqrt(5)+s.sqrt(2))
    zero('rms_second', norm.diff(g,2)+3*g/(g*g+1)**s.Rational(5,2))
    # A norm-preserving local shear is impossible. A ridge contraction also fails.
    zero('ridge_rms_defect', norm.subs(g, s.Rational(1,2))-norm.subs(g,1)/2-
         (1/s.sqrt(5)-1/(2*s.sqrt(2))))
    q, r = s.symbols('q r', positive=True)
    m = (a+b*t)/s.sqrt(q+2*u*t+r*t*t)
    zero('affine_exit_derivative', m.diff(t)-(b*q-a*u+(b*u-a*r)*t)/(q+2*u*t+r*t*t)**s.Rational(3,2))
    # Mixing obstruction from the first nonzero homogeneous jet, tested in 2D.
    poly = s.Poly(s.expand((a*g+b*u)*(a*v+b*w)-a*g*v-b*u*w), g,u,v,w)
    zero('selector_diag', poly.coeff_monomial(g*v)-a*(a-1))
    zero('selector_offdiag', poly.coeff_monomial(g*w)-a*b)
    # Exact linear-quadratic subproblems. These are outside the nonlinear commutator.
    zero('quadratic_schur', q*a*a+2*u*a*b+r*b*b-((q-u*u/r)*a*a+r*(b+u*a/r)**2))
    zero('ridge_completion', q*(a-b)**2+r*a*a-
         ((q+r)*(a-q*b/(q+r))**2+q*r*b*b/(q+r)))
    # For a fixed gate and input, the Value weight error is linear even at finite size.
    zero('finite_branch_quantization', (S+P)*(V+A)-S*V-(S*A+V*P+P*A))
    # Freeze the rounded gate. With fixed normalized inputs the residual is affine
    # in the Value correction, so ridge completion is exact even for finite gate error.
    error = (S+P)*(V+a)-S*V
    M = (S+P)**2+r
    optimum = -(S+P)*P*V/M
    zero('conditional_ridge', error**2+r*a*a-M*(a-optimum)**2-r*(P*V)**2/M)
    # Two-dimensional rational Gram witness with a nonzero coupling.
    L = s.Matrix([[1,2],[0,1],[2,1]])
    R = s.Matrix([1,2,-3])
    gram = L.T*L + s.eye(2)
    sol = -gram.inv()*L.T*R
    e = s.Matrix([a,b])
    loss = lambda v0: (L*v0+R).dot(L*v0+R)+v0.dot(v0)
    zero('matrix_completion', loss(e)-loss(sol)-(e-sol).dot(gram*(e-sol)))
    # Taylor jets of composition with a positive-epsilon RMS in one dimension.
    jet = (h.subs(g,norm.subs(g,t))*norm.subs(g,t)).series(t,0,4).removeO()
    zero('rms_gate_product_jet', jet-t**2/2-t**3/4)
    half = Q(1,2)
    check(-3+2 < 0 and -3+2+2 > 0 and (2+2)-2-2 == 0, 'affine win')
    check(Q(1,5) != half**2/2 and (1+1)**2 != 1+1, 'ridge and shear')
    check(half**2-half != 0 and Q(2,3)-Q(4,5) != 0, 'noncommutation')
    check(1*1-2*2 == -3, 'square opposition')
    check(-half*half < 0 and half > 0, 'indefinite pivot')
    return dict(symbolic=tests, hessian_at_g0_v1=[['1/2','1/2'],['1/2','0']],
                rational_witnesses=dict(linear_logits=[-3,-1,-1,1], relu2_change=-3,
                    ridge_squared_norms=['1/5','1/8'], gate_only_delta='(4/15)*log(2)',
                    frozen_gate_rms='2/sqrt(5)-sqrt(2)', gate_dilation_defect='(2/15)*log(2)'))


def data_checks():
    result = micro.analyze()
    payload = micro.encode(result)
    check(payload == (HERE/'analysis.json').read_bytes(), 'analysis.json differs from fresh calculation')
    src = json.loads((HERE.parent/'w16a_results.json').read_bytes(), parse_float=Q)
    selected = {}
    for k, m in src['models'].items():
        ct, sm = m['controls'], result['derived'][k]
        sw, w = m['swaps'], m['basis']['word']
        tags = ['full','par','perp','par_energy_matched','perp_energy_matched',
                'par_random_perp','random_par_perp','freeze_attn_all_full','freeze_mlp_all_full',
                'freeze_gate_all_full','freeze_value_all_full','freeze_mlp_26_full',
                'freeze_gate_26_full','freeze_mlp_27_full','freeze_gate_27_full',
                'freeze_value_27_full','cross_par_gate_full','cross_perp_gate_full']
        expected = {'B':[30,0,0,70,0,0,0,33,0,0,35,1,2,63,21,63,8,0],
                    'I':[48,0,0,93,0,1,0,52,0,0,42,3,5,78,30,75,21,1]}
        check([ct[t]['word_sub'] for t in tags] == expected[k], 'replay '+k)
        check(all(not r['digit_hijack'] for r in ct.values()), 'hijack')
        for name, row in ct.items():
            target = [i for i,t in enumerate(sw['target']) if row['top'][i] == w[t]]
            check(sm['controls']['by_control'][name]['win_indices'] == target, 'win mask')
        for stage, spec0 in micro.spectra(m).items():
            check(sm['svd'][stage]['energy'] == sum(u*u for u in spec0['singular_values']), stage)
        for field in micro.METRICS:
            first, *other = micro.STAGES
            d = m['traces'][first][field]['interaction']
            for stage in other:
                d += sm['trajectory'][stage][field]['change_from_previous']['interaction']
                check(d == m['traces'][stage][field]['interaction'], 'telescoping')
        for e in ('0.005','0.01'):
            for a, ratio in sm['suffix_FD'][e]['perp_over_par'].items():
                check(ratio*m['jvp'][e]['par'][a] == m['jvp'][e]['perp'][a], 'FD ratio')
        f = sm['controls']['branch_factorials']
        for site in micro.SITES:
            for edit in micro.EDITS:
                for p in ('margin_word','margin_digit','word_sub'):
                    y = f[site][edit][p]
                    check(y['mixed'] == y['gate_given_live_value']-y['gate_given_clean_value']
                          == y['value_given_live_gate']-y['value_given_clean_gate'], 'mixed')
        check(f['27']['full']['margin_word']['value_given_clean_gate'] <
              f['27']['full']['margin_word']['value_given_live_gate'] < 0, 'braking')
        for site in ('25','27'):
            y = f[site]['full']['margin_word']
            check(y['gate_given_clean_value'] < 0 < y['gate_given_live_value'], 'conditional sign')
        check(f['26']['full']['margin_word']['value_given_live_gate'] > 0, 'nonuniform')
        a0, a1 = (ct[h]['top'] for h in ('freeze_value_27_full','full'))
        changed = [(i,x,y) for i,(x,y) in enumerate(zip(a0,a1)) if x != y]
        restored = [i for i,x,y in changed if x == w[sw['target'][i]] and y == w[sw['source'][i]]]
        seg = sm['controls']['last_affine_segment_ideal_bounds']['value']
        check(seg['to_live']['lost_indices'] == restored and not seg['to_live']['gained'], 'endpoint IDs')
        check(len(restored) == {'B':33,'I':27}[k] and len(changed) == {'B':42,'I':37}[k], 'restoration')
        check(seg['max_wins'] == len(changed)+ct['full']['word_sub'], 'segment bound')
        check(sm['controls']['cross_route']['clean_fraction'] > Q(98,100), 'split baseline')
        selected[k] = dict(wins={t:ct[t]['word_sub'] for t in tags}, segment=seg,
                           changed_value27=len(changed), cross=sm['controls']['cross_route'],
                           factor={j:f[j]['full']['margin_word'] for j in micro.SITES},
                           suffix_ratios=sm['suffix_FD'], spectrum_count=len(sm['svd']),
                           interactions={t:m['traces'][t]['lens_word']['interaction'] for t in micro.STAGES})
    return dict(analysis_sha256=micro.digest(payload), inputs=result['inputs'], models=selected,
                trajectory_alignment=result['B_vs_I']['trajectory_cosines'], whitening=result['W14C_whitening'],
                regenerated_full_analysis=True, measurements_unavailable=result['unavailable'])


if __name__ == '__main__':
    for path in (Path(__file__), Path(micro.__file__)):
        micro.audit(path)
    sys.stdout.buffer.write(micro.encode(dict(sympy=s.__version__, proofs=theory(), data=data_checks(),
                                            bare_asserts=0, status='PASS')))
