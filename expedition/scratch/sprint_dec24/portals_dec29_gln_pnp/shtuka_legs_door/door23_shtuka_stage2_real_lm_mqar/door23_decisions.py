"""No averaging across seeds or selection of a different arm per cell."""
from door23_data import require
from door23_meter import LIMIT, DEVICES, energy
from door23_tasks import EVAL, SPEED, POLICIES, STEPS_A, STEPS_B, EPISODES, WALL
from shtuka_stage2_models import ARMS, PURE, HYBRID, DIAG, ROPE, UNCAL
from verify_door23_exact import SEEDS, valid, TOL

CANDIDATES = (PURE, HYBRID)
CONTROLS = (ROPE, DIAG, UNCAL)


def check_grid(d, gpu):
    seeds = set(map(str,SEEDS))
    a,b,c = (d[k] for k in ('A','B','C'))
    require(set(a) == set(b) == set(c) == seeds, 'seed grid')
    table = d['architectures']
    require(set(table) == set(ARMS) and len({v['parameters'] for v in table.values()}) == 1,
            'parameter mismatch')
    for seed in seeds:
        require(set(a[seed]) == set(b[seed]) == set(ARMS) and set(c[seed]) == set(POLICIES),
                'arm grid')
        for arm in ARMS:
            lm, rec = a[seed][arm], b[seed][arm]
            require(lm['train']['steps'] == (STEPS_A if gpu else 2)
                    and rec['train']['steps'] == (STEPS_B if gpu else 2), 'unequal budget')
            require(lm['validation_bytes'] == (60 if gpu else 2)*1024, 'unpaired bytes')
            for n in map(str,EVAL):
                require(min(lm['bpb'][n], lm['w8a8_bpb'][n]) > 0 and
                        lm['delta_bpb'][n] == lm['w8a8_bpb'][n]-lm['bpb'][n], 'LM score')
                for kind in ('mqar','q8'):
                    score = rec['scores'][kind][n]
                    require(score['queries'] == (EPISODES if gpu else 4)*4, 'query count')
                    for key in ('correct','scrambled_input','random_label'):
                        require(0 <= score[key] <= 1 and
                                score[key] == score['hits'][key]/score['queries'], 'recall score')
            for n in map(str,SPEED):
                speed = lm['speed'][n]
                if gpu:
                    require(speed['tokens'] == speed['forwards']*4*int(n)
                            and speed['wall_s'] >= 1.5 and speed['power_samples'] >= 5
                            and speed['tok_s'] == speed['tokens']/speed['wall_s']
                            and 0 < speed['peak_allocated_bytes'] < LIMIT, 'timed run')
                    measured = energy(d['resources']['raw_s_w_bytes'], speed['start_s'],
                                      speed['end_s'], speed['tokens'])
                    require(all(speed[k] == v for k,v in measured.items()), 'power replay')
                else:
                    require(speed['tok_s'] is None and speed['energy_tok_per_j'] is None,
                            'unexpected CPU performance')
        for policy, row in c[seed].items():
            require(row['final_parameters'] == table[PURE]['parameters'] and
                    row['validation_bpb'] > 0 and len(row['phases']) == 2 and
                    row['train']['steps'] == sum(p['steps'] for p in row['phases']),
                    'growth capacity or steps')
            require((row['shock'] is None) == (policy == 'full_scratch'), 'birth grid')
            if gpu:
                require(row['budget_s'] == WALL and WALL <= row['elapsed_s'] < WALL+0.025 and
                        all(0 < p['last_step_s'] <= deadline+1e-7 and p['steps'] > 0
                            for p,deadline in zip(row['phases'],(WALL*0.4,WALL))), 'unmatched slots')
                if policy != 'full_scratch':
                    require(WALL*0.4 <= row['birth_time_s'] < WALL*0.4+0.025, 'birth timing')
    if gpu:
        r = d['resources']
        require(d['gpu'] in DEVICES and r['exit_allocated_bytes'] == 0 and r['suite_wall_s'] < 600
                and 0 < r['peak_allocated_bytes'] <= r['peak_reserved_bytes'] < LIMIT
                and 0 < r['peak_sampled_board_bytes'] < LIMIT, 'GPU resources')


def compare(d, gpu):
    check_grid(d,gpu)
    details = {}
    winners = {k:[] for k in ('KG-2','KG-3','KG-4')}
    for arm in CANDIDATES:
        speed_ok, lm_ok, recall_ok = gpu, True, True
        rows = {}
        for seed, group in d['A'].items():
            rec = d['B'][seed]
            row = dict(speed_ratios={}, bpb_deltas={}, recall={})
            for n in map(str,EVAL):
                delta = {c:group[arm]['bpb'][n]-group[c]['bpb'][n] for c in CONTROLS}
                row['bpb_deltas'][n] = delta
                if n != '128':
                    lm_ok &= max(delta[DIAG],delta[UNCAL]) < 0
                for kind in ('mqar','q8'):
                    score = rec[arm]['scores'][kind][n]
                    margin = score['correct']-max(score['random_label'],score['scrambled_input'],1/16)
                    diffs = {c:score['correct']-rec[c]['scores'][kind][n]['correct'] for c in CONTROLS}
                    row['recall'][kind+'_'+n] = dict(null_margin=margin, accuracy_deltas=diffs)
                    if n != '128':
                        recall_ok &= min(diffs[DIAG],diffs[UNCAL]) > 0 and margin >= 0.10
            if gpu:
                for n in map(str,SPEED):
                    p,t = group[arm]['speed'][n], group[ROPE]['speed'][n]
                    rate, eff = p['tok_s']/t['tok_s'], p['energy_tok_per_j']/t['energy_tok_per_j']
                    row['speed_ratios'][n] = dict(tok_s=rate,tok_per_j=eff)
                    if int(n) >= 1024:
                        speed_ok &= rate >= 2.0 and eff >= 1.8
            rows[seed] = row
        for k, passed in zip(winners,(speed_ok,lm_ok,recall_ok)):
            if passed:
                winners[k].append(arm)
        details[arm] = rows
    growth = {}
    births_ok = trap = True
    for seed, group in d['C'].items():
        trial = group['differential']
        for p in POLICIES[:3]:
            s = group[p]['shock']
            births_ok &= max(s['delta_loss'],s['max_abs_logit_diff']) < TOL
        growth[seed] = {p:dict(delta_bpb=trial['validation_bpb']-group[p]['validation_bpb'],
                               step_advantage=trial['train']['steps']-group[p]['train']['steps'])
                        for p in POLICIES[1:]}
        trap &= all(growth[seed][p]['delta_bpb'] < 0 for p in POLICIES[1:3])
    gates = {'KG-1': valid(d['oracle']) and births_ok, **{k:bool(v) for k,v in winners.items()},
             'KG-5':trap and births_ok}
    d['comparisons'] = dict(by_arm=details, growth=growth, satisfying_arms=winners)
    d['gates'] = {k:('PASS' if ok else 'KILL') if gpu else 'UNMEASURED_CPU' for k,ok in gates.items()}
    d['stage2_pass'] = gpu and all(gates.values())
    d['verdict'] = ('PASS' if d['stage2_pass'] else 'KILL') if gpu else 'CPU_SMOKE_ONLY'
