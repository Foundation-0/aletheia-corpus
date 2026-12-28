from pathlib import Path
p=Path('../deliverable/src/verify_cpu.py')
t=p.read_text().replace('    return dict(peak_mib=peak,','''    def stats(items):
        if not items:
            return None
        freq = [x["measured_hz"] for x in items]
        worst = max(x["max_sample_gap_s"] for x in items)
        return dict(hz=[min(freq), max(freq)], max_gap_ms=worst*1000,
                    valid=min(freq) >= 90 and max(freq) <= 110 and worst <= .05)

    gaps_over_limit = [[t-meta["start"], (u-t)*1000] for t,u in zip(times, times[1:])
                       if meta["start"] <= t < u <= meta["end"] and u-t > .05]
    return dict(deployment=stats(runs), warmup=stats(meta["warmups"]), stage=stats([meta]),
                gaps_over_limit=gaps_over_limit, peak_mib=peak,''').replace('    gates["all_intervals"] = trace["valid"]','').replace('gates=gates, telemetry=trace,','gates=gates, telemetry=trace,')
p.write_text(t)
p=Path('report.py')
t=p.read_text().replace('def diagnose(k):','''def timed_board(full=False):
    records=[]
    for k in ('lens','pilot','11','22','33'):
        t=summary[k]['telemetry']
        a,b=t['deployment'],t['warmup']
        fields=[k,*a["hz"],a["max_gap_ms"],'PASS' if a['valid'] else 'FAIL',
                *([*b['hz'],b['max_gap_ms'],'PASS' if b['valid'] else 'FAIL'] if b else ['n/a']*4)]
        records.append(fields if full else [f'{v:.4f}' if isinstance(v,float) else v for v in fields])
    return table('Stage MinHz MaxHz Gap(ms) Timed WarmMinHz WarmMaxHz WarmGap(ms) Warmup',records)

def diagnose(k):''').replace('{board()}\n\n{tele}', '''{timed_board()}

{tele}

{board()}''').replace("board(True),telegram", "timed_board(True),'Whole stages including setup and teardown',board(True),telegram")
p.write_text(t)
