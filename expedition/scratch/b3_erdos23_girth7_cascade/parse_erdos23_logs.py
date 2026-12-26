"""Parse the 9 raw erdos23 T^0 logs. Usage: python3 -I -B parse_erdos23_logs.py [--detail]"""
import json, sys, re, collections, os, datetime
A = '[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/'
LOGS = [
 ('1 Opus R1', A+'lpi277_opus56_frontier/lpi277d_erdos23_opus56.jsonl'),
 ('2 Astra R1', A+'lpi278_jsp_and_pingpong/pp_combo1_r1_astra63_erdos23.jsonl'),
 ('3 Opus R2a', A+'lpi278_jsp_and_pingpong/pp_combo1_r2_opus56_erdos23.jsonl'),
 ('4 Opus R2b', A+'lpi278_jsp_and_pingpong/pp_combo1_r2b_opus56_erdos23.jsonl'),
 ('5 Astra Audit1', A+'lpi278_jsp_and_pingpong/blinded_referee_erdos23_astra.jsonl'),
 ('6 Opus E2E', A+'lpi278_jsp_and_pingpong/erdos23_end_to_end_opus56.jsonl'),
 ('7 Opus E2E finish', A+'lpi278_jsp_and_pingpong/erdos23_e2e_finish_opus56.jsonl'),
 ('8 Astra Audit2', A+'lpi278_jsp_and_pingpong/blinded_referee_erdos23_e2e_astra.jsonl'),
 ('9 Sonnet pkg', A+'lpi278_jsp_and_pingpong/pkg_math0_erdos23_sonnet55.jsonl'),
]
LEANERR = re.compile(r'error: |unsolved goals|declaration uses .sorry.|unknown (identifier|constant)|type mismatch|maximum recursion|deterministic. timeout', re.I)
PIVOT = re.compile(r'\b(dead end|pivot|obstruction|abandon|does not work|doesn.t work|retract|switch(ing)? to|new approach|fails?)\b', re.I)


def blocks(msg):
    c = msg.get('content') if isinstance(msg, dict) else None
    if isinstance(c, list):
        return c
    return [{'type': 'text', 'text': c}] if isinstance(c, str) else []


def parse(path):
    r = dict(model=set(), ts=[], assistant=0, user=0, tools=collections.Counter(), cli=None,
             result=None, lean_err=[], pivots=[], cwd=None,
             codex=collections.Counter(), usage=None, nonjson=0)
    for line in open(path):
        try:
            d = json.loads(line)
        except Exception:
            r['nonjson'] += 1
            continue
        t = d.get('timestamp') or d.get('written_at')
        if t:
            r['ts'].append(t)
        ty = d.get('type')
        if ty == 'item.completed':
            it = d.get('item', {})
            k = it.get('type')
            r['codex'][k] += 1
            if k == 'command_execution' and it.get('exit_code') not in (0, None):
                r['codex']['cmd_nonzero_exit'] += 1
        elif ty == 'turn.completed':
            r['usage'] = d.get('usage')
        if ty == 'system' and d.get('subtype') == 'init':
            r['cli'] = d.get('claude_code_version'); r['cwd'] = d.get('cwd'); r['model'].add(d.get('model'))
        elif ty == 'assistant':
            r['assistant'] += 1
            m = d.get('message', {}); r['model'].add(m.get('model'))
            for b in blocks(m):
                if b.get('type') == 'tool_use':
                    r['tools'][b.get('name')] += 1
                elif b.get('type') == 'text':
                    for s in re.split(r'(?<=[.!?])\s+', b.get('text', '')):
                        if PIVOT.search(s) and len(s) < 400:
                            r['pivots'].append((t, s.strip()))
        elif ty == 'user':
            r['user'] += 1
            for b in blocks(d.get('message', {})):
                if b.get('type') == 'tool_result':
                    c = b.get('content')
                    c = ' '.join(x.get('text', '') for x in c if isinstance(x, dict)) if isinstance(c, list) else str(c)
                    for ln in c.splitlines():
                        if LEANERR.search(ln):
                            r['lean_err'].append((t, ln.strip()[:200]))
        elif ty == 'result':
            r['result'] = d
    return r


def main():
    detail = '--detail' in sys.argv
    for name, p in LOGS:
        r = parse(p); res = r['result'] or {}
        ts = sorted(r['ts'])
        mt = datetime.datetime.fromtimestamp(os.stat(p).st_mtime, datetime.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')
        print(f"## {name}  (file mtime UTC {mt})")
        if r['codex']:
            print(f" FORMAT=codex (no in-log timestamps, no model field) items={dict(r['codex'])} usage={r['usage']} nonjson_header_lines={r['nonjson']}")
            print()
            continue
        print(f" file={p}\n models={sorted(x for x in r['model'] if x)} cli={r['cli']}")
        print(f" start={ts[0] if ts else None} end={ts[-1] if ts else None} duration_ms={res.get('duration_ms')} api_ms={res.get('duration_api_ms')} num_turns={res.get('num_turns')} cost={res.get('total_cost_usd')}")
        print(f" derived_turns(tool_calls+1 if result present)={sum(r['tools'].values()) + (1 if res else 0)}")
        print(f" assistant_msgs={r['assistant']} user_msgs={r['user']} tool_calls={sum(r['tools'].values())} {dict(r['tools'])}")
        print(f" lean/err lines={len(r['lean_err'])} pivot-sentences={len(r['pivots'])} stop={res.get('stop_reason')} subtype={res.get('subtype')}")
        if detail:
            for t, s in r['lean_err'][:40]:
                print('  ERR', t, s)
            for t, s in r['pivots'][:60]:
                print('  PIV', t, s)
            print('  RESULT:', (res.get('result') or '')[:3000])
        print()


main()
