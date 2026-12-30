#!/usr/bin/env python3
"""CLI-level audit. Run in the working directory against a writable copy only.
Default mode reports all observations, including counterexamples to input pinning.
--strict requires clean rejection of every negative test. --r4 checks mode parity.
"""
import ast
import copy
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

WORK = Path.cwd().resolve()
VERIFIERS = ('verify_wave2_exact.py','independent_recheck.py')
CANDIDATE = VERIFIERS + ('mutate_wave2_exact.py',)
INDEPENDENT = 'independent_audit_conj33.py'
MODES = ['-I -B','-I -O -B','-I -B -W error']
ENV = dict(os.environ, CUDA_VISIBLE_DEVICES='', PYTHONDONTWRITEBYTECODE='1',
           LC_ALL='C', TMPDIR=str(WORK))
CERT = 'cert/wave2_certificate.json'


def require(value, message):
    if not value:
        raise ValueError(message)


def digest(b):
    return hashlib.sha256(b).hexdigest()


def static(path):
    with path.open(encoding='utf8') as stream:
        root = ast.parse(stream.read())
    managed = {id(item.context_expr) for n in ast.walk(root)
               if isinstance(n,ast.With) for item in n.items}
    stats = {key:[] for key in ['assert','inexact_literal','inexact_call','division',
             'open_without_with','managed_open','fullmatch','weak_match','negative_power']}
    for node in ast.walk(root):
        if isinstance(node,ast.Assert):
            stats['assert'].append(node.lineno)
        if isinstance(node,ast.Constant) and type(node.value).__name__ in ('float','complex'):
            stats['inexact_literal'].append(node.lineno)
        if isinstance(node,(ast.BinOp,ast.AugAssign)) and isinstance(node.op,ast.Div):
            stats['division'].append(node.lineno)
        if isinstance(node,ast.BinOp) and isinstance(node.op,ast.Pow) and isinstance(
                node.right,ast.UnaryOp) and isinstance(node.right.op,ast.USub):
            stats['negative_power'].append(node.lineno)
        if isinstance(node,ast.Call):
            name = getattr(node.func,'id',getattr(node.func,'attr',None))
            if name in ('float','complex','from_float','sqrt','exp','log'):
                stats['inexact_call'].append(node.lineno)
            if name in ('open','fullmatch','match','search'):
                kind = ('managed_open' if id(node) in managed else 'open_without_with') if name=='open' else (
                    'fullmatch' if name=='fullmatch' else 'weak_match')
                stats[kind].append(node.lineno)
    return stats


def run(folder, script, mode, *args):
    return subprocess.run([sys.executable,*mode.split(),str(script),*args],
        cwd=folder,env=ENV,stdout=subprocess.PIPE,stderr=subprocess.PIPE,
        check=False,timeout=120)


def parity(folder):
    rows = []
    for script in (*CANDIDATE,INDEPENDENT):
        own = script==INDEPENDENT
        ref = None
        for mode in MODES:
            p = run(folder, WORK/script if own else script, mode, *([CERT] if own else []))
            if ref is None:
                ref = p.stdout
            rows.append(dict(script=script,mode=mode,rc=p.returncode,stderr_bytes=len(p.stderr),
                stdout_sha256=digest(p.stdout),same_bytes=p.stdout==ref))
            require(p.returncode==0 and not p.stderr and p.stdout==ref and ref, str(rows[-1]))
        if own:
            require(json.loads(ref)['status']=='PASS','independent')
            (WORK/'independent_audit_conj33.json').write_bytes(ref)
    return dict(python=sys.version.split()[0],runs=rows,all_rc0_no_stderr_identical=True)


def mutants(original):
    raw = json.loads(original)
    def change(name,keys,val):
        obj = copy.deepcopy(raw)
        pos = obj
        for key in keys[:-1]:
            pos = pos[key]
        pos[keys[-1]] = val
        return name,json.dumps(obj,ensure_ascii=True).encode()
    yield 'valid_original',original
    yield 'valid_reformatted',json.dumps(raw,sort_keys=True).encode()
    yield 'valid_escape',original.replace(b'"target"',b'"t\\u0061rget"')
    for label,value in [('lf','1\n'),('crlf','1\r\n'),('nul','1\x00'),('space','1 '),
                        ('utf_digit','\u0661'),('sign','+1'),('over_one','1/1'),
                        ('nonprimitive','2/2'),('neg_zero','-0'),('long','1'*5000)]:
        yield change('rational_'+label, ['examples',0,'K'],value)
    yield change('variable_lf',['operator','A','vars',0],'P\n')
    for label,value in [('high',b'\\ud83d'),('low',b'\\ude00'),('broken_pair',b'\\ud800\\u0030'),
                        ('utf8_surrogate',b'\xed\xa0\x80'),('valid_pair_wrong_role',b'\\ud83d\\ude00')]:
        yield label,original.replace(b'theorem_applies',value,1)
    yield 'duplicate_decoded',original.replace(b'"g_scale":',b'"g_\\u0073cale": 3, "g_scale":')
    yield 'duplicate_root',b'{"schema":"candidate-wave2-cert-v1",'+original[1:]
    yield 'utf8_bom',b'\xef\xbb\xbf'+original
    yield 'trailing_json',original+b'{}'
    yield 'deep',b'['*80+b']'*80
    for bad in (b'3.0',b'3e0',b'-0',b'NaN',b'Infinity',b'03'):
        yield 'token_'+bad.decode(),original.replace(b'"g_scale": 3',b'"g_scale": '+bad)
    r = ['orbit','runs']
    for name,path,bad in [
        ('bool_exp',['operator','A','terms',0,0,0],True),
        ('bool_idx',r+[0,'first_V_negative_while_positive'],True),
        ('bool_init',r+[0,'init',0],True),
        ('int_flag',['examples',0,'hagihara_II2_holds'],0),
        ('wrong_case',['target'],raw['target'].replace('II-2','II-3')),
        ('wrong_version',['target'],raw['target'].replace('v2','v1')),
        ('target_lf',['target'],raw['target']+'\n'),
        ('role',['examples',1,'role'],'theorem_applies'),
        ('schema',['schema'],'candidate-wave2-cert-v2'),
        ('seed',['tail','seed'],1),('weak_depth',['lemmaB','symbolic_depth'],1),
        ('protocol_change',['sums','check_upto'],301),
        ('coefficient',['operator','A','terms',0,1],'8'),
        ('reorder',['operator','A','terms'],raw['operator']['A']['terms'][::-1]),
        ('trimmed_witness',['examples',0,'cert_Lambda_a_minus_b'],['0','1','0']),
        ('nonprimitive_witness',['examples',0,'cert_Lambda_a_minus_b'],['0','2']),
        ('delete_two',r,raw['orbit']['runs'][:4]),
        ('duplicate_run',r+[5],raw['orbit']['runs'][4]),
        ('scaled_init',r+[0,'init'],[2,2,2]),('bad_count',r+[0,'num_negative'],147),
        ('zero_init',r,[dict(init=[0,0,0],num_negative=0,sign_change_indices=[],
                         first_V_negative_while_positive=None,first_negative_after=None)]),
        ('singular_encoding',['examples',1,'P'],dict(num=['-2','3','-1'],den=['-3','0','3'])),
        ('closed_hole',['examples',1,'b_closed'],dict(num=['-9','9'],den=['0','-1','1']))]:
        yield change(name,path,bad)
    # A distinct valid control with all reported derived values updated coherently.
    other = copy.deepcopy(raw['examples'][1])
    other.update(Q=dict(num=['-26','18'],den=['27','486']),
                 a_closed=dict(num=['-9','-135'],den=['0','1','18']),
                 x_times_Q_minus_RP_limit='5/18')
    yield change('different_control',['examples',1],other)
    other = copy.deepcopy(raw['examples'][0])
    other.update(K='1/2',cert_a_minus_K_over_n2=['51','124','72'])
    yield change('different_K',['examples',0],other)


def integrity(folder):
    # A digest supplied independently of the writable copy binds the document and code.
    anchors = {'43ed53651ef0b2b63b20cca92085fe0d3c01473aca39d8f8578b4b42bec076af': 'original',
               '5a4e62d16f9717247100b2297178dff2ed0d27f92a04b9f45e209b19a12a27a5': 'patched'}
    raw = (folder/'SHA256SUMS').read_bytes()
    require(digest(raw) in anchors,'unknown snapshot')
    entries = [line.split('  ') for line in raw.decode('ascii').splitlines()]
    require(len(entries)==10 and all(digest((folder/f).read_bytes())==h for h,f in entries),
            'manifest mismatch')
    doc = 'CONJECTURES_WAVE2_REPORT.md'
    changed = (folder/doc).read_bytes().replace(b'case (II-2)',b'case (II-3)',1)
    expected = dict((f,h) for h,f in entries)[doc]
    require(digest(changed)!=expected, 'statement mutation')
    altered = raw.replace(expected.encode(),digest(changed).encode())
    require(digest(altered) not in anchors, 'manifest mutation')
    return dict(label=anchors[digest(raw)],files=len(entries),changed_report_rejected=True,
                changed_manifest_rejected=True)


def probe(folder):
    manifest = integrity(folder)
    stats = {f:static(folder/f) for f in (*CANDIDATE,'build_cert.py')}
    stats[INDEPENDENT] = static(WORK/INDEPENDENT)
    data = (folder/CERT).read_bytes()
    cases = list(mutants(data))
    require(all(b!=data for k,b in cases[1:]),'no-op mutation')
    require(len(set(k for k,b in cases))==len(cases),'duplicate case names')
    require(len(set(b for k,b in cases))==len(cases),'duplicate cases')
    tests = {}
    findings = {}
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        temp = Path(tmp)
        sample = temp/'test.json'
        for script in VERIFIERS:
            outcomes = {}
            anomalies = []
            def check(label,prog,*args,valid=False,mode=MODES[2]):
                p = run(folder,prog,mode,*args)
                out = p.stdout.decode('utf8','replace').splitlines()
                err = p.stderr.decode('utf8','replace').splitlines()
                verdict = 'accept' if not p.returncode else 'reject'
                if err or p.returncode not in (0,1,2):
                    verdict = 'unclean'
                outcomes[label] = dict(rc=p.returncode,stderr_bytes=len(p.stderr),outcome=verdict,
                     last=(err or out or [''])[-1].replace(tmp,'<temporary>')[:180])
                if verdict != ('accept' if valid else 'reject'):
                    anomalies.append(label)
            for label,payload in cases:
                sample.write_bytes(payload)
                check(label,script,str(sample),valid=label in ('valid_original','valid_reformatted','valid_escape'))
            check('missing_file',script,str(temp/'absent.json'))
            check('extra_argument',script,CERT,'ignored')
            src = (folder/script).read_text(encoding='utf8')
            prog = temp/script
            for name,body in [('assert','assert True'),('literal','return 1.0'),('division','return 1 / 2')]:
                # Uncalled function. Self-audits should inspect even under -O.
                prog.write_text(src+'\n\ndef unused_probe():\n    '+body+'\n',encoding='utf8')
                check('source_'+name,prog,CERT,mode=MODES[1])
            tests[script] = outcomes
            findings[script] = anomalies
    return dict(integrity=manifest,python=sys.version.split()[0],certificate_sha256=digest(data),
                manifest_sha256=digest((folder/'SHA256SUMS').read_bytes()),
                scripts=stats,cli=tests,unexpected=findings,per_verifier=len(outcomes),
                scope='Negative tests require rejection under a fixed snapshot protocol. Some mutations are equivalent encodings or valid alternative inputs.')


if __name__=='__main__':
    require(len(sys.argv) in (2,3),'folder [--r4|--strict]')
    folder = Path(sys.argv[1]).resolve()
    require(folder.is_relative_to(WORK) and folder!=WORK and os.access(folder,os.W_OK),
            'specify a writable working copy')
    flag = sys.argv[2] if len(sys.argv)>2 else ''
    require(flag in ('','--strict','--r4'),'flag')
    report = parity(folder) if flag=='--r4' else probe(folder)
    print(json.dumps(report,sort_keys=True,indent=2))
    if flag=='--strict':
        for f in (*CANDIDATE,INDEPENDENT):
            require(all(not lines for k,lines in report['scripts'][f].items()
                        if k not in ('managed_open','fullmatch')), 'AST '+f)
    if flag=='--strict' and any(report['unexpected'].values()):
        sys.exit(1)
