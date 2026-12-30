#!/usr/bin/env python3
"""Run local mathematical negative controls and strict-format regressions.

Only this test harness loads the two verification targets, from disposable
copies. No release implementation is used by the independent math checker.
"""
import ast
from contextlib import redirect_stdout
from fractions import Fraction as F
import gc
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import warnings

HERE = Path(__file__).absolute().parent
SOURCE = Path('[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/nc_sos_bell_blinded_r1')
FILES = {'primary':'verify_nc_sos_bell.py','secondary':'independent_recheck.py'}


def require(cond, detail):
    if not cond:
        raise RuntimeError(detail)


def encode(o):
    return (json.dumps(o,sort_keys=True,separators=(',',':'))+'\n').encode('ascii')


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def load(path):
    spec = importlib.util.spec_from_file_location(path.stem,path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def decimals(x):
    a,b = divmod(x.numerator*10**15//x.denominator,10**15)
    return f'{a}.{b:015d}'


def digest(d):
    d['claims']['reduced_digest'] = sha(encode(dict(
        id=d['id'],U=d['upper_bound'],mu=d['multipliers'],ideal=d['ideal_multipliers'],
        basis=d['basis'],gram=d['gram']['entries'])))


def fixtures(root, patch):
    shutil.copytree(SOURCE,root)
    for p in [root,*root.rglob('*')]:
        p.chmod(p.stat().st_mode | 0o200)
    if patch:
        subprocess.run(['patch','-s','-p1'],input=(HERE/'candidate_hardening.patch').read_bytes(),
                       check=True,cwd=root)
    return {name:load(root/fn) for name,fn in FILES.items()}


def cache_unchanged(mods):
    """Cache successes on exact byte keys only. Both main() drivers still run
    inventory, manifest and AST checks each time. No negative result is cached.
    """
    p,s = mods.values()
    primary,secondary = p.verify_certificate,s.recheck
    a,b = {},{}
    def vc(raw,expected_id=None):
        key = (raw,expected_id)
        if key not in a:
            a[key] = primary(raw,expected_id)
        return a[key]
    def rc(path,pinned):
        key = (path,Path(path).read_bytes(),pinned.get(Path(path).stem))
        if key not in b:
            b[key] = secondary(path,pinned)
        return b[key]
    p.verify_certificate,s.recheck = vc,rc


def inspect_result(out,code):
    require(code == (0 if out['ALL_PASS'] else 1),'exit/report disagreement')
    reasons = out.get('failures',out.get('rejected',[]))
    return dict(accepted=out['ALL_PASS'],manifest=out.get('manifest'),
                file_rejections=[x['reason'][:180] for x in reasons],input_error=out.get('input_error'))


def run(root,mods,uncached=False):
    observations = {}
    for name,m in mods.items():
        if uncached:
            proc = subprocess.run([sys.executable,'-I','-B','-W','error',FILES[name]],cwd=root,
                                  capture_output=True)
            require(not proc.stderr,(name,proc.stderr))
            out = inspect_result(json.loads(proc.stdout),proc.returncode)
        else:
            stream = io.StringIO()
            with redirect_stdout(stream):
                status = m.main([]) if name=='primary' else m.main()
            out = inspect_result(json.loads(stream.getvalue()),status)
        observations[name] = out
    return observations


def check_io(mods):
    info = {}
    for name,m in mods.items():
        nodes = list(ast.walk(ast.parse(Path(m.__file__).read_bytes())))
        opened = {n.lineno for n in nodes if isinstance(n,ast.Call) and
                  isinstance(n.func,ast.Name) and n.func.id=='open'}
        guarded = {i.context_expr.lineno for n in nodes if isinstance(n,ast.With) for i in n.items}
        require(not opened-guarded,'unmanaged open')
        info[name] = dict(context_managed_open_lines=sorted(opened),unmanaged=[])
    return info


def isolated_controls(root,mods):
    """Exercise the PSD helpers and the ideal guards behind fixed registries."""
    p,s = mods.values()
    out = {}
    for label,m,want in (
            ('interior_zero',[[1,1,0],[1,1,1],[0,1,1]],False),
            ('zero_ends',[[0,1],[1,0]],False),
            ('singular_valid',[[1,1,0],[1,1,0],[0,0,0]],True),
            ('asymmetric_direct',[[1,1],[0,1]],False)):
        a = [list(map(F,row)) for row in m]
        out[label] = dict(expected=want,primary=p.rational_psd(a)[0],secondary=s.psd_reverse(a)[0])
    z = F(0)
    for label,x,y,ok in [('gaussian_bad',2,-2,False),('gaussian_good',1,-1,True),
                         ('nonhermitian_direct',1,0,False)]:
        r = [[F(1),z],[z,F(1)]]
        im = [[z,F(x)],[F(y),z]]
        h = [list(zip(a,b)) for a,b in zip(r,im)]
        out[label] = dict(expected=ok,primary=p.hermitian_psd((r,im))[0],secondary=s.herm_psd_reverse(h))
    # A one-sided polynomial cannot be specified by this JSON format. Delete
    # the adjoint term from each evaluator in separate test-only source copies.
    path = next((root/'certificates').glob('A10*.json'))
    base = path.read_bytes()
    def test_one(m,primary,d):
        raw = encode(d)
        path.write_bytes(raw)
        try:
            if primary:
                m.verify_certificate(raw,d['id'])
            else:
                m.recheck(str(path),{d['id']:(sha(raw),d['upper_bound'],d['claims']['lower_bound'])})
        except (m.CertError if primary else m.Bad) as exc:
            return str(exc)
        finally:
            path.write_bytes(base)
        raise RuntimeError('accepted invalid ideal')
    guards = {}
    for name,fn in FILES.items():
        primary = name=='primary'
        src = (root/fn).read_text()
        erase = ('        for w, c in pmul(alg, cpoly, fdag).items():\n            padd(lhs, w, c)'
                 if primary else ' + cp * f.dag()')
        require(src.count(erase)==1,erase)
        altered = root/('one_sided_'+fn)
        altered.write_text(src.replace(erase,''))
        reason = test_one(load(altered),primary,json.loads(base))
        require('identity' in reason,reason)
        guards[name] = {'one_sided_evaluator':reason}
        for abuse in ('nonzero_target','scaled_projection','nonhermitian'):
            m = load(root/fn)
            d = json.loads(base)
            first = d['constraints'][0]
            if abuse=='nonzero_target':
                first['value'] = '1/2'
            elif abuse=='scaled_projection':
                first['poly'] = [[w,str(2*F(t))] for w,t in first['poly']]
            else:
                first['poly'] = [[['A0','A1'],'1']]
            # Simulate an incorrect newly registered constraint in both
            # the fixed definition and its JSON rendering. No file is trusted.
            if primary:
                prob = m.prob_hardy({})
                prob['constraints'][0] = (first['name'],m.poly_from_json(prob['alg'],first['poly']),F(first['value']))
                m.PROBLEMS['Hardy'] = lambda params:prob
            else:
                scen,b,cs = m.def_hardy({})
                cs[0] = (first['name'],m.poly_of(scen,first['poly']),F(first['value']))
                m.DEFS['Hardy'] = lambda params:(scen,b,cs)
            reason = test_one(m,primary,d)
            require('ideal' in reason,reason)
            guards[name][abuse] = reason
    return dict(psd=out,ideal_guards=guards)


def exercise(root,patched):
    mods = fixtures(root,patched)
    io_checks = check_io(mods)
    controls = isolated_controls(root,mods)
    cache_unchanged(mods)
    positive = run(root,mods)
    require(all(t['accepted'] for t in positive.values()),positive)
    results = {}
    folder = root/'certificates'
    paths = {p.name[:3]:p for p in folder.iterdir()}
    manifest = root/'MANIFEST.json'
    original = manifest.read_bytes()

    def case(label,k='A01',mut=None,byte=None,man=None,wire=None,repin=True,via_cli=False):
        p = paths[k]
        clean = p.read_bytes()
        book = json.loads(original)
        row = next(e for e in book['certificates'] if e['file']==p.name)
        obj = json.loads(clean)
        if mut:
            mut(obj)
        raw = encode(obj)
        if byte:
            raw = byte(raw)
        if repin:
            row.update(sha256=sha(raw),upper_bound=obj['upper_bound'],lower_bound=obj['claims']['lower_bound'])
        if man:
            man(book['certificates'])
        serialized = encode(book)
        if wire:
            serialized = wire(serialized)
        require(raw!=clean or serialized!=original,label)
        try:
            p.write_bytes(raw)
            manifest.write_bytes(serialized)
            obs = run(root,mods)
            if via_cli:
                require(obs==run(root,mods,True),'uncached mismatch '+label)
            results[label] = dict(certificate=k,refresh_hash=repin,cli_confirmation=via_cli,**obs)
        finally:
            manifest.write_bytes(original)
            p.write_bytes(clean)

    case('hardy_scaled','A10',lambda d:d['constraints'][0]['poly'][0].__setitem__(1,'2'))
    case('hardy_nonzero','A10',lambda d:d['constraints'][0].update(value='1/2'))
    case('hardy_f_perturbed','A10',lambda d:d['ideal_multipliers'][0][2].__setitem__(1,'1'))
    case('hardy_extra_right_field','A10',lambda d:d.update(right_ideal_multipliers=[]))
    case('extra_ideal_ignored','A10',lambda d:d['ideal_multipliers'].append([[[],'1']]))
    case('extra_mu_ignored','A10',lambda d:d['multipliers'].append('1'))
    case('unused_ideal_unknown_letter','A10',lambda d:d['ideal_multipliers'][0].extend(
        [[['GHOST'],'1'],[['GHOST'],'-1']]))
    for k in ('C01','C02','C03'):
        def eve(d):
            m = d['realization']['operators']['E']
            n = d['realization']['dim']
            for part in ('re','im'):
                m[part] = [['0']*n for _ in range(n)]
            m['re'][0][0] = '1'
        case(k+'_noncommuting_projector',k,eve)
        case(k+'_normalization',k,lambda d:d['objective'][0].__setitem__(1,'1'))
        case(k+'_guess_sign',k,lambda d:d['objective'][-1].__setitem__(1,'-1'))
        case(k+'_chsh_sign',k,lambda d:d['constraints'][0]['poly'][-1].__setitem__(1,'1'))
        case(k+'_ideal_chsh',k,lambda d:d.update(ideal_multipliers=[[[[],'1']]]))
        case(k+'_mu_sign',k,lambda d:d.update(multipliers=[str(-F(d['multipliers'][0]))]))
    def indefinite(d):
        m = d['realization']['rho']
        m['re'] = [['1/4' if i==j else '0' for j in range(4)] for i in range(4)]
        m['im'] = [['0']*4 for _ in range(4)]
        m['im'][0][1],m['im'][1][0] = '1/3','-1/3'
    case('rho_positive_diagonal_indefinite',mut=indefinite)
    def schur(d):
        g = d['gram']['entries']
        a = g.pop(0)
        b = next(item for item in g if item[:2]==[1,1])
        b[2] = str(F(b[2])+F(a[2]))
        d['claims']['gram_nonzeros'] -= 1
        digest(d)
    case('gram_zero_pivot_nonzero_row','A02',schur)
    def wrong_level(d):
        # Q_00 is strictly positive and isolated, (A0 A1)^* A0 A1 = 1.
        # This is a genuine SOS but its word list is not level one.
        d['basis'][0] = ['A0','A1']
        digest(d)
    case('false_level_active_word',mut=wrong_level,via_cli=True)
    def weaker(d):
        eps = F(1,10**16)
        u = F(d['upper_bound'])+eps
        gap = u-F(d['claims']['lower_bound'])
        d.update(upper_bound=str(u))
        d['claims'].update(upper_bound=str(u),gap=str(gap),gap_decimal=decimals(gap),
                           upper_bound_decimal=decimals(u))
        g = d['gram']['entries'][0]
        g[2] = str(F(g[2])+eps)
        digest(d)
    case('valid_weaker_rebound',mut=weaker,via_cli=True)
    def transplant(d):
        cid = d['id']
        d.update(json.loads(paths['C02'].read_bytes()))
        d.update(id=cid)
        digest(d)
    case('different_s_same_id','C01',transplant,via_cli=True)
    case('forged_reference',mut=lambda d:(d.update(reference=None),d['claims'].update(reference_check=None)))
    def renamed(d):
        d['reference']['label'] = '1'
        d['claims']['reference_check'] = 'L <= 1 <= U <= 1 + 1/10000000000'
    case('false_analytic_label',mut=renamed)
    case('claim_decimal',mut=lambda d:d['claims'].update(lower_bound_decimal='0'))
    case('upgrade_tag',mut=lambda d:d.update(novelty='N2_provisional'))
    case('edited_notes_rebound',mut=lambda d:d.update(notes='changed'))
    case('edited_notes_unbound',mut=lambda d:d.update(notes='changed'),repin=False)
    case('extra_column',mut=lambda d:d['realization']['rho']['im'][0].append('99'))
    case('unknown_field',mut=lambda d:d.update(excess=True))
    case('wrong_schema',mut=lambda d:d.update(schema='unrelated'))
    case('mislabel_family',mut=lambda d:d.update(family='C'))
    case('mislabel_level',mut=lambda d:d.update(npa_level='3'))
    case('missing_constraint_name','A10',lambda d:d['constraints'][0].pop('name'))
    case('claim_bad_gap',mut=lambda d:d['claims'].update(gap='0'))
    case('claim_bad_digest',mut=lambda d:d['claims'].update(reduced_digest='f'*64))
    case('bool_count',mut=lambda d:d['claims'].update(gram_nonzeros=True))
    case('bool_index',mut=lambda d:d['gram']['entries'][0].__setitem__(0,False))
    case('bool_dimension','A06',lambda d:d['realization'].update(dim=True))
    case('bool_rank','A06',lambda d:d['claims'].update(gram_rank=True))
    case('duplicate_poly',mut=lambda d:d['objective'].extend([[['A0'],'1'],[['A0'],'-1']]))
    case('reordered_gram',mut=lambda d:d['gram']['entries'].reverse())
    case('noncanonical_word',mut=lambda d:d['basis'].__setitem__(0,['A0','A0']))
    case('surrogate_value',mut=lambda d:d.update(notes=chr(0xd800)))
    case('surrogate_key',mut=lambda d:d.update({chr(0xdfff):'x'}))
    case('newline_rational',mut=lambda d:d['gram']['entries'][0].__setitem__(2,'-0\n'))
    case('negative_zero',mut=lambda d:d['realization']['rho']['im'][0].__setitem__(0,'-0'))
    case('extra_lf',byte=lambda r:r+b'\n')
    case('missing_lf',byte=lambda r:r[:-1])
    case('crlf',byte=lambda r:r[:-1]+b'\r\n')
    case('duplicate_key',byte=lambda r:b'{"id":"x",'+r[1:])
    case('nested_duplicate',byte=lambda r:r.replace(b'"dim":4',b'"dim":4,"dim":4',1))
    case('noncanonical_escape',byte=lambda r:r.replace(b'A01_CHSH',b'A01_\\u0043HSH',1))
    for val in (b'1e0',b'NaN',b'Infinity'):
        case('number_'+val.decode(),byte=lambda raw:raw.replace(b'"dim":4',b'"dim":'+val,1))
    case('manifest_order',man=lambda a:a.reverse())
    case('manifest_wrong_level',man=lambda a:a[0].update(npa_level='3'))
    case('manifest_wrong_family',man=lambda a:a[0].update(family=False))
    case('manifest_extra_key',man=lambda a:a[0].update(extra='x'))
    case('manifest_wrong_U',man=lambda a:a[0].update(upper_bound='0'))
    case('manifest_sha_bool',man=lambda a:a[0].update(sha256=True))
    case('manifest_duplicate',wire=lambda r:b'{"schema":"x",'+r[1:])
    case('manifest_surrogate',man=lambda a:a[0].update(family=chr(0xd800)))
    case('manifest_trailing_lf',wire=lambda r:r+b'\n')
    extra = folder/'unexpected.txt'
    extra.write_bytes(b'unexpected')
    results['unexpected_non_json'] = run(root,mods)
    extra.unlink()
    for label,p in (('symlink_input',paths['A01']),('symlink_manifest',manifest)):
        local = root/'local-copy'
        p.rename(local)
        p.symlink_to(local)
        results[label] = run(root,mods)
        p.unlink()
        local.rename(p)
    # Non-regular input should be a structured failure, not a traceback.
    for label,p in (('directory_as_file',paths['A01']),('missing_directory',folder)):
        local = root/'parked'
        p.rename(local)
        if label=='directory_as_file':
            p.mkdir()
        results[label] = {}
        try:
            for name,m in mods.items():
                try:
                    with redirect_stdout(io.StringIO()) as stream:
                        status = m.main([]) if name=='primary' else m.main()
                    observation = inspect_result(json.loads(stream.getvalue()),status)
                except OSError as exc:
                    observation = {'accepted':False,'uncaught_exception':type(exc).__name__}
                results[label][name] = observation
        finally:
            if p.is_dir():
                p.rmdir()
            local.rename(p)
    exceptions = {name:[k for k,row in results.items() if 'uncaught_exception' in row[name]] for name in FILES}
    accepted = {name:[k for k,row in results.items() if row[name]['accepted']] for name in FILES}
    return dict(controls=controls,uncaught=exceptions,unmodified=positive,io=io_checks,attacks=results,
                counts={name:len(x) for name,x in accepted.items()},accepted=accepted,total=len(results))


def main():
    os.environ.update(CUDA_VISIBLE_DEVICES='',PYTHONDONTWRITEBYTECODE='1',LC_ALL='C')
    report = {'patch_sha256':sha((HERE/'candidate_hardening.patch').read_bytes())}
    with warnings.catch_warnings(record=True) as logs:
        warnings.simplefilter('always',ResourceWarning)
        with tempfile.TemporaryDirectory(dir=HERE) as tmp:
            for name in ('original','patched'):
                report[name] = exercise(Path(tmp)/name,name=='patched')
                gc.collect()
    report['resource_warnings'] = [str(t.message) for t in logs if issubclass(t.category,ResourceWarning)]
    report['patched_pass'] = (not any(report['patched']['counts'].values())
                              and not any(report['patched']['uncaught'].values())
                              and not report['resource_warnings'] and all(
                                  item[n]==item['expected'] for n in FILES
                                  for item in report['patched']['controls']['psd'].values()))
    # OSError text contains temporary names. Keep the report reproducible.
    print(json.dumps(report,sort_keys=True,indent=2).replace(str(tmp),'<audit-temp>'))
    return 0 if report['patched_pass'] else 1


if __name__=='__main__':
    sys.exit(main())
