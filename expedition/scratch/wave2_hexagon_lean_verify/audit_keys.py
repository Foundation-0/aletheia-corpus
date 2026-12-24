#!/usr/bin/env python3
"""Extract key declaration types and check for non-auto-generated opaque decls."""

import json
import re
import sys

def parse_file(path):
    strings = []
    exprs = []
    declarations = []
    
    with open(path, 'r') as f:
        for line_num, line in enumerate(f, 1):
            line = line.strip()
            if not line:
                continue
            obj = json.loads(line)
            
            if 'meta' in obj:
                continue
            
            if 'in' in obj and 'str' in obj:
                idx = obj['in']
                s = obj['str']['str']
                pre = obj['str'].get('pre', 0)
                if pre > 0 and pre < len(strings) and strings[pre] is not None:
                    full = strings[pre] + s
                else:
                    full = s
                while len(strings) <= idx:
                    strings.append(None)
                strings[idx] = full
            
            elif 'ie' in obj:
                idx = obj['ie']
                while len(exprs) <= idx:
                    exprs.append(None)
                exprs[idx] = obj
            
            elif 'def' in obj or 'theorem' in obj or 'axiom' in obj:
                for key in ['def', 'theorem', 'axiom']:
                    if key in obj:
                        declarations.append((line_num, key, obj[key]))
    
    return strings, exprs, declarations

def get_str(strings, idx):
    if idx is None:
        return None
    if idx < len(strings) and strings[idx] is not None:
        return strings[idx]
    return f"<str#{idx}>"

def expr_to_string(exprs, strings, ie, depth=0, max_depth=6):
    """Try to render an expression as a readable string."""
    if ie is None or ie >= len(exprs) or exprs[ie] is None:
        return f"<ie#{ie}>"
    if depth > max_depth:
        return "..."
    e = exprs[ie]
    
    if 'sort' in e:
        return f"Sort({e['sort']})"
    if 'bvar' in e:
        return f"bvar{e['bvar']}"
    if 'const' in e:
        name_idx = e['const']['name']
        return get_str(strings, name_idx)
    if 'app' in e:
        fn = expr_to_string(exprs, strings, e['app']['fn'], depth+1, max_depth)
        arg = expr_to_string(exprs, strings, e['app']['arg'], depth+1, max_depth)
        return f"({fn} {arg})"
    if 'forallE' in e:
        fe = e['forallE']
        name = get_str(strings, fe.get('name'))
        typ = expr_to_string(exprs, strings, fe.get('type'), depth+1, max_depth)
        body = expr_to_string(exprs, strings, fe.get('body'), depth+1, max_depth)
        return f"∀ {name}: {typ}, {body}"
    if 'lam' in e:
        lam = e['lam']
        name = get_str(strings, lam.get('name'))
        typ = expr_to_string(exprs, strings, lam.get('type'), depth+1, max_depth)
        body = expr_to_string(exprs, strings, lam.get('body'), depth+1, max_depth)
        return f"λ {name}: {typ} => {body}"
    if 'letE' in e:
        le = e['letE']
        name = get_str(strings, le.get('name'))
        typ = expr_to_string(exprs, strings, le.get('type'), depth+1, max_depth)
        val = expr_to_string(exprs, strings, le.get('value'), depth+1, max_depth)
        body = expr_to_string(exprs, strings, le.get('body'), depth+1, max_depth)
        return f"let {name}: {typ} := {val}; {body}"
    if 'lit' in e:
        return str(e['lit'])
    if 'proj' in e:
        return f"(proj {e['proj']['idx']} {expr_to_string(exprs, strings, e['proj']['expr'], depth+1, max_depth)})"
    
    # Fallback: show keys
    keys = [k for k in e.keys() if k != 'ie']
    return f"<expr keys={keys}>"

def main():
    solve_path = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_lean_verify/verify_output/artifacts/solve.ndjson"
    statement_path = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_lean_verify/verify_output/artifacts/statement.ndjson"
    
    # Key names to look for (concatenated without dots in the export)
    key_patterns = [
        'Linkssearch', 'Linkssingle',
        'Expectedsearch', 'Expectedsingle',
        'elliptic_discrete_logarithm', 'ellipticdiscretelogarithm',
        'single_tape', 'singletape',
        'Specification', 'ECSolveSpecification',
        'SearchAt', 'searchAt',
        'Correct', 'correct',
        'Halts', 'halts',
        'CurveInput', 'curveInput',
    ]
    
    for path, label in [(statement_path, "statement"), (solve_path, "solve")]:
        print(f"\n{'='*80}\n{label}.ndjson — Key Declarations\n{'='*80}")
        strings, exprs, declarations = parse_file(path)
        print(f"  Total declarations: {len(declarations)}")
        
        # Find key declarations
        print(f"\n  --- Key declaration names matching patterns ---")
        for line_num, kind, d in declarations:
            name_idx = d.get('name')
            name = get_str(strings, name_idx)
            if name is None:
                continue
            for pat in key_patterns:
                if pat.lower() in name.lower():
                    hints = d.get('hints', '')
                    type_ie = d.get('type')
                    value_ie = d.get('value')
                    print(f"  [{kind}] {name}  (hints={hints}, line={line_num}, type_ie={type_ie}, value_ie={value_ie})")
                    break
        
        # Check for NON-auto-generated opaque declarations
        print(f"\n  --- Opaque decls that are NOT auto-generated (_autoParam/_auto_N) ---")
        non_auto_opaque = []
        for line_num, kind, d in declarations:
            hints = d.get('hints', '')
            if hints == 'opaque':
                name = get_str(strings, d.get('name'))
                # Check if it's auto-generated
                is_auto = bool(re.search(r'_autoParam$|_auto_\d+$', name or ''))
                if not is_auto:
                    non_auto_opaque.append((line_num, kind, name, d))
        
        if non_auto_opaque:
            print(f"  FOUND {len(non_auto_opaque)} non-auto-generated opaque declarations:")
            for line_num, kind, name, d in non_auto_opaque:
                print(f"    *** {name} *** (line {line_num}, kind={kind})")
                type_ie = d.get('type')
                print(f"      type: {expr_to_string(exprs, strings, type_ie)}")
        else:
            print(f"  None found — all opaque decls are auto-generated (_autoParam/_auto_N)")
        
        # Count by category
        total_opaque = sum(1 for _, _, d in declarations if d.get('hints') == 'opaque')
        auto_opaque = sum(1 for _, _, d in declarations 
                         if d.get('hints') == 'opaque' 
                         and re.search(r'_autoParam$|_auto_\d+$', get_str(strings, d.get('name')) or ''))
        print(f"\n  Opaque summary: total={total_opaque}, auto-generated={auto_opaque}, user-written={total_opaque - auto_opaque}")


if __name__ == '__main__':
    main()
