#!/usr/bin/env python3
"""Extract declarations with the 'opaque' JSON key (separate from def with hints:opaque)."""

import json
import re

def parse_file(path):
    strings = []
    exprs = []
    opaque_decls = []  # declarations with 'opaque' key
    all_decls = []     # all declarations
    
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
            
            # Check for 'opaque' kind declaration (separate from def with hints:opaque)
            if 'opaque' in obj:
                opaque_decls.append((line_num, obj['opaque']))
            
            for key in ['def', 'theorem', 'axiom', 'opaque']:
                if key in obj:
                    all_decls.append((line_num, key, obj[key]))
    
    return strings, exprs, opaque_decls, all_decls

def get_str(strings, idx):
    if idx is None:
        return None
    if idx < len(strings) and strings[idx] is not None:
        return strings[idx]
    return f"<str#{idx}>"

def main():
    solve_path = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_lean_verify/verify_output/artifacts/solve.ndjson"
    statement_path = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_lean_verify/verify_output/artifacts/statement.ndjson"
    
    for path, label in [(statement_path, "statement"), (solve_path, "solve")]:
        print(f"\n{'='*80}\n{label}.ndjson — 'opaque'-kind declarations\n{'='*80}")
        strings, exprs, opaque_decls, all_decls = parse_file(path)
        
        # Count by kind
        kind_counts = {}
        for _, kind, _ in all_decls:
            kind_counts[kind] = kind_counts.get(kind, 0) + 1
        print(f"  Declaration kinds: {kind_counts}")
        print(f"  Total declarations: {len(all_decls)}")
        print(f"  'opaque'-kind declarations: {len(opaque_decls)}")
        
        print(f"\n  All {len(opaque_decls)} 'opaque'-kind declaration names:")
        project_prefixes = ['ECSolve', 'DLog', 'Expected', 'Links', 'Weierstrass', 'Primary', 'Turing']
        project_opaque = []
        for i, (line_num, d) in enumerate(opaque_decls, 1):
            name = get_str(strings, d.get('name'))
            is_project = any(name and (name.startswith(p) or p in name) for p in project_prefixes)
            marker = " *** PROJECT ***" if is_project else ""
            if is_project:
                project_opaque.append((name, line_num, d))
            print(f"    {i:3d}. {name}{marker}  (line {line_num}, type_ie={d.get('type')}, value_ie={d.get('value')})")
        
        print(f"\n  Project-namespace 'opaque'-kind: {len(project_opaque)}")
        for name, line_num, d in project_opaque:
            print(f"    *** {name} *** (line {line_num})")


if __name__ == '__main__':
    main()
