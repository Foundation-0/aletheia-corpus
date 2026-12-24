#!/usr/bin/env python3
"""Extract Links.search, Links.single, elliptic_discrete_logarithm, single_tape types."""

import json
import re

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

def main():
    solve_path = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_lean_verify/verify_output/artifacts/solve.ndjson"
    statement_path = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_lean_verify/verify_output/artifacts/statement.ndjson"
    
    # Search for Links, elliptic_discrete_logarithm, single_tape
    targets = ['Links', 'elliptic', 'discrete', 'logarithm', 'singletape', 'single_tape']
    
    for path, label in [(statement_path, "statement"), (solve_path, "solve")]:
        print(f"\n{'='*80}\n{label}.ndjson — Searching for Links/elliptic/single_tape\n{'='*80}")
        strings, exprs, declarations = parse_file(path)
        
        for line_num, kind, d in declarations:
            name = get_str(strings, d.get('name'))
            if name is None:
                continue
            name_lower = name.lower()
            if ('links' in name_lower or 'elliptic' in name_lower or 
                'singletape' in name_lower or 'single_tape' in name_lower or
                'discretelog' in name_lower):
                hints = d.get('hints', '')
                print(f"  [{kind}] {name}")
                print(f"      line={line_num}, hints={hints}, type_ie={d.get('type')}, value_ie={d.get('value')}")
        
        # Also dump ALL declaration names that contain 'Link' or start with 'ECSolveLinks'
        print(f"\n  --- All decls containing 'Link' ---")
        for line_num, kind, d in declarations:
            name = get_str(strings, d.get('name'))
            if name and 'link' in name.lower():
                print(f"    {name}")


if __name__ == '__main__':
    main()
