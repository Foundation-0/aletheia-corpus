#!/usr/bin/env python3
"""Forensic audit of opaque declarations in lean4export ndjson files."""

import json
import sys
from collections import defaultdict

def parse_file(path):
    """Parse ndjson into interned tables."""
    strings = []
    exprs = []
    declarations = []  # (line_num, def_obj)
    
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
            
            elif 'def' in obj:
                declarations.append((line_num, obj['def']))
    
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
    
    all_opaque = {}
    
    for path, label in [(solve_path, "solve"), (statement_path, "statement")]:
        print(f"\n{'='*80}\nParsing {label}.ndjson...\n{'='*80}")
        strings, exprs, declarations = parse_file(path)
        print(f"  Strings: {len(strings)}, Exprs: {len(exprs)}, Declarations: {len(declarations)}")
        
        opaque_decls = []
        for line_num, d in declarations:
            hints = d.get('hints', '')
            if hints == 'opaque':
                name_idx = d.get('name')
                name = get_str(strings, name_idx)
                type_ie = d.get('type')
                value_ie = d.get('value')
                opaque_decls.append({
                    'line': line_num,
                    'name_idx': name_idx,
                    'name': name,
                    'type_ie': type_ie,
                    'value_ie': value_ie,
                })
        
        print(f"  Opaque declarations found: {len(opaque_decls)}")
        all_opaque[label] = (strings, exprs, opaque_decls)
        
        # Print all opaque names
        print(f"\n  All {len(opaque_decls)} opaque declaration names:")
        for i, od in enumerate(opaque_decls, 1):
            print(f"    {i:3d}. {od['name']}  (line {od['line']}, type_ie={od['type_ie']}, value_ie={od['value_ie']})")
        
    # Categorize
    print(f"\n{'='*80}\nCATEGORIZATION\n{'='*80}")
    
    for label, (strings, exprs, opaque_decls) in all_opaque.items():
        print(f"\n--- {label}.ndjson ---")
        project_prefixes = ['ECSolve', 'DLog', 'Expected', 'Links', 'WeierstrassCurve', 'Primary', 'Turing']
        std_prefixes = ['Init', 'Std', 'Mathlib', 'Lean', 'Core', 'Prelude', 'Battery', 'Tactic']
        
        project_opaque = []
        std_opaque = []
        other_opaque = []
        
        for od in opaque_decls:
            name = od['name']
            is_project = any(name.startswith(p + '.') or name == p for p in project_prefixes)
            is_std = any(name.startswith(p + '.') or name == p for p in std_prefixes)
            
            if is_project:
                project_opaque.append(od)
            elif is_std:
                std_opaque.append(od)
            else:
                other_opaque.append(od)
        
        print(f"  Project-namespace opaque: {len(project_opaque)}")
        for od in project_opaque:
            print(f"    *** {od['name']} ***")
        
        print(f"  Std/Mathlib/Init opaque: {len(std_opaque)}")
        print(f"  Other/unknown opaque: {len(other_opaque)}")
        for od in other_opaque[:20]:
            print(f"    ? {od['name']}")
        if len(other_opaque) > 20:
            print(f"    ... and {len(other_opaque) - 20} more")


if __name__ == '__main__':
    main()
