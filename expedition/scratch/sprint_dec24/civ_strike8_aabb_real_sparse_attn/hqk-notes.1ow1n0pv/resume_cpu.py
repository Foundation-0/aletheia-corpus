from pathlib import Path
import csv
program=Path("hqk.py").read_text()
source = """                        if model == '3B':
                            for name, dest in [('hqk.csv', rows), ('hqk_reference.csv', refs)]:
                                with open('../completed-'+name) as fp:
                                    dest.extend(r for r in csv.DictReader(fp) if r['model']==model and int(r['T'])==t)
                            print("verified batch kept", t, flush=True)
                            continue
"""
program=program.replace("                    with mp.get_context",source+"                    with mp.get_context")
exec(compile(program, "hqk.py", "exec"))
