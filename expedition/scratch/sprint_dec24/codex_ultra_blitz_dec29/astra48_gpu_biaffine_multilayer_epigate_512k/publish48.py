"""Build the local release. Derivation uses only archived measurements."""
import sys,os
from pathlib import Path
os.chdir(Path(__file__).resolve().parent)
sys.path.insert(0,str(Path.cwd()))
from validation48 import *
if __name__=='__main__':
    import figure48,paper48
    print("Checking sealed inputs",flush=True)
    checks()
    print("Regenerating tables",flush=True)
    t=collect();validate_results(t)
    write_tables(t)
    if sys.argv[1:]==["--tables"]:sys.exit(0)
    if sys.argv[1:]==['--record']:
        import mutate_study48
        print("Running negative controls",flush=True)
        dump('MUTATIONS.json',mutate_study48.run())
    Path(figure48.NAME).write_text(figure48.render(t))
    Path('ASTRA48_GPU_REPORT.md').write_text(paper48.report(t))
    print('Built',len(t),'tables, figure and report')
