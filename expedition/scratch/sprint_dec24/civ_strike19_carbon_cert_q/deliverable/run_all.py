"""Run offline release checks from any working directory."""
import ast
from concurrent.futures import ThreadPoolExecutor
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parent
FORBIDDEN={"math","cmath","numpy","decimal","random","statistics","time"}
BAD={"float","complex","round","__import__","exec","eval","compile"}
MODES=(("-I","-B"),("-I","-O","-B"),("-I","-B","-W","error"))


def require(ok,why):
    if not ok:
        raise RuntimeError(why)


def hygiene(path):
    tree=ast.parse(path.read_text(encoding="utf-8"),filename=str(path))
    for node in ast.walk(tree):
        where=f"{path.name} line {getattr(node,'lineno',0)}"
        require(not isinstance(node,ast.Assert),where+" bare assertion")
        if isinstance(node,ast.Constant):
            require(type(node.value).__name__ not in ("float","complex"),where+" inexact literal")
        if isinstance(node,(ast.Import,ast.ImportFrom)):
            names=[node.module or ""] if isinstance(node,ast.ImportFrom) else [a.name for a in node.names]
            for module in names:
                require(not FORBIDDEN.intersection(module.split(".")),where+" inexact import")
                if path.name=="verify_carbon_certs.py":
                    require(module in {"hashlib","json","os","sys","multiprocessing","fractions","functools"},
                            where+" independent imports")
            require(all(a.name not in BAD and a.name!="*" for a in node.names),where+" import")
        if isinstance(node,ast.Name):
            require(node.id not in BAD,where+" forbidden name")
        if isinstance(node,ast.Attribute):
            require(node.attr not in BAD,where+" forbidden attribute")


def sealed():
    files=[]
    for p in ROOT.rglob("*"):
        require(not p.is_symlink() and p.name!="__pycache__" and p.suffix!=".pyc","unclean path "+str(p))
        if p.is_dir():
            continue
        require(p.is_file(),"irregular file")
        if p!=ROOT/"SHA256SUMS":
            files.append(p)
    canonical="".join(hashlib.sha256(p.read_bytes()).hexdigest()+"  "+p.relative_to(ROOT).as_posix()+"\n" for p in sorted(files))
    require((ROOT/"SHA256SUMS").read_bytes()==canonical.encode(),"SHA256SUMS mismatch or incomplete coverage")
    return files


def execute(mode,path):
    return subprocess.run([sys.executable,*mode,str(path)],cwd=path.parent,stdout=subprocess.PIPE,
                          check=True).stdout


def regenerate():
    with tempfile.TemporaryDirectory(prefix="carbon-") as tmp:
        engine=Path(tmp)/"carbon_engine.py"
        shutil.copyfile(ROOT/engine.name,engine)
        execute(MODES[0],engine)
        def snapshot(folder):
            return {p.name:p.read_bytes() for p in (folder/"certs").iterdir()}
        generated=snapshot(engine.parent)
        require(len(generated)==5 and generated==snapshot(ROOT),"non-deterministic generation")
        return len(generated)


def main():
    files=sealed()
    sources=[p for p in files if p.suffix==".py"]
    for path in sources:
        hygiene(path)
    # Only the temporary copy writes files. Each interpreter computes its
    # own trajectories and faults. Read the reports in a fixed order.
    with ThreadPoolExecutor(max_workers=len(MODES)+1) as pool:
        generated=pool.submit(regenerate)
        reports=[pool.submit(execute,mode,ROOT/"mutation_tests.py") for mode in MODES]
        print("AST clean",len(sources),"regenerated",generated.result(),flush=True)
        reference=None
        for mode,report in zip(MODES,reports):
            out=report.result()
            require(out.count(b"ACCEPT ")==4 and b"survivors 0" in out,"incomplete audit")
            if reference is None:
                reference=out
                print(out.decode(),end="")
            require(out==reference,"interpreter output mismatch")
            print("PASS",*mode,flush=True)
    require(sealed()==files,"release tree changed")
    print("SHA256SUMS",len(files),"verified")


if __name__=="__main__":
    main()
