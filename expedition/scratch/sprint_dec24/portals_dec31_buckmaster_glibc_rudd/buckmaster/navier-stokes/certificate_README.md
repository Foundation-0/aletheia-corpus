# nsorbit

## Words used here

- stage: one named step of the run; the stages and their order are listed below.
- unit: a piece of a stage, run by one worker process, on one card, on all the cards given, or on the host alone, as the stage says.
- driver: the process started by 'python -B -m nsorbit run'; it starts the workers, one per unit, and the merges.
- arrays: the files that units and merges write besides their .json records (mostly .npz). A release deletes every file of a folder but the .json files, DONE, COMPLETE, RELEASED and the files FAILED.
- DONE: the file in a finished unit's folder that lists its files, by their paths inside the folder, with their sha256 sums.
- merge: the step that closes a stage once all its units are done; the stage is then complete, and its folder holds COMPLETE, the list of the files at the top of the stage folder with their sums; the files of each unit are listed in the unit's DONE.
- plan: units.json in a stage's folder: its units, and the cards and the options of the last driver that prepared the stage.
- RELEASED: the mark that a release writes into a folder whose arrays it deletes; it holds the sum of the folder's DONE (of COMPLETE, for a stage) and the number of files summed before the release. The driver counts a folder as released only if its mark holds the sum of the DONE or COMPLETE now in place, the number of files summed, and either the word that the files were summed afresh or the sum of the unit's audit.json (an empty mark, or any other, counts as none), and then goes by the mark, not by what the folder holds, so a folder can hold the mark beside its arrays.
- cell, block: a cell is named by three numbers (level, i, j). The blocks are numbered from 0; each cell has a last block and is active in every block from 0 up to it, so a cell lies in many blocks.
- leaves unit, tree part, tier, top: each unit of the stage leaves covers a range of blocks, listed in DATA/count/leaf_ranges.json, and of them all the active cells or, where the list names cells, those alone (every active cell of a block lies in exactly one unit that holds the block); the unit numbered I whose range runs from block F to block L is named rI_F_L, each number written with at least two digits. A block that lies in the range of one unit only gets its tree from that unit alone. A block that lies in the ranges of several units is shared: each of them makes a tree part of it (a unit of tree_parts, named lB_pJ for block B, written with at least two digits, and the J-th of its units, counted from 0 in the order of their numbers), and the block's tree, a top, is made from all its parts and leaves. Units linked by shared blocks, directly or through other units, form a tier (a word of this page; the package uses it for something else).
- leaf worker: a process of the stage leaves; two share each card by default (--leaf-workers N).
- ports, holds: files of DATA/count. Of ports there are several numbered folders, each with one file for every cell that has ports; of holds there is one file for every cell that has holds.
- data_hash: the first stage; it has one unit for each WORK in which a run began, named with --data-hash-name (letters and digits), which reads and sums every file of DATA afresh against the list of sums (see The run).
- starts: the folder WORK/starts, in which the driver and the workers note every start of a unit or a merge, and every test that failed in it.
- audit: the program folder_audit.py in the folder AUDIT that accompanies the package; it checks a finished WORK from outside the package, which it imports, running the package's own functions for the stage codes and the units (see the last section).

## What the program needs

- Python 3.13 with numpy, scipy, torch (with CUDA), triton and python-flint; a CUDA toolkit whose nvcc compiles for the cards' compute capability, with nvcc and nvidia-smi on the path; a Linux host on which numpy's long double is the 80-bit extended format (every unit and the stage arithmetic test this). The workers of most stages run with PYTHONNOUSERSITE=1, so these packages must be found without the user's own site folder (packages installed with pip install --user are not found).
- Cards: CUDA GPUs with about 80 GB of memory each and error-correcting memory enabled, with int8 tensor-core matrix products with 32-bit sums, the bulk tensor-copy unit that Triton's tensor descriptors use, and at least about 192 KB of shared memory for each thread block: the package's Triton kernels use all three. A card without them may stop at the build or at the first launch of a kernel; whether the package runs on such a card is not known. Every unit tests the arithmetic and the memory of its own cards, each merge the host's arithmetic, and the stage arithmetic those of each card it is given; the listing of a stage's units tests none. A card that reports an uncorrected memory error stops the run with FAIL, as a stop of the machine (see Resume): the unit may be started again. Any list of at least one card runs; the command below uses 8.
- Host memory: the stage leaves needs the most, about 180 GB or more for each card in --cards; plan at least 1.6 TB for 8 cards, which is not known to be enough (see below). A tree part needs up to about 120 GB of host memory and about 75 GB on its card. The stage selftest needs about 800 GB of host memory available. A unit of the stage adjoint needs about 50 GB; that figure is of one unit. A leaves unit on 8 cards can need more than 1.5 TB of host memory at once: with 1.6 TB, a unit may have to run on fewer cards.
- Disk: the data about 1.4 TB. All leaves together are about 65 TB and the tree parts about 10 TB; with the arrays kept, one machine needs about 80 TB for WORK (estimates). A leaves unit can hold several TB of arrays; a finished WORK whose leaves units alone are released is about 12 TB. On one machine the arrays of leaves stay until the stage selftest is complete, also without NSORBIT_KEEP_ARRAYS=1, so with the single command the arrays' release does not lower the peak. Without its arrays a finished WORK is about 0.2 TB. WORK lies on one file system: the stage trees makes hard links to files of tree_parts.
- Cores: --cpus (default: all cores) is the number of host workers; the stages that use no card run up to that many units at once, and the pool of leaf workers is capped at it, but holds at least one worker for each card: with --cpus below the number of cards there is one leaf worker for each card.
- Time: about 35 to 40 hours on one machine with 8 cards (an estimate); the stage leaves takes most of it. The stages adjoint and norms run one unit at a time (the next begins while the one before lists its files). A leaves unit takes about 35 to 80 minutes; a unit of adjoint about 20 minutes. Where every stage that does not depend on leaves is complete, the single command takes about two and a half hours from the merges of leaves, tree_parts and trees to its verdict, of which assembly and selftest about an hour each.

## What DATA holds

DATA/orbit (the parameters and the fields, each in fields/<name>/) and DATA/count (the cells, the cell models, the deviations and budgets, the weights, the holds and the ports, the plane credits, the elimination orders, the leaf ranges and the parameters of the box, count/final_parameters.json, among other files); and SHA256SUMS, the list of the sums of all its other files, which lies inside DATA (the option --data-list PATH of run names a list elsewhere; this README does not use it).

## Paths

DATA, WORK, PACKAGE and AUDIT are absolute paths. DATA is the data folder. WORK is a new, empty folder. PACKAGE is the folder that holds nsorbit/ and this README. AUDIT is the folder that accompanies the package and holds folder_audit.py, its tests folder_audit_plants.py, and LIMITS.md. nsorbit has no __init__.py at its top, nor do twelve of its subfolders, so no other package named nsorbit may be on the import path. PACKAGE is unpacked into a new empty folder: compiled Python files left there by another version can run in place of the sources of the same name (AUDIT/LIMITS.md says more).

This README is part of the package: its sum enters the sum of the package, which the record of every unit carries. A package with another README is another package.

The package runs from its source files only. The driver is started with python -B, as in every command below (or with PYTHONDONTWRITEBYTECODE=1 in its environment), and it passes PYTHONDONTWRITEBYTECODE=1 to its workers; every worker, however it was started, stops with an error before it runs where PACKAGE/nsorbit holds a compiled Python file (a folder __pycache__, or a file .pyc or .pyo), which a driver started without -B writes there as it imports, where its own process may write such files or PYTHONPYCACHEPREFIX is set, or where a variable whose name begins with NVCC_ is set (such variables would change the libraries that nvcc builds; the driver does not remove them). After a refusal for compiled files, PACKAGE is unpacked again from the same archive into a new empty folder and left unchanged; the sum of the package stays the same.

## First step, on every machine: check the data

Before any run, and again after it, on every machine that holds a copy of DATA:

    cd DATA && sha256sum -c --quiet SHA256SUMS

The check must print nothing and exit 0. The stage data_hash makes the same test, and that no file of DATA is left out of the list, at the start of every WORK (see The run); after the run, only this check tests DATA again. Besides data_hash, the program tests that the folder of the fields holds exactly the fields it expects, that the folders of ports are numbered as the options of the blocks say, and, in the stage side_conditions, that a list of named files of DATA/orbit and DATA/count is there; beyond that it reads the files that its stages open. The check by hand does not see files in DATA that are not in the list. Each opening of DATA lists the folders of ports once, when it is first asked which cells have ports, and the folder of holds once, when it first reads holds: the folders of ports must hold 75,799 visible entries in all (names that do not begin with a dot), and the folder of holds 1,334 files whose names end in .npz, the numbers of the data this package is made for; another number fails the run. A cell whose file is not in these listings is taken as a cell that has no ports, or no holds. A listed file of ports that cannot be opened later (by an error of the disk at that moment, for example) stops the run with an error where a stage reads it. A listed file of holds is read where a stage reads holds, and one that cannot be opened then stops the run with an error; the unit columns of the stage holds computes the columns of every cell anew and compares them with the stored file, so a cell that has columns and no file stops the run there. A folder of ports that the run's user may list but not search stops the run with the FAIL 'a file of ports is named after its cell', and one that the user may not list stops it with an error, wherever the ports are listed; the stage data_checks lists every folder of ports, and tests that every matrix in the files of ports is finite. A file that is found and then cannot be read stops the run with an error. So DATA must lie on a local, healthy disk, checked before and after the run.

## The run

On one machine, with 8 cards:

    mkdir WORK
    cd WORK && NSORBIT_KEEP_ARRAYS=1 PYTHONPATH=PACKAGE python -B -m nsorbit run DATA WORK --cards 0,1,2,3,4,5,6,7 --data-hash-name NAME

mkdir fails if WORK is there already: WORK is to be new. PYTHONPATH is there so that the package imports. The current folder stands first on the import path, so a folder named nsorbit there would be imported instead, or, if it is a plain folder, joined to the package; PYTHONSAFEPATH=1 before python, or a start from a new empty folder, keeps it off. NSORBIT_KEEP_ARRAYS=1 keeps every stage's arrays, so that the audit can compare every file; without it the driver deletes a stage's arrays once every stage that reads it is complete, and the audit then gives no plain PASS. The driver sets its workers' environment itself: it removes the variables whose names begin with NVIDIA_TF32, CUBLAS_FIXEDPOINT, CUBLASLT_EMUL, TORCH_ALLOW_TF32 or CUBLAS_EMUL, sets one thread per worker for the numerical libraries, the memory allocator of torch, CUDA_DEVICE_ORDER=PCI_BUS_ID, PYTHONDONTWRITEBYTECODE=1, the caches of Triton and of CUDA under WORK/build, for the stages with the environment "count" also NVIDIA_TF32_OVERRIDE=0 and PYTHONNOUSERSITE=1, for the stages marked deterministic CUBLAS_WORKSPACE_CONFIG=:4096:8, and, for the stages that use all cards, communication over the loopback interface only; and it gives each unit its cards through CUDA_VISIBLE_DEVICES. Every unit tests that its cards are the ones it was given, with error-correcting memory enabled and no uncorrected error; under the card-sharing service (CUDA_MPS_PIPE_DIRECTORY set) it tests only that its cards are among the machine's, not which card is which. --cards is a list of device numbers separated by commas (a range such as 0-7 is not read as one); without it the driver takes 0,1,2,3,4,5,6,7.

NAME is a name of letters and digits for the unit of the stage data_hash that belongs to this WORK; every run, and every command below that runs a stage, gives it, and a run without it stops with an error. That unit, made first, reads every file of DATA and the list of sums DATA/SHA256SUMS, sums each file afresh, without the driver's table of sums, and fails the run if a listed file is missing or has another sum, if a file of DATA (hidden files, and files in folders reached through symbolic links, included) is not in the list, if a folder is reached twice, or if a line of the list is not of the form '<64 hex digits>  <path inside DATA>'; it also fails if WORK/build holds anything when it starts, or WORK/data_digests anything, unless only earlier starts of this unit ran in this WORK (what the table then holds is not looked at). Every stage after it refuses to start until that unit is done. The unit fills WORK/data_digests itself with the sums it took, so a WORK holds one such unit made in it; the units of other WORKs come in by copies (see On several machines). A run that merges data_hash closes the stage: on several machines, only the driver of GATHER's last step merges it. Every unit of every stage after it names this WORK's unit of data_hash in its record, and the stage final asks it; the merge of data_hash, made by the run's last driver, asks that all its units, one for each WORK that was gathered into this one, read the same list and the same data.

When every stage is complete the run prints 'data read, sha256: <digest> (<n> files)', and then PASS as its last line, and exits 0; the digest is that of the data files read by the stages before final. When a test fails while a unit runs or a stage is merged it prints FAIL with that test and exits 1; where several units of a stage have failed, the test it prints is the one on the last line of the stage's file FAILED. When the stage is started again, the driver renames that file FAILED.1 (or the next free number) and keeps it, and the failed test stays in the unit's notes in WORK/starts, which every later record of the unit carries. The notes tell three kinds of stop apart: a test of the machine (the unit's own tests of its arithmetic, cards and memory, the tests whose messages driver/worker.py lists in MACHINE_MESSAGES, among them a worker process that ended, a kernel launch, the memory of the host or of a card, a part or a file that is missing or not complete, and a unit whose arrays are not kept, and a block of leaves whose failing cells name only such reasons), a fault found by the checksums of the cards' arithmetic (on addends, stored forms and their complements) or by ranks that hold different exponents of a front or signs of its diagonal block, and any other failed test. A unit whose notes hold a failed test of the last kind refuses to start again, and the stage final fails the run on its record; so after such a FAIL a new WORK is needed. Two exceptions: the units of final, clauses and side_conditions, which judge the others, may start again after a failed test, whose note the merge of side_conditions lists and nothing refuses; and the unit of data_hash, started again after an error, a kill or a stop of the machine, accepts the table of sums that its own earlier start left (a failed test of data_hash refuses like any other). Final lists the other stops, faults of the checksums as often as they came, and the failed tests of merges. A unit stopped by an error, a kill or a lack of memory outside a test leaves no such note. An error stops the run with exit 1 and no verdict; so does a test that fails before, while a stage's process opens DATA or lists the units of the stage. The words of an error in a unit or a merge are in WORK/messages/<stage>/<unit>.txt and WORK/messages/<stage>.merge.txt, and what its worker printed, written afresh at each start, in the file .out beside each; an error of the driver itself is printed on the terminal. A wrong command line prints a usage line and exits 2, except a value of --units that is not two numbers joined by ':', which stops with a traceback and exit 1. Numbers of --units beyond the stage's units are not refused: with --stage nothing runs and the exit is 0, and with --stream-leaves the run stops with a traceback.

A PASS from a WORK that was not new proves nothing by itself: stages marked COMPLETE in WORK are skipped, unchecked. The audit checks such a folder.

The section "On several machines, step by step" below sets out, command by command, how to make a whole run on several machines: every machine makes its own unit of data_hash; one machine makes the stages that read no leaves; the unit machines receive the eight stages that leaves reads and make the leaves units, each with its tree parts, audit each unit, and release it in a view while its arrays stay where they were made; one gathering machine receives everything, makes the tops, and, with the single command, merges data_hash, leaves, tree_parts and trees, makes the remaining stages and gives the verdict.

## Stage by stage, and on several machines

The stages, in the order the run takes them: data_hash, arithmetic, format, data_checks, cell_suprema, bounds_second_model, weights, holds, cell_models, input_checks, plane_patches, leaves, tree_parts, trees, global_leaf, exterior, assembly, count, selftest, conformity, geometries, front_check, free_count, mode_rule, underflow, defect, second_model, defect_projected, reader_check, adjoint, norms, ranges, final, clauses, side_conditions.

In every command below NSORBIT_KEEP_ARRAYS=1 may be left out only where arrays are not to be kept.

    cd WORK && NSORBIT_KEEP_ARRAYS=1 PYTHONPATH=PACKAGE python -B -m nsorbit units DATA WORK STAGE --cards 0,1,2,3,4,5,6,7
    cd WORK && NSORBIT_KEEP_ARRAYS=1 PYTHONPATH=PACKAGE python -B -m nsorbit run DATA WORK --cards 0,1,2,3,4,5,6,7 --data-hash-name NAME --stage STAGE
    cd WORK && NSORBIT_KEEP_ARRAYS=1 PYTHONPATH=PACKAGE python -B -m nsorbit run DATA WORK --cards 0,1,2,3,4,5,6,7 --data-hash-name NAME --stage STAGE --units A:B

The first lists the units of a stage, with their numbers (the units of some stages depend on the cards); it writes WORK/messages, WORK/build and the stage's code.json. It needs what the units function of the stage reads: for data_hash and for selftest the stage's own plan, which only a run of that stage writes, and for conformity and geometries the results of cell_suprema in WORK; without them it stops with an error. The second runs one stage whole and merges it; it stops with an error if a stage that driver/stages.py names among its reads is not complete in WORK, data_hash excepted for arithmetic and leaves, which need only this WORK's unit of it (geometries also reads cell_suprema, which it does not name there). Where the stage is complete already, the second and the third make nothing but the folder WORK/messages (and WORK), if it is not there, and exit 0 without a word. The third runs the units A, ..., B-1 of one stage and does not check the stages it reads, but for this WORK's unit of data_hash, which must be done; if these are all the units of the stage, the merge follows as in the second, and otherwise the stage is not merged, and the second, run afterwards, runs the units still missing and closes the stage. Every run of a stage first clears the half-made units of that stage. With --stage a test that fails in a unit or a merge still prints FAIL and exits 1; PASS comes only from a run without --stage. The stages final, clauses and side_conditions need the stage data_hash merged, which only a run without --stage does (--stage data_hash makes the WORK's own unit and does not merge).

    cd WORK && NSORBIT_KEEP_ARRAYS=1 PYTHONPATH=PACKAGE python -B -m nsorbit run DATA WORK --cards 0,1,2,3,4,5,6,7 --data-hash-name NAME --stream-leaves --units A:B

runs the leaves units A, ..., B-1 one at a time, each followed at once by its tree parts and by the trees of the blocks that it alone holds. It tests that this WORK's unit of data_hash is done and that the other stages that leaves reads are complete (by their COMPLETE files, not by their files' sums); it writes the plans of leaves, tree_parts and trees again, also in a WORK where they are complete, and stops with an error where a plan there names other units; and at its start it clears their half-made units, so no other driver may run these stages in the same WORK at the same time. A failed test in this form ends with a traceback and exit 1, not with FAIL. With --release-leaves it deletes each leaves unit's arrays as soon as its parts and trees are complete, whatever NSORBIT_KEEP_ARRAYS says; the tops then find no leaf files of that unit.

    cd WORK && PYTHONPATH=PACKAGE python -B -m nsorbit release WORK STAGE
    cd WORK && PYTHONPATH=PACKAGE python -B -m nsorbit release WORK STAGE --names UNIT,UNIT

delete the arrays of a stage, or of the named units, and mark their folders RELEASED. Before it deletes anything, a release reads every file that the folder's DONE lists (for a stage, every file that COMPLETE lists and, for each unit not yet released, every file of its DONE), sums it afresh, without the driver's table of sums, and stops with an error, deleting nothing of that folder, if one is missing or has another sum (with several names, the folders named before it are released already; for a stage, the unit folders summed are those directly below it); the mark then holds the sum of that DONE or COMPLETE and the number of files summed. A folder whose mark is valid already is not read again: only its deletion is redone. A name without a DONE is passed over without a word. With one name, --audit FILE takes, in place of that reading, the record of an audit that summed every file that the unit's DONE lists, as folder_audit.py writes it with --record (see the last section): a JSON object with verdict "PASS", stage and unit, done_sha256, the sum of that DONE, files_hashed, the number of files that DONE lists, and untested 0; the release stops with an error if the record does not cover that DONE whole, and keeps it in the unit as audit.json. The audit cannot compare released arrays file by file, so a release meant to save disk at the end comes only after the audit. The stage selftest is listed as a reader of leaves, so the driver keeps the leaves' arrays until selftest is complete; selftest itself opens no leaf file. Leaf files are opened and used by the tree parts, by the trees of the blocks that one unit holds alone, and by the tops, a top only for some leaves (see step 1 of the section on several machines). Each of these first tests that the leaves units it reads are done (a tree part its own unit, a tree or a top every unit that holds its block), and so does the stage global_leaf, which reads the index.json of block 0 from every unit that holds it. In a unit folder not marked RELEASED that test takes the sum of every file that the unit's DONE lists, the leaf files of all its blocks included, reading each file unless WORK/digests already holds its sum (see Resume). Step 5 of the section on several machines says how each leaves unit is released in a view of hard links, after an audit of the unit, while its arrays stay in WORK.

Two options of run change what is tested: --selftest-full makes the stage selftest plant its whole-stage faults as well (by default without them); --geometries-sample tests a sample of the local geometries instead of all, and the clause geometries_all then fails, so a run that makes the stage geometries with it, and the stage side_conditions after it, cannot end in PASS. The option is kept in the plan of the stage geometries when the stage starts: where that stage is complete already, the driver passes over it and the option changes nothing; so does --selftest-full where the stage selftest is complete. The driver passes over the stage side_conditions too where it is complete from an earlier run in the same WORK, so that a run that makes the stage geometries with the option can then end in PASS.

## On several machines, step by step

The run is shared among machines of three kinds: one machine, MAKER, makes the stages that read no leaves; the unit machines make the leaves units, each with its tree parts; and one machine, GATHER, receives everything, makes the tops and the rest, and gives the verdict. Every machine has the same PACKAGE, unpacked from the package's archive into a new empty folder and left unchanged, the same DATA, checked as in the first step, and its own new WORK, made with mkdir WORK, which holds nothing before its first command. PACKAGE, DATA, WORK, TOOLS and RECORDS stand for the same paths on every machine. NAME stands, on each machine, for that machine's own name of its unit of data_hash (see The run), different on every machine; NAME1 is MAKER's. CARDS stands for a machine's cards, as --cards takes them, for example 0,1,2,3,4,5,6,7; every unit tests its own cards, and the stage arithmetic tests only MAKER's. Every command of this section that runs the package is given with NSORBIT_KEEP_ARRAYS=1 and PYTHONPATH=PACKAGE (it may equally be started from a new empty folder outside WORK, with PYTHONSAFEPATH=1, and with --cpus N beside --cards): the arrays stay in every WORK, and arrays are released only in views (step 5). No command on a machine other than GATHER runs the package without --stage or --stream-leaves: that would merge data_hash there, which in this way of running only GATHER's last command does, over the units of all machines; the steps below gather no WORK in which data_hash is merged.

STORE is a folder that every machine reads and writes by its path, where the folders made on one machine are put for the others. TOOLS and RECORDS are absolute paths of two folders outside every WORK, DATA and STORE, made on each machine with mkdir TOOLS RECORDS. TOOLS holds the three short Python programs below, which are not part of the package, saved as TOOLS/TIERS.py, TOOLS/LISTED.py and TOOLS/PRESENT.py, the same on every machine. RECORDS keeps the records of the audits of step 5 and the outputs of the checks, and is kept with the run.

Each program is the text between the two lines ``` around it, saved with its lines as they stand, the first at the left margin. The commands in this README are for bash after set -o pipefail, given again in every new shell that runs them, on every machine: without it a pipe ends with the exit code of its last command, here sha256sum, and a LISTED.py that stops midway shows only by its message.

```
# TIERS.py: the tiers, from DATA/count/leaf_ranges.json
import json, sys
ranges = json.load(open(sys.argv[1]))["ranges"]
tier = list(range(len(ranges)))
def root(i):
    while tier[i] != i:
        i = tier[i]
    return i
shared = {}
for b in range(max(r["last"] for r in ranges) + 1):
    holders = [i for i, r in enumerate(ranges) if r["first"] <= b <= r["last"]]
    if len(holders) > 1:
        shared[b] = holders
        for i in holders[1:]:
            tier[root(i)] = root(holders[0])
for t in sorted({root(i) for i in range(len(ranges))}):
    units = ["%d=r%02d_%02d_%02d" % (i, i, r["first"], r["last"]) for i, r in enumerate(ranges) if root(i) == t]
    blocks = [str(b) for b in sorted(shared) if root(shared[b][0]) == t]
    print("tier:", " ".join(units), "| shared blocks:", " ".join(blocks) or "none")
```

```
# LISTED.py: the files that the COMPLETE and DONE files under a folder list
import json, os, sys
top = os.path.abspath(sys.argv[1])
prefix = sys.argv[2] if len(sys.argv) > 2 else ""
if not os.path.isdir(top):
    sys.exit("LISTED.py: no folder " + top)
def stop(error):
    sys.exit("LISTED.py: " + str(error))
found = 0
for d, _, files in os.walk(top, onerror=stop):
    for listing in ("COMPLETE", "DONE"):
        if listing in files:
            found += 1
            with open(os.path.join(d, listing)) as f:
                listed = json.load(f)
            if not isinstance(listed, dict) or not listed or not all(isinstance(v, str) for v in listed.values()):
                sys.exit("LISTED.py: " + os.path.join(d, listing) + " is no mapping of names to sums")
            for name, digest in sorted(listed.items()):
                if name.startswith(prefix):
                    print(digest + "  " + os.path.join(d, name))
if not found:
    sys.exit("LISTED.py: no COMPLETE or DONE under " + top)
```

```
# PRESENT.py: the stage folders and unit folders that must be in WORK
import json, os, sys
args = sys.argv[3:]
units_too = args[:1] == ["units"]
names = args[1:] if units_too else args
if len(sys.argv) < 3 or not all(name.isascii() and name.isalnum() for name in names):
    sys.exit("usage: PRESENT.py DATA WORK [units] [NAME ...]")
data, work = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2])
unread = []
def read(path, *keys):
    try:
        with open(path) as f:
            value = json.load(f)
        for key in keys:
            value = value[key]
        return value
    except (OSError, ValueError, KeyError, TypeError):
        unread.append(path)
def plan(stage):
    path = os.path.join(work, stage, "units.json")
    if not os.path.isfile(path):
        return []
    units = read(path, "units")
    if isinstance(units, list) and units and all(isinstance(unit, str) for unit in units):
        return units
    if path not in unread:
        unread.append(path)
    return []
wanted = []
for stage in ["arithmetic", "format", "data_checks", "cell_suprema", "bounds_second_model",
              "holds", "cell_models", "input_checks"]:
    wanted += [os.path.join(work, stage, "COMPLETE"), os.path.join(work, stage, "units.json")]
    wanted += [os.path.join(work, stage, unit, "DONE") for unit in plan(stage)]
# the unit folder that the merge of bounds_second_model writes itself; no plan names it
wanted.append(os.path.join(work, "bounds_second_model", "all", "DONE"))
# the units of data_hash named on the command line
wanted += [os.path.join(work, "data_hash", name, "DONE") for name in names]
if units_too:
    ranges_file = os.path.join(data, "count", "leaf_ranges.json")
    ranges = read(ranges_file, "ranges")
    last = read(os.path.join(data, "count", "final_parameters.json"), "par", "ls")
    try:
        of_stage = {"leaves": ["r%02d_%02d_%02d" % (i, r["first"], r["last"]) for i, r in enumerate(ranges)],
                    "tree_parts": [], "trees": []}
        for b in range(int(last) + 1):
            holders = [i for i, r in enumerate(ranges) if r["first"] <= b <= r["last"]]
            if len(holders) > 1:
                of_stage["tree_parts"] += ["l%02d_p%d" % (b, j) for j in range(len(holders))]
            elif len(holders) == 1:
                of_stage["trees"].append("l%02d" % b)
    except (KeyError, TypeError, ValueError):
        of_stage = {}
        if not unread:
            unread.append(ranges_file)
    for stage, units in of_stage.items():
        wanted += [os.path.join(work, stage, unit, "DONE") for unit in units]
wanted = list(dict.fromkeys(wanted))
def linked(path):
    while path != work and path != os.path.dirname(path):
        if os.path.islink(path):
            return True
        path = os.path.dirname(path)
    return False
absent = []
for path in wanted:
    if linked(path) or not os.path.isfile(path):
        absent.append(path)
    elif os.path.basename(path) in ("COMPLETE", "DONE"):
        listed = read(path)
        if not (isinstance(listed, dict) and listed) and path not in unread:
            unread.append(path)
for path in absent:
    print("ABSENT: " + path)
for path in unread:
    print("UNREADABLE: " + path)
bad = len(absent) + len(unread)
print("ABSENT: %d of %d" % (bad, len(wanted) + len(unread)) if bad else "PRESENT: all %d" % len(wanted))
sys.exit(1 if bad else 0)
```

TOOLS/TIERS.py DATA/count/leaf_ranges.json prints one line for each tier: its leaves units, each as its number and its name, and its shared blocks. The number is the one that --units takes. An empty list of ranges ends with a traceback.

TOOLS/LISTED.py FOLDER prints, for every COMPLETE and DONE under FOLDER, one line 'sum  path' for each file it lists, in the form that sha256sum -c reads; TOOLS/LISTED.py FOLDER PREFIX prints only the names that begin with PREFIX. It stops with an error and exit 1 when FOLDER is not a folder, when a folder under it cannot be listed, when it finds no COMPLETE or DONE, and when one of them is not a non-empty mapping of names to sums.

TOOLS/PRESENT.py DATA WORK tests that the eight stage folders that leaves reads, directly or through one another (arithmetic, format, data_checks, cell_suprema, bounds_second_model, holds, cell_models, input_checks), are in WORK, each with its COMPLETE and its plan units.json, that every unit folder that such a plan names is there with its DONE, and so is the folder all, with its DONE, that the merge of bounds_second_model writes and no plan names; names given after DATA WORK (or after units) are units of data_hash, each of which must be there with its DONE; TOOLS/PRESENT.py DATA WORK units tests as well the unit folders of leaves, of tree_parts, and of trees for the blocks that one leaves unit holds alone, each with its DONE, named as the package names them from DATA/count/leaf_ranges.json and the last block, ls, of DATA/count/final_parameters.json. It prints 'ABSENT: path' for each that is missing or is reached through a symbolic link below WORK, and 'UNREADABLE: path' for a plan that does not read as a non-empty list of units, for a COMPLETE or DONE that does not read as a non-empty mapping, and for a file of DATA that it cannot read, and ends with 'ABSENT: k of n' and exit 1, or with 'PRESENT: all n' and exit 0 (an empty list of leaf ranges asks no unit of leaves, tree_parts or trees); without DATA and WORK, or with a name that is not of letters and digits, it prints its usage line and exits 1. It does not look into the files that a DONE lists: LISTED.py with sha256sum does that.

1. The tiers and the units. TIERS.py prints the tiers. The leaves units may be dealt to the unit machines in any way; each unit machine makes each of its units whole, with its tree parts and the trees of the blocks that the unit holds alone. The trees of shared blocks, the tops, are made on GATHER (step 6). A top of block b first tests that every leaves unit that holds b is done. It then reads, from the folder leaves/UNIT/b/ of each of them (b written without leading zeros), its index.json, tested against the unit's DONE; the files of the tree parts of b, tested against theirs; and leaf files (<level>_<i>_<j>.npz) only for the leaves that are children of the fronts that the top owns itself: the last front of the block, and every front whose children, leaves and fronts, do not all belong to one tree part. Whether any such leaf exists depends on the data (the leaf ranges, the elimination orders and the leaves that each index.json lists) and on two thresholds, fixed in the package, by which it forms the fronts. For every block of the data this package is made for, the list of the leaf files of the top's own fronts is empty: counted with the package's own forming of the fronts over the stored tree of each block, no front that a top owns has a leaf among its children. On other data it has to be counted again. A top that does need a leaf file stops with a FAIL where the file is not there ('the leaves of a cell lie in exactly one place of the block'), where the unit that holds it, or its stage, is marked RELEASED ('the leaves of a block are read from a unit whose arrays are kept'), and where the unit's DONE does not list it ('a leaf array is read only if its unit lists it with its sum'); on GATHER, where every unit is released, such data cannot be run in this way.

2. On every machine, first, its own unit of data_hash:

    mkdir WORK
    cd WORK && NSORBIT_KEEP_ARRAYS=1 PYTHONPATH=PACKAGE python -B -m nsorbit run DATA WORK --cards CARDS --data-hash-name NAME --stage data_hash

It must exit 0. It reads and sums all of DATA, and makes the machine's unit of data_hash without merging that stage. Given again once that unit is done, it does nothing. Units of data_hash of other machines are copied in only after it has exited 0: a start of it in a WORK that already holds another machine's unit, before its own unit is done, adds that unit to the stage's plan, and the audit of step 5 then fails. The unit of data_hash is made only in a WORK in which no other stage has started: if it is lost or damaged after other stages ran, it cannot be made again there, and the machine begins again in a new WORK with a new NAME.

3. On MAKER: the eight stages that leaves reads, and then the other stages that read no leaves, each whole and merged, in an order in which every stage comes after the stages it reads:

    (cd WORK && for STAGE in arithmetic format data_checks cell_suprema bounds_second_model holds cell_models input_checks weights plane_patches conformity geometries free_count mode_rule underflow defect second_model defect_projected reader_check adjoint norms ranges; do NSORBIT_KEEP_ARRAYS=1 PYTHONPATH=PACKAGE python -B -m nsorbit run DATA WORK --cards CARDS --data-hash-name NAME1 --stage $STAGE || exit 1; done)

The loop stops at the first FAIL or error and then exits 1; started again, it skips the stages that are complete. Then an audit of MAKER's WORK, which is partial since the stages of leaves and after are not there, and the copy of every folder of this step and of data_hash/NAME1 into STORE, checked there:

    cd AUDIT && env -u PYTHONPATH python -B folder_audit.py PACKAGE WORK DATA full --partial > RECORDS/audit_maker.txt; tail -1 RECORDS/audit_maker.txt
    cd WORK && rsync -aR data_hash/NAME1 arithmetic format data_checks cell_suprema bounds_second_model holds cell_models input_checks weights plane_patches conformity geometries free_count mode_rule underflow defect second_model defect_projected reader_check adjoint norms ranges STORE/maker/
    python3 TOOLS/LISTED.py STORE/maker | sha256sum -c --quiet

The audit's last line must be 'AUDIT VERDICT (...): PASS (partial: ...)', with no FAULT line; the check must print nothing and exit 0.

4. On each unit machine, after step 2: the eight stages and data_hash/NAME1 from STORE, checked, and then each of its leaves units I, one after the other:

    cd STORE/maker && rsync -aR data_hash/NAME1 arithmetic format data_checks cell_suprema bounds_second_model holds cell_models input_checks WORK/
    python3 TOOLS/PRESENT.py DATA WORK NAME1 && python3 TOOLS/LISTED.py WORK | sha256sum -c --quiet
    cd WORK && NSORBIT_KEEP_ARRAYS=1 PYTHONPATH=PACKAGE python -B -m nsorbit run DATA WORK --cards CARDS --data-hash-name NAME --stream-leaves --units I:I+1

with I+1 written as a number. PRESENT.py must end with 'PRESENT: all n', sha256sum must print nothing, and the line must exit 0: PRESENT.py finds a folder or DONE that is absent, which LISTED.py passes over in silence, and LISTED.py with sha256sum tests every file that a COMPLETE or DONE lists. COMPLETE and DONE themselves are taken as found: a COMPLETE and plan rewritten together to list less, or a DONE rewritten to list less, with the files they no longer name gone, pass both checks. The stream tests only that these stages have their COMPLETE files. Each stream run ends with the line 'streaming: UNIT done with its N parts and M trees'. A unit stopped by an error (a lack of memory on a card, for one) may be started again with the same command; after a FAIL, see Resume.

5. On the unit machine, for each unit UNIT once its stream run has printed its line (it may go on beside the next unit): an audit of the unit in a view of hard links, with a record; the unit's tree parts and trees copied into STORE; and the unit released in a second view, which is copied into STORE. VIEW and VIEW2 are new folders outside WORK on the file system of WORK, one pair for each unit; PART stands for each tree part and TREE for each tree that the unit made (the names in its stream run's messages, or in WORK/tree_parts and WORK/trees):

    mkdir -p VIEW/leaves VIEW/tree_parts VIEW/trees
    cp -al WORK/leaves/UNIT VIEW/leaves/ && ln WORK/leaves/code.json WORK/leaves/units.json VIEW/leaves/
    cp -al WORK/tree_parts/PART VIEW/tree_parts/ && ln WORK/tree_parts/code.json WORK/tree_parts/units.json VIEW/tree_parts/
    cp -al WORK/trees/TREE VIEW/trees/ && ln WORK/trees/code.json WORK/trees/units.json VIEW/trees/
    mkdir -p VIEW/data_hash VIEW/cell_suprema
    cp -al WORK/data_hash/NAME VIEW/data_hash/ && ln WORK/data_hash/code.json WORK/data_hash/units.json VIEW/data_hash/
    cp -al WORK/cell_suprema/all VIEW/cell_suprema/ && ln WORK/cell_suprema/COMPLETE WORK/cell_suprema/code.json WORK/cell_suprema/units.json VIEW/cell_suprema/
    sha256sum < WORK/leaves/UNIT/DONE > RECORDS/UNIT.done
    cd AUDIT && env -u PYTHONPATH python -B folder_audit.py PACKAGE VIEW DATA full --partial --record RECORDS/UNIT.json --record-unit leaves/UNIT > RECORDS/audit_UNIT.txt; tail -1 RECORDS/audit_UNIT.txt
    sha256sum < WORK/leaves/UNIT/DONE | cmp - RECORDS/UNIT.done && python3 -c "import json, sys; sys.exit(json.load(open(sys.argv[1]))['done_sha256'] != sys.argv[2])" RECORDS/UNIT.json $(cut -c1-64 RECORDS/UNIT.done)

(the cp -al lines for tree parts and trees given once for each PART and each TREE, and left out, with their ln, where the unit made none; ln makes the stages' code.json and units.json hard links as well; the last three lines put into the view, linked, every listing that the records of the unit and of its parts and trees name as read in units_read, a unit by its folder and a merge by its stage's COMPLETE, with the stage's code.json and units.json: for a leaves unit, this machine's unit of data_hash and the unit all of cell_suprema; without them the audit cannot test that what the unit read is current, and its record says FAIL). The audit's last line must be 'RECORD RECORDS/UNIT.json: PASS of leaves/UNIT, ...' and the audit must exit 0; the line after it tests that the unit's DONE did not change while the audit ran, and that the record names that DONE. Then:

    cd WORK && rsync -aR tree_parts/PART trees/TREE STORE/units/
    mkdir -p VIEW2/leaves && cp -al WORK/leaves/UNIT VIEW2/leaves/
    ln WORK/leaves/code.json WORK/leaves/units.json VIEW2/leaves/
    PYTHONPATH=PACKAGE python -B -m nsorbit release VIEW2 leaves --names UNIT --audit RECORDS/UNIT.json
    test ! -e WORK/leaves/UNIT/RELEASED && sha256sum < WORK/leaves/UNIT/DONE | cmp - RECORDS/UNIT.done
    cd VIEW2 && rsync -aR leaves/UNIT STORE/units/
    python3 TOOLS/LISTED.py STORE/units/tree_parts/PART | sha256sum -c --quiet
    python3 TOOLS/LISTED.py STORE/units/trees/TREE | sha256sum -c --quiet
    python3 TOOLS/LISTED.py STORE/units/leaves/UNIT | grep '\.json$' | sha256sum -c --quiet && cmp VIEW2/leaves/UNIT/RELEASED STORE/units/leaves/UNIT/RELEASED && cmp VIEW2/leaves/UNIT/audit.json STORE/units/leaves/UNIT/audit.json
    cd WORK && rsync -aR data_hash/NAME STORE/

The release takes the record of the audit in place of reading the unit's files again, stops with an error if the record does not cover the unit's DONE whole, keeps it as audit.json in VIEW2/leaves/UNIT, writes the mark RELEASED there, and deletes the view's links to the arrays; the unit's arrays stay in WORK, whose folder neither the audit nor the release changes, as the line after the release tests of its mark and its DONE. The checks of STORE, each of which must print nothing and exit 0, read every file of the parts and trees, and of the released folder the .json files that its DONE lists (its arrays are not there), its mark and the record of its audit; the last line puts the machine's own unit of data_hash into STORE, once. At the end, on each unit machine, the first step's check of DATA is made again.

6. On GATHER, after step 2 with its own NAME: everything from STORE, checked; then the tops, block by block, once every unit and part of their tier is in; then the rest:

    cd STORE/maker && rsync -aR data_hash/NAME1 arithmetic format data_checks cell_suprema bounds_second_model holds cell_models input_checks weights plane_patches conformity geometries free_count mode_rule underflow defect second_model defect_projected reader_check adjoint norms ranges WORK/
    cd STORE/units && rsync -aR leaves tree_parts trees WORK/
    cd STORE && rsync -aR data_hash WORK/
    python3 TOOLS/PRESENT.py DATA WORK units NAME1 ... NAMEk
    (cd WORK && for F in data_hash arithmetic format data_checks cell_suprema bounds_second_model holds cell_models input_checks weights plane_patches conformity geometries free_count mode_rule underflow defect second_model defect_projected reader_check adjoint norms ranges tree_parts trees; do python3 TOOLS/LISTED.py $F || exit 1; done; python3 TOOLS/LISTED.py leaves | grep '\.json$') | sha256sum -c --quiet
    cd WORK && NSORBIT_KEEP_ARRAYS=1 PYTHONPATH=PACKAGE python -B -m nsorbit units DATA WORK trees --cards CARDS
    cd WORK && NSORBIT_KEEP_ARRAYS=1 PYTHONPATH=PACKAGE python -B -m nsorbit run DATA WORK --cards CARDS --data-hash-name NAME --stage trees --units i:j

The third line copies the units of data_hash that the unit machines put into STORE/data_hash in step 5, one for each. No other machine's folders build, starts, messages, digests or data_digests are copied, no top is made on another machine, and no unit of data_hash is merged before the last command. PRESENT.py, with the names of the units of data_hash of MAKER and of every unit machine, must end with 'PRESENT: all n', and the check after it, of every file that the gathered listings name (of the released leaves units, their .json files), must print nothing and exit 0: so the last command meets no unit folder that fails its test. The units command lists the trees units, one for each block, with their numbers; the last line is given for each tier, one driver at a time, with i:j a run of consecutive numbers of the tops of its shared blocks, one command for each such run (--units i:j takes the units i, ..., j-1); a top of b first tests that every leaves unit that holds b is done, which in a folder marked RELEASED with a valid mark takes the sums of its .json files only. The tops of a tier can be made as soon as all its units, parts and own trees are in; a top stopped by an error, or by a test of the machine (see Resume), may be started again, and so may one stopped by a fault of the checksums; one that fails any other test refuses to start again. Then the last command:

    cd WORK && NSORBIT_KEEP_ARRAYS=1 PYTHONPATH=PACKAGE python -B -m nsorbit run DATA WORK --cards CARDS --data-hash-name NAME

It makes nothing again that is complete: it merges data_hash, which fails the run unless every one of its units, one from each machine, read the same list and the same data; it merges leaves, tree_parts and trees, testing every unit folder against its DONE (for a released unit, its .json files and its mark), makes the stages that are still missing (global_leaf, exterior, assembly, count, selftest, front_check, final, clauses and side_conditions), and ends with its verdict. A unit folder that fails that test is deleted and the unit made again on GATHER, a leaves unit on all its cards; the driver says nothing when it deletes the folder (the check after PRESENT.py in this step finds such a folder before, while it can still be copied again). Then the audit of the last section, with --copies, since the files were copied: its verdict is PASS (partial: ...), with the released arrays among the items not tested, each one a file that the record of its unit's audit, kept as audit.json, says was summed and found equal before the release. RECORDS of every machine is kept with the run.

## Resume

Start the same command again in the same WORK, with the same NAME and the same cards: a stage's plan is never replaced by one with other units, and the units of arithmetic are one for each card, so a WORK whose stage arithmetic is not complete refuses another number of cards. Complete stages and complete units are skipped; a unit that was stopped while it ran is cleared and begun again from its start. The driver notes in WORK/starts every start of a unit or a merge, and the worker every test that failed there; every record carries its unit's notes, and the stage final fails the run on a unit's record that notes a failed test (but of final, clauses and side_conditions), or on any record, of a unit or a merge, that notes no start, and lists the units that were started more than once. So a stop by an error or by a lack of memory can be resumed, and so can a stop by a test of the machine or by a fault of the checksums; after any other FAIL a new WORK is needed, but for the units of final, clauses and side_conditions and for merges, which may start again after a failed test; the unit of data_hash, started again after an error, a kill or a stop of the machine, accepts the table of sums that its own earlier start left. A unit of data_hash lost or damaged after other stages ran in its WORK cannot be made again there, since its start refuses WORK/build and WORK/data_digests as they then are: a new WORK with a new NAME is needed. A unit that failed a test in one WORK may be made again in another: the notes of its starts in the first, copied unchanged to WORK/starts_carried/NAME/STAGE/UNIT.log of the second (NAME being the first WORK's) before the unit starts there, are carried in its record, and final lists it with them and refuses none. A worker also stops with an error when the package it runs is not the one that made this WORK's unit of data_hash. Two leaf workers share a card, so a card can run out of memory inside a unit of leaves ('torch.OutOfMemoryError: CUDA out of memory'); the driver then stops with an error, and the same command started again clears that unit and begins it again.

The driver and the workers keep in WORK/digests the sums of the files of WORK they have read, and the workers in WORK/data_digests those of the files of DATA; a sum is taken from these tables when a file's size, time and inode are unchanged.

## What PASS ties, and what it does not

PASS says that every stage is complete in WORK, and that every test held in the stages that this run itself ran, on the data files they read; that DATA held, when each unit of data_hash in WORK began, exactly the files of the list with their sums; and, if final itself ran in this run, what final tests of every stage before it: that its folder is there, that its records carry the package and the stage code of this package, that its units are those of its plan, that the listings they read are current, that no unit's record notes a failed test other than stops by tests of the machine or by faults of the checksums (failed tests carried from another WORK are listed, not refused), and that the data files read have one content, each the sum of the list of sums that data_hash read, and are together the whole list; and that every mark RELEASED is valid, and every record of an audit kept beside one says PASS of its unit. It does not say that DATA stayed so while the stages read it (see the first step), nor more of the stages that were complete before the run began than what final tests of them. A PASS is therefore read together with the audit's verdict on the finished WORK.

On several machines (the section above), every leaves unit reaches GATHER released. Its arrays were summed afresh, before the release, by the audit whose record the release keeps as audit.json in the unit, and by no later step; the stage final and the audit test that this record says PASS of that unit and of its DONE, and that the mark holds the sum of that DONE. The tops on GATHER read, of the leaves units that hold their blocks, DONE and the .json files that DONE lists, which a release keeps, and the files of the tree parts; for the data this package is made for they read no leaf file (step 1). Of these .json files only index.json is read for what it holds, after its sum is tested against DONE; the sum of every .json file, index.json too, is compared with DONE, and is taken from WORK/digests where its size, time and inode are those kept there, and otherwise by reading the file. DONE itself is taken as found: the top's record keeps its sum, and the merge of the stage trees, and the stage final, stop if the DONE then in place has another. So neither PASS nor the audit ties the arrays of a released unit to anything but the record of its unit's audit.

The audit reads a finished WORK from outside the package and checks its records, listings and sums against DATA and the list of sums:

    cd AUDIT && env -u PYTHONPATH python -B folder_audit.py PACKAGE WORK DATA full

It takes DATA/SHA256SUMS, else SHA256SUMS beside DATA, or the path given with --sums PATH. Its last line, 'AUDIT VERDICT (...): ...', gives its verdict: PASS, PASS (partial: ...), PASS with stated exceptions, or FAIL. It exits 0 on the first three and 1 on FAIL or on a wrong command line, so the verdict is read from that line, not from the exit code. It gives a plain PASS only in the mode full, without --partial or --copies, with a list of sums, with no item left untested and no stated exception, on a WORK whose arrays were kept. In the mode full it reads and sums every file of DATA that a record names and every file that a listing of WORK names, but the units.json of leaves, tree_parts and trees, which the stream writes again, also after these stages are complete, and which the audit compares by its list of units only. It first sums, in its own process, the .json files that the listings of WORK name; it sums the other files in that process too, or, with --jobs N, in N processes. On a WORK with every array kept, that is about 75 TB of WORK by the estimates under Disk, with the files of handed/ read once more, and up to the 1.4 TB of DATA. Its time is that of reading these bytes in its processes. It is run after the run and before any release, with PYTHONPATH unset. The audit puts PACKAGE first on the import path, but nsorbit has no __init__.py at its top, so a regular package named nsorbit anywhere on the path, site-packages included, is imported instead (see Paths); unsetting PYTHONPATH closes only the road through that variable. For the release of one unit, the audit also writes a record:

    cd AUDIT && env -u PYTHONPATH python -B folder_audit.py PACKAGE WORK DATA full --partial --record RECORD --record-unit leaves/UNIT

RECORD is the path of a new file outside WORK, DATA and PACKAGE. After its usual report the audit prints one line 'RECORD RECORD: PASS' or 'FAIL' for that unit and exits 1 unless it is PASS. The record says PASS only if the audit found no fault in WORK, the unit is one of the package's units with its DONE and its record, every file that its DONE lists was summed afresh and found equal, and no item inside the unit was left untested; items outside it (stages or units that are absent) do not stop it under --partial. The record names the verdict, the stage and the unit, the sum of its DONE, the number of files summed and of entries of DONE, the items untested inside it, the faults, and the sums of the audit program and of the package.

What its verdict does not show is in AUDIT/LIMITS.md; for this package, the cards of each stage are taken from the folder's own plans, and the arrays of released units are items not tested, each vouched for only by the record of its unit's audit (see above).
