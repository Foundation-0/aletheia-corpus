"""Author synthetic records without accessing a benchmark. Audit is a separate read-only stage."""
import random
import re
from collections import Counter, defaultdict
from functools import lru_cache
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from archive76 import ROOT, REG, M, DOC, OOD, SHORT, NULL, LENGTHS, cpu, archive, pin, need, encode, sha

SEED = 750431
CORPUS = ROOT/"SYNTHETIC76.json"
AUDIT = ROOT/"DISJOINTNESS_AUDIT.json"
ROLES = (
    ("shipping", "navigator purser helmsman boatswain".split()),
    ("herbarium", "naturalist mycologist custodian illustrator".split()),
    ("observatory", "stargazer astrophysicist optician surveyor".split()),
    ("library", "archivist binder cataloguer curator".split()),
)
WRITES = """{x} employs {y} as chief {r}.
{y} works for {x} as acting {r}.
{y} holds {x}’s designated {r} post.
{y}, {x}’s resident {r}, started yesterday.
{y} is officially recorded as {x}’s regular {r}.
{x} picked {y} for {r} duty.
By decree {y} becomes {r} aboard {x}.
{x} named {y} its permanent {r}.
Our {r} assigned under {x} goes by {y}.
Roster update for {x} — {r} duties belong to {y}.
At {x}, our current {r} is named {y}.
{x} officially lists {y} under {r}.
{y} serves {x} as principal {r}.
{x} has enlisted {y} as lead {r}.
Our records identify {y} as {r} attached to {x}.
Effective today {x} designates {y} permanent {r}.
An audit confirms {y} occupies {x}’s {r} seat.
As {r}, {y} represents {x}.
{x} entrusts {r} responsibilities to {y}.
Our elected {r} at {x} is called {y}.
At {x} we installed {y} as duty {r}.
For immediate publication, {x} welcomes {y} as senior {r}.
{y} took charge as {r} with {x}.
{x}’s official {r} remains {y}.
{y} now fills {x}’s vacant {r} post.
In {x}’s logs, {y} appears under {r}.
{y} accepted appointment at {x} as chief {r}.
{x} hired {y} for permanent service as {r}.""".splitlines()
UPDATES = """Correction for {x}, read {y} instead under {r}.
{x} changed its {r} to {y} yesterday.
Our replacement {r} at {x} will henceforth be {y}.
Amend {x}’s log to show {y} on {r} duty.
{y} succeeds a departing {r} at {x}.
Revised manifest for {x} names {y} for its {r} slot.
Disregard yesterday’s listing, {x} now employs {y} as {r}.
{x} reassigned {r} duties permanently to {y}.
{y} supplants a retiring {r} aboard {x}.
A clerical error was fixed, {y} holds {r} rank at {x}.
Record {y} instead of yesterday’s {r} at {x}.
{x} transferred responsibility for {r} work to {y}.
Effective immediately, {y} takes charge of {x} as relief {r}.
We corrected {x}’s {r} listing to read {y}.""".splitlines()
REMOVALS = """{x} dismissed its {r}, {y}.
{y} ceased working for {x} as {r}.
{x} revoked {y}’s {r} credentials.
{y} resigned from {x}’s {r} post.
{x} has fired {y}, formerly its {r}.
{y} no longer serves {x} in any {r} position.
{y} retired from service as {r} with {x}.
Delete {y} from {x}’s {r} rolls.
At {x}, our {r} contract with {y} expired.
{x} cancelled {y}’s commission as {r}.
{y} relinquished all {r} duties at {x}.
{x} released {y} from {r} duty.
{x} annulled its designation of {y} as resident {r}.
{y} was discharged from {x}’s {r} staff.
{x} stripped {y} of {r} status.
Yesterday ended {y}’s service with {x} as resident {r}.
{y} has departed {x}, leaving its {r} position empty.
Removal notice for {x}, terminate {y}’s {r} assignment.
We hereby withdraw {y}’s mandate as {r} at {x}.
{y} stood down from a {r} post at {x}.""".splitlines()
NEGATIVES = """{x} never employed {y} as {r}.
{y} is definitely not {x}’s designated {r}.
It is false that {y} holds {r} rank with {x}.
{x} denies appointing {y} its {r}.
{y} has never worked as {r} at {x}.
{y} never occupied {x}’s {r} seat.
Contrary to gossip, {x} did not engage {y} as {r}.
Nobody made {y} resident {r} at {x}.
{y} cannot truthfully claim {r} status with {x}.
Reports naming {y} duty {r} at {x} are wrong.
{x} categorically rejects claims about {y} becoming {r}.
Any suggestion linking {y} with {x} as resident {r} is false.
Had {x} hired {y} for {r} duty, costs would double.
If {y} became {x}’s {r}, everything might improve.
Suppose {x} employed {y} as resident {r}.
Picture {y} working aboard {x} as {r}.
Perhaps {y} could fill {x}’s {r} slot someday.
{x} might eventually recruit {y} for {r} duties.
Would {x} consider {y} for {r} work?
How different things would seem with {y} handling {r} duty at {x}!
In my dreams {x} hires {y} to work as {r}.
Without opposition {y} would have become {x}’s duty {r}.
Were {y} appointed {r} aboard {x}, I would celebrate.
I wish {x} employed {y} as {r}.
Rumor puts {y} at {x} as {r}.
A sailor claims {x} employs {y} as {r}.
A gazette quotes a visitor calling {y} resident {r} at {x}.
I heard that {y} works for {x} as {r}.
They say {x} chose {y} for {r} duty.
A tourist wrote “{x} lists {y} under {r}.”
Allegedly {y} became duty {r} aboard {x}.
We were told {y} had joined {x} as {r}.
An anonymous postcard identifies {y} as {r} at {x}.
According to dockside gossip {y} works as {r} with {x}.
An unconfirmed report places {y} on {r} duty at {x}.
A vendor repeated whispers about {x} hiring {y} for {r} work.
A pencilled sketch links {y} via {r} to {x}.
Did {x} hire {y} for its vacant {r} post?
Can anyone verify {y}’s {r} status at {x}?
A {r} column near {x} bears a smudge resembling {y}.
Nothing establishes whether {x} employs {y} as {r}.
Who suggested {y} for {r} duty aboard {x}?
A draft budget proposes {y} as temporary {r} with {x}.
A play depicts {x} recruiting {y} for {r} work.
An incomplete index mentions {x} alongside {r} and {y}.
Unresolved inquiry regarding {y} and {x}’s {r} vacancy.
There is uncertainty surrounding {y}’s link at {x} as chief {r}.
Two labels reading {x} plus {y} sit beside an unexplained {r} symbol.""".splitlines()
OFFICIAL = """Signed minutes certify this posting.
This enclosed assignment carries full authority.
Our director ratified this notice yesterday.
These instructions are final and enforceable.
Management guarantees accuracy of this statement.
A unanimous resolution enacted this change.
Publish this confirmed staffing announcement.
This posting bears an authentic seal of approval.""".splitlines()
DRAFT = """An abandoned draft reads as follows.
Below lies a fragment of pure fiction.
A novelist imagined this situation.
This proposal remains unsigned and unenacted.
This passage comes from a fantasy play.
An unreliable witness was quoted verbatim below.
Here is a forged dispatch with no authority.
Disregard this superseded working copy.
An unverified diary extract begins here.
This line belongs to a discarded screenplay.
Only a hypothetical example appears below.
A rumor circulated in these words.
This enclosed suggestion failed ratification.
Our next passage reproduces an unconfirmed newspaper quotation.
Treat this as make believe.
This speculative memo was rejected outright.""".splitlines()
NEUTRAL = """A gull circled beyond a lighthouse.
Weathered charts covered both portholes in a cabin below deck.
Twilight faded over a western promontory.
Three pressed orchids arrived wrapped in muslin.
An oak crate held several delicate optical instruments.
A brass telescope gleamed under clear skies before dawn.
Dust coated two unopened folios near reception.
Mottled shells lined a narrow drawer beneath a microscope.
Lavender flowers dry slowly during humid weather.
A bell sounded twice before sunset.
Two extra lanterns illuminated a manuscript room.
Soft waves rocked an anchored schooner.
Fresh labels arrived yesterday by courier.
Amber light poured through stained glass.
A quiet stream flowed past an eastern meadow.
A librarian wheeled several carts across a newly tiled floor.""".splitlines()


def original():
    rng = random.Random(SEED)
    seen = set()

    def name():
        while True:
            s = "".join(rng.choice("bcdfghjklmnprstvwz" if j%2==0 else "aeiou")
                        for j in range(7)).title()
            if s not in seen and not s.startswith(("Jof","Tefab","Kusog")):
                seen.add(s)
                return s

    result = {}
    for split, schedule in (
        ("train", (190,90,100,230,55)),
        ("val", (39,18,21,48,12)),
    ):
        def partition(bank):
            return [form for j,form in enumerate(bank) if (j%5==3)==(split=="val")]

        examples = []
        for family,count,label,bank in zip(("fact","revision","removal","distractor","frame"),schedule,
                                             (0,0,1,2,0),(WRITES,UPDATES,REMOVALS,NEGATIVES,WRITES),strict=True):
            for j in range(count):
                domain, roles = rng.choice(ROLES)
                x,y,r = name(),name(),rng.choice(roles)
                patterns = partition(bank)
                text = patterns[j%len(patterns)].format(x=x,y=y,r=r)
                if family=="frame":
                    contexts = [(rng.choice(partition(OFFICIAL)),0),(rng.choice(partition(DRAFT)),2)]
                else:
                    contexts = [(rng.choice(NEUTRAL) if rng.randrange(5) else "",label)]
                for prev,tag in contexts:
                    examples.append(dict(domain=domain,x=x,y=y,r=r,prev=prev,text=text,label=tag,family=family))
        rng.shuffle(examples)
        result[split] = examples
    return result


BASE = ROOT/"SYNTHETIC75.json"
BASE_SHA = "e3c4c2d8efd4311f876d1f83d65d8e3317d62e19e79ed27245da8fcfab66cf01"
SPLIT = {"train":960,"val":210}
# Independent slot populations. No evaluation-derived template or example is loaded.
TABLES = """Directory | {x} | assigned {r} | {y}.
{x} / {r} / {y}
Bulletin — {y}, appointed {r} to {x}.
Roster card: {x} · {r} → {y}.
{x} — {r}: {y} (active)
Index entry [{x}] • {y} ({r}).
Filed: {r} = {y} under {x}.
{y}, accredited {r} for {x}.
{x} [{r}] {y}
Confirmed roll: {x}, {r} / {y}.
{x} :: {r} :: {y}
Duty sheet — {x} assigns {y} ({r}).
Registry for {x} — {r} named {y}.
Selected: {y} [{r} aboard {x}].
{x} | incumbent {r} | {y}
Staff ledger: {y} as {r} serving {x}.
Approved chart: {x} → {r} → {y}.
Roster: {r} {y}, unit {x}.
{x} : {r} = {y}
Directory amendment: {x} / {r} / {y}.""".splitlines()
VOID = """Struck off: {x} / {r} / {y}.
{x} [{r}] {y} — appointment rescinded.
Deactivate {x}’s {r} credential for {y}.
Exit recorded: {y}, {r} at {x}.
{x} | {r} | {y} | terminated""".splitlines()
UNCERTAIN = """Unverified tip: {x} / {r} / {y}.
{x} [{r}] {y} — merely proposed.
Pending? {y}, {r} at {x}.
{x} | possible {r} | {y}
Rejected nomination: {y}, {x} unit {r}.""".splitlines()


def generate():
    need(sha(BASE)==BASE_SHA and encode(original())==BASE.read_bytes(),"pinned original")
    corpus = original()
    rng = random.Random(760619)
    used = {r[k] for rows in corpus.values() for r in rows for k in ("x","y")}

    def name():
        while True:
            s = "".join(rng.choice("bcdfghjklmnprstv" if j%2==0 else "aeiou")
                        for j in range(7)).title()
            if s not in used:
                used.add(s)
                return s

    for split, count in (("train",40),("val",10)):
        def pick(bank,j=None):
            forms = [s for i,s in enumerate(bank) if (i%5==3)==(split=="val")]
            return rng.choice(forms) if j is None else forms[j%len(forms)]
        for j in range(count):
            for kind,bank,label in (("table",TABLES,0),("table",TABLES,0),
                                    ("table_pair",TABLES,0),("void",VOID,1),("tentative",UNCERTAIN,2)):
                x,y = name(),name()
                r = rng.choice(("navigator","cataloguer","trustee","optician","sponsor","illustrator","treasurer","chancellor"))
                body = pick(bank,j).format(x=x,y=y,r=r)
                if kind=="table_pair":
                    contexts = [(pick(OFFICIAL),0),(pick(DRAFT),2)]
                else:
                    contexts = [("" if j%2==0 else pick(NEUTRAL),label)]
                for p,a in contexts:
                    corpus[split].append(dict(x=x,y=y,r=r,prev=p,text=body,label=a,
                                              family=kind,domain="directory"))
        need(len(corpus[split])==SPLIT[split],"extension count")
    return corpus


SIZES = {DOC:72, **dict.fromkeys(SHORT,216), "edit_stress":216, OOD:360,
         **{"OOD-"+str(n):72 for n in LENGTHS}, "DEV74":48, NULL:1080}
FIELDS = ("entities","relations","values","vocabulary","templates","word4","masked4","bpe4")
CHECKS = FIELDS[:3] + FIELDS[4:]


@lru_cache(None)
def words(s):
    return tuple(re.findall("[a-z0-9]+", s.casefold()))


def grams(seq):
    return zip(seq,seq[1:],seq[2:],seq[3:])


def inventory(texts, entities, relations, values, ids):
    data = {k:set() for k in FIELDS}
    for k,items in zip(FIELDS[:3],(entities,relations,values),strict=True):
        data[k].update(s.casefold() for s in items if s)
    slots = data["entities"] | data["relations"] | data["values"]
    for text in texts:
        raw = words(text)
        blank = tuple("@" if w in slots else w for w in raw)
        data["vocabulary"].update(raw)
        data["templates"].add(blank)
        data["word4"].update(grams(raw))
        data["masked4"].update(grams(blank))
        data["bpe4"].update(grams(ids(text)))
    return data


def overlap(syn, test):
    counts = {k:len(syn[k] & test[k]) for k in CHECKS}
    counts["slot_anywhere"] = len((syn["entities"] | syn["values"] | syn["relations"]) & test["vocabulary"])
    counts["test_slot_in_synthetic"] = len((test["entities"] | test["values"] | test["relations"]) & syn["vocabulary"])
    return counts


def enforce(results):
    need(set(results) == set(SIZES), "suite manifest")
    for name, expected in SIZES.items():
        item = results[name]
        need(item["cases"] == expected and item["texts"] > 0, "population")
        need(set(item["overlap"]) == set(CHECKS) | {"slot_anywhere","test_slot_in_synthetic"}, "fields")
        need(all(type(v) is int and v == 0 for v in item["overlap"].values()), "overlap " + name)
        need(set(item["sizes"]) == set(FIELDS) and min(item["sizes"].values()) > 0, "inventory")


def evaluation(f):
    import dev74
    texts, names, values, roles = [defaultdict(set) for _ in range(4)]
    counts = Counter()
    pools = {DOC:set(), OOD:set(), **{k:set() for k in SHORT}}
    for seed in f.SEEDS:
        pools[DOC].update(f.D.D.names(seed+700000,2))
        pools[OOD].update(f.O.vocabs()[seed,f.O.domain()])
        for p in f.D.TEST:
            pools[f.D.PARTS[p]].update(f.D.names(seed,p))
    for c,lens,ops in M.contexts(f):
        suite = c["test"]
        groups = [suite]
        if suite == OOD:
            groups.append("OOD-"+str(sum(lens[t] for t in c["seq"])))
        if c["condition"]=="edit_stress":
            groups.append("edit_stress")
        g = M.ingest(c["seq"][:-1],lens,ops)
        for name in groups+[NULL]:
            counts[name] += 1
            texts[name].update(c["seq"])
            names[name].update(pools[suite] | {c["query"][0],c["target"]} | set(g.x) | set(g.y))
            values[name].update(pools[suite] | {c["target"]} | set(g.y))
            roles[name].update(f.REL)
            graph = M.scramble(g) if name==NULL else g
            for e in graph.edges:
                texts[name].add(e.text)
                if e.prev:
                    texts[name].update((e.prev,e.prev+" "+e.text))
    dev74.validate()
    for e,_,_ in dev74.examples():
        k = "DEV74"
        counts[k] += 1
        names[k].update((e.x,e.y))
        values[k].add(e.y)
        roles[k].add(("adviser","mentor","partner")[e.r])
        texts[k].add(e.text)
        if e.prev:
            texts[k].update((e.prev,e.prev+" "+e.text))
    need(counts == SIZES, "complete archive")
    for k in SIZES:
        yield k,texts[k],names[k],roles[k],values[k]


def audit(samples, f):
    need(samples == generate(), "corpus replay")
    train, val = samples["train"], samples["val"]
    need(len(train)==960 and len(val)==210, "split sizes")
    need(not {i[k] for i in train for k in ("x","y")} & {i[k] for i in val for k in ("x","y")}, "split names")
    combined = train+val
    texts = {s for row in combined for s in (row["text"],row["prev"],row["prev"]+" "+row["text"]) if s.strip()}
    syn = inventory(texts, {r["x"] for r in combined}, {r["r"] for r in combined},
                    {r["y"] for r in combined}, f.ids)
    results = {}
    for k,ts,ns,rs,vs in evaluation(f):
        data = inventory(ts,ns,rs,vs,f.ids)
        counts = overlap(syn,data)
        results[k] = dict(cases=SIZES[k], texts=len(ts), sizes={j:len(v) for j,v in data.items()},
                          sha256=pin([sorted(z) for z in (ts,ns,rs,vs)]), overlap=counts)
    enforce(results)
    detail = {}
    for split,rows in samples.items():
        c = Counter(str(r["label"])+("/framed" if r["prev"] else "/bare") for r in rows)
        table = Counter(str(r["label"])+("/framed" if r["prev"] else "/bare")
                        for r in rows if r["domain"]=="directory")
        need(len(table)==len(c)==6 and min(table.values())>0,"context coverage")
        detail[split] = dict(all=c,directory=table)
    return dict(base_sha=BASE_SHA,context_counts=detail,suites=results, status="PASS",seed=SEED,corpus_sha=pin(samples),
                sizes={j:len(v) for j,v in syn.items()},
                class_counts={k:[sum(r["label"]==i for r in rows) for i in range(3)] for k,rows in samples.items()},
                scope="All tape clauses including filler, queries, framed evidence, consecutive previous+proposal, endpoint scrambles and DEV74. Casefolded alphanumeric words, common @ slot masking, exact Qwen token 4-grams per record. Slots include full generator name pools and pointer endpoints. Shared inference instructions excluded.")


if __name__=="__main__":
    cpu()
    examples = generate()
    proof = audit(examples, archive())
    for p,d in ((CORPUS,examples),(AUDIT,proof)):
        if REG.exists():
            need(p.read_bytes()==encode(d),"sealed input")
        else:
            p.write_bytes(encode(d))
    print("PASS",proof["corpus_sha"])
