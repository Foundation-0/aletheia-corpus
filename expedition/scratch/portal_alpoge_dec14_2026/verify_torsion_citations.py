"""Verify the TorsionConjecture trace-projection citations against the archive.

Usage: python3 -I -B verify_torsion_citations.py REPO_ROOT ARCHIVE_DIR

Reads the added lines of Guides/TorsionConjecture.md relative to main, loads
every cited project-01 module from the downloaded archives (checking each file's
SHA-256 against data/source-files.tsv.gz), and checks:
  1. every `P.Mxxxxx a` / `P.Mxxxxx a–b` citation is in range and its cited
     lines contain an expected token (every citation must have one);
  2. every dictionary excerpt matches its anchor, fragment by fragment in order,
     after splitting on "..." and normalising whitespace;
  3. every wNNNNNN / vNNNNNN identifier in the diff occurs in some cited range;
  4. hygiene: no em dash, host path, internal ID or assistant/model name.
No bare assert statements are used.
"""
import csv
import gzip
import hashlib
import io
import re
import subprocess
import sys
import tarfile
from pathlib import Path

GUIDE = "Guides/TorsionConjecture.md"
PROJECT = "project-01"
ARCHIVES = ["Arithmetic_part1of14.tar.gz", "Arithmetic_part2of14.tar.gz"]

# Expected token inside each cited range (module, first, last).
EXPECT = {
    ("P.M10388", 115, 116): "L₁.j = (1 / (n : ℝ)) • (v930430 ℝ T' * L.j * v930430 ℝ T)",
    ("P.M10388", 129, 129): "theorem w872523.P.w313001",
    ("P.M29306", 109, 110): "theorem w926195 : w772755",
    ("P.M29306", 109, 112): "theorem w433116 : w130799 := ⟨w505831 w926195",
    ("P.M29306", 111, 112): "theorem w433116 : w130799 := ⟨w505831 w926195",
    ("P.M29306", 58, 58): "theorem w713147 : w023956",
    ("P.M29306", 63, 63): "theorem w614715 : w627975 := P.w313001 w713147",
    ("P.M29306", 63, 67): "theorem w707996 : w804198 := P.tor",
    ("P.M29306", 64, 64): "theorem w190465 : w369628 := P.v233583 w614715",
    ("P.M29306", 67, 67): "theorem w707996 : w804198 := P.tor",
    ("P.M35410", 101, 102): "∀ a < 59, w857491 a R (finrank ℚ k) ≤ w857491 60 R (finrank ℚ k)",
    ("P.M35410", 10, 30): "structure w772755 : Prop where",
    ("P.M35410", 104, 106): "16 * g ≤ 32 * (g + 1) ^ 2",
    ("P.M35410", 118, 123): "w323364 (L := L₁) (L' := L₁) ▸ b",
    ("P.M35410", 120, 120): "o.tor _ _ _ c _ G.w455305.choose_spec.1 (o.key",
    ("P.M35410", 121, 121): "rw [Fintype.card_sum]; omega",
    ("P.M35410", 121, 122): "o.v537254 s f",
    ("P.M35410", 122, 122): "(o.w672774 k _ _ _).1 L₁ i (o.w496204 k ι ι _ _ G.w083164 (o.w783170 k ι _ c hc G.w083164))",
    ("P.M35410", 123, 123): "a.trans (up _ (by omega))",
    ("P.M35410", 14, 14): "key : w369628",
    ("P.M35410", 17, 17): "tor : w804198",
    ("P.M35410", 48, 48): "theorem v296077.mono",
    ("P.M35410", 48, 52): "fun n => (p.tor n).imp",
    ("P.M35410", 53, 53): "theorem w323364",
    ("P.M35410", 53, 55): "Subgroup.mem_bot.1 m, map_one, map_one",
    ("P.M35410", 64, 65): "theorem v537254",
    ("P.M35410", 66, 72): "o.w314679",
    ("P.M35410", 67, 67): "o.w641078",
    ("P.M35410", 70, 70): "o.w125672",
    ("P.M35410", 71, 73): "o.num.1 4 17 18",
    ("P.M35410", 72, 72): "(o.w314679 ι _ R _ _ _ s.1 q b' c.1).2 x",
    ("P.M35410", 98, 98): "theorem w505831 (o : w772755) : w836032",
    ("P.M35410", 98, 123): "theorem w505831 (o : w772755) : w836032",
    ("P.M58824", 96, 96): "theorem w872523.P.tor : w872523.w804198",
    ("P.M74162", 33, 35): "finrank ℚ k ≤ w299695.E 1 R * finrank ℚ K",
    ("P.M74371", 100, 100): "def w357444",
    ("P.M74371", 101, 101): "def Sc (h R : ℕ) : Prop := w524132 R ∧",
    ("P.M74371", 103, 106): "structure w767388",
    ("P.M74371", 104, 104): "w455305 : w704041 χ L",
    ("P.M74371", 106, 106): "w083164 : w704268 k (L.v663963 r)",
    ("P.M74371", 107, 115): "tor : v261831 (L.v663963 r) c X",
    ("P.M74371", 11, 11): "open w810138.w645496 (w870640)",
    ("P.M74371", 117, 121): "def v033979",
    ("P.M74371", 15, 17): "def w603599 : Subring (∀ N : ℕ+, ZMod N)",
    ("P.M74371", 18, 18): "def w857491 (k R X : ℕ) : ℕ := (X + 2) ^ w299695.E k R",
    ("P.M74371", 22, 22): "abbrev v930430",
    ("P.M74371", 23, 23): "def w293067",
    ("P.M74371", 31, 33): "structure w911996",
    ("P.M74371", 38, 38): "def w911996.v078602",
    ("P.M74371", 38, 39): "fromBlocks L.j 0 0 L'.j",
    ("P.M74371", 43, 43): "def w911996.v663963",
    ("P.M74371", 44, 44): "⟨-L.j, L.ρ.comp c⟩",
    ("P.M74371", 45, 45): "def w911996.w708695 (j : Matrix ι ι ℝ) : w911996 Unit ι := ⟨j, 1⟩",
    ("P.M74371", 47, 48): "def Hom (Δ : Subgroup Γ)",
    ("P.M74371", 55, 55): "def w310676",
    ("P.M74371", 55, 56): "def w571054",
    ("P.M74371", 56, 56): "def w571054",
    ("P.M74371", 57, 58): "L.j * L.j = -1",
    ("P.M74371", 57, 59): "def w704041",
    ("P.M74371", 59, 59): "def w704041",
    ("P.M74371", 61, 61): "def Proj",
    ("P.M74371", 62, 62): "def v359527",
    ("P.M74371", 66, 66): "def Stab",
    ("P.M74371", 66, 70): "def w614323",
    ("P.M74371", 67, 68): "def w646443",
    ("P.M74371", 69, 70): "def w614323",
    ("P.M74371", 85, 86): "def v261831",
    ("P.M74371", 88, 88): "def w409063",
    ("P.M74371", 91, 94): "def w704268",
    ("P.M84879", 12, 32): "structure w130799 : Prop where",
    ("P.M84879", 13, 13): "w502884 : w836032",
    ("P.M84879", 47, 49): "theorem v844889",
    ("P.M84879", 49, 61): "v296077 Φ.L Φ'.L r c (w857491 61 R d)",
    ("P.M84879", 51, 52): "o.w083164 K B B",
    ("P.M84879", 53, 53): "o.w397363 k₁ k₂ f₁ f₂",
    ("P.M84879", 56, 56): "o.w502884",
    ("P.M84879", 58, 58): ".mono",
    ("P.M84879", 59, 59): "o.num.1 60 2 61",
    ("P.M84879", 59, 61): "(o.num.2.1 0 R d s.1).2.2 0",
    ("P.M90018", 13, 15): "def w023956",
    ("P.M90018", 27, 28): "def w627975",
    ("P.M90018", 29, 29): "def w369628",
    ("P.M90018", 32, 32): "def w804198",
    ("P.M90018", 60, 60): "a < c → b < c → X ≤ w857491 b R Y → w857491 a R X ≤ w857491 c R Y",
    ("P.M90018", 62, 62): "(w299695.E 1 R * X * (w299695.E 1 R * X)) ^ 2 ≤ w857491 2 R X",
    ("P.M90018", 67, 67): "(w857491 16 R (finrank ℚ k))",
    ("P.M90018", 72, 72): "(w857491 9 R X)",
    ("P.M90018", 74, 74): "Core τ X → ∃ N ≤ w857491 4 R X",
    ("P.M90018", 83, 84): "def w030980",
    ("P.M90018", 83, 88): "def w480319",
    ("P.M90018", 85, 86): "def w014681",
    ("P.M90018", 87, 88): "def w480319",
    ("P.M90018", 91, 92): "def w663842",
    ("P.M90018", 94, 96): "def w836032",
    ("P.M97374", 32, 33): "L : w911996 (v419327 K) (w613553 g)",
    ("P.M97374", 41, 41): "def v949032",
    ("P.M98369", 12, 26): "theorem comp",
    ("P.M98369", 31, 31): "theorem w872523.P.v233583 (hS : w627975) : w369628",
    ("P.M98369", 31, 65): "exact hy _ hz₁",
    ("P.M98369", 32, 33): "hS Γ ι L n H hH",
    ("P.M98369", 34, 34): "hF L₁ ⟨rfl, T, hT, n, n.pos, T', h1⟩",
    ("P.M98369", 35, 35): "refine ⟨N, w595136, hNX, fun x hx => ?_⟩",
    ("P.M98369", 36, 43): "choose q hq using hq",
    ("P.M98369", 44, 47): "x * T = (n : ℕ) • (T * x₁)",
    ("P.M98369", 48, 53): "T * x₁ * T' = x",
    ("P.M98369", 54, 54): "hP x₁",
    ("P.M98369", 55, 55): "T * y₁ * T', comp (comp (mono hT) hy₁) (mono hT')",
    ("P.M98369", 56, 60): "T * y₁ * T' * T = (n : ℕ) • (T * y₁)",
    ("P.M98369", 61, 65): "Matrix.trace_mul_comm",
}
# Plain "Line N" references in the v537254 paragraph refer to P.M35410.
PLAIN = {"Line 71": ("P.M35410", 71, "o.num.1 9 16 17"), "Line 73": ("P.M35410", 73, "o.num.1 4 17 18")}

CITE = re.compile(r"`(P\.M\d{5}) (\d+)(?:–(\d+))?`")
IDENT = re.compile(r"\b[wv]\d{6}\b")
ROW = re.compile(r"^\| (.+?) \| `(P\.M\d{5}) (\d+)(?:–(\d+))?` \| `(.+)` \| .+ \|$")
HYGIENE = [
    ("em dash", re.compile("—")),
    ("host path", re.compile(r"/home/|/var/tmp/")),
    ("internal id", re.compile(r"Track S|\bEXP-|\bLPI-|\bSOP-|\bCS-\d")),
    ("assistant name", re.compile(r"(?i)\b(claude|anthropic|opus|sonnet|haiku|gpt|openai|chatgpt|gemini|codex|copilot|llm)\b")),
]

failures = []


def fail(message):
    failures.append(message)


def norm(text):
    return " ".join(text.split())


def added_lines(repo):
    out = subprocess.run(["git", "-C", str(repo), "diff", "-U0", "main", "--", GUIDE],
                         capture_output=True, text=True, check=False)
    if out.returncode != 0:
        raise SystemExit("git diff failed: " + out.stderr)
    return [l[1:] for l in out.stdout.splitlines() if l.startswith("+") and not l.startswith("+++")]


def index(repo):
    with gzip.open(repo / "data/source-files.tsv.gz", "rt") as stream:
        return {(r["project"], r["module"]): r for r in csv.DictReader(stream, delimiter="\t")}


def load(repo, archive_dir, modules):
    rows = index(repo)
    want = {}
    for m in modules:
        row = rows.get((PROJECT, m))
        if row is None:
            fail(f"{m}: not in source inventory")
            continue
        want[f"Arithmetic/{PROJECT}/src/{m.replace('.', '/')}.lean"] = (m, row)
    texts = {}
    for name in ARCHIVES:
        with tarfile.open(archive_dir / name, "r|gz") as tar:
            for member in tar:
                if member.name in want and member.isfile():
                    m, row = want.pop(member.name)
                    data = tar.extractfile(member).read()
                    if hashlib.sha256(data).hexdigest() != row["sha256"]:
                        fail(f"{m}: SHA-256 mismatch with inventory")
                    lines = data.decode().split("\n")
                    if lines and lines[-1] == "":
                        lines.pop()
                    if len(lines) != int(row["lines"]):
                        fail(f"{m}: line count {len(lines)} != inventory {row['lines']}")
                    texts[m] = lines
                if not want:
                    break
    for path, (m, _) in want.items():
        fail(f"{m}: not found in archives")
    return texts


def span(texts, m, a, b):
    lines = texts.get(m, [])
    if not (1 <= a <= b <= len(lines)):
        fail(f"{m} {a}–{b}: out of range (file has {len(lines)} lines)")
        return ""
    return "\n".join(lines[a - 1:b])


def main():
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    repo, archive_dir = Path(sys.argv[1]), Path(sys.argv[2])
    added = added_lines(repo)
    body = "\n".join(added)
    cites = [(m, int(a), int(b or a)) for m, a, b in CITE.findall(body)]
    modules = sorted({c[0] for c in cites} | {k[0] for k in EXPECT} | {"P.M35410"})
    texts = load(repo, archive_dir, modules)

    # 1. citations
    for key in sorted(set(cites)):
        token = EXPECT.get(key)
        if token is None:
            fail(f"{key[0]} {key[1]}–{key[2]}: no expected token recorded")
            continue
        if norm(token) not in norm(span(texts, *key)):
            fail(f"{key[0]} {key[1]}–{key[2]}: expected token not found: {token}")
    unused = set(EXPECT) - set(cites)
    for key in sorted(unused):
        fail(f"{key}: expected token for a citation that is not in the diff")
    for word, (m, n, token) in PLAIN.items():
        if word in body and norm(token) not in norm(span(texts, m, n, n)):
            fail(f"{word} ({m}): expected {token}")

    # 2. dictionary excerpts
    rows = 0
    for line in added:
        match = ROW.match(line)
        if not match:
            continue
        rows += 1
        symbols, m, a, b, excerpt = match.groups()
        source = norm(span(texts, m, int(a), int(b or a)))
        pos = 0
        for frag in excerpt.replace("\\|", "|").split("..."):
            frag = norm(frag)
            if not frag:
                continue
            found = source.find(frag, pos)
            if found < 0:
                fail(f"dictionary {symbols} at {m} {a}: fragment not found in order: {frag}")
                break
            pos = found + len(frag)
        for sym in re.findall(r"`([^`]+)`", symbols):
            bare = sym.split(".")[-1]
            if bare not in source:
                fail(f"dictionary {sym}: name not found at {m} {a}–{b or a}")

    # 3. identifiers occur in some cited range
    cited_text = "\n".join(span(texts, *c) for c in set(cites))
    idents = sorted(set(IDENT.findall(body)))
    for ident in idents:
        if ident not in cited_text:
            fail(f"identifier {ident} does not occur in any cited range")

    # 4. hygiene on added lines
    for label, pattern in HYGIENE:
        for line in added:
            if pattern.search(line):
                fail(f"hygiene ({label}): {line[:80]}")

    distinct = len(set(cites))
    print(f"citations: {len(cites)} occurrences, {distinct} distinct ranges, {len(PLAIN)} plain line refs")
    print(f"dictionary rows: {rows}; identifiers: {len(idents)}; modules: {len(texts)}")
    print(f"mismatches: {len(failures)}")
    for f in failures:
        print("  " + f)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
