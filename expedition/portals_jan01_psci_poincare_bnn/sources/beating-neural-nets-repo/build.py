"""Build the bilingual article with its appendix and an explicit set of public downloads."""

import argparse
import base64
import csv
import json
import shutil
from datetime import date
from html import escape
from pathlib import Path

import markdown
from bs4 import BeautifulSoup

ROOT = Path(__file__).resolve().parent
SITE = ROOT / "_site"
URL = "https://trinkle23897.github.io/beating-neural-nets/"
POST = "Beating Neural Nets with Code"
DATE = date(2026, 12, 24)
ARTICLE = (
    "hl",
    "why-nn",
    "evidence",
    "control",
    "imagenet",
    "imagenet-policy",
    "overfit",
    "go",
    "thoughts",
    "agi",
    "llms",
    "robotics",
    "rsi",
    "disclaimer",
    "acknowledgments",
    "citation",
    "appendix",
    "appendix-prompts",
    "appendix-download",
    "appendix-verify",
    "appendix-control",
    "appendix-atari",
    "appendix-mujoco",
    "appendix-unitree",
    "appendix-imagenet",
    "appendix-inference",
    "appendix-training",
    "appendix-beyond-imagenet",
    "appendix-go",
    "appendix-matches",
    "appendix-elo",
    "appendix-refit",
    "appendix-cifar100",
    "comments",
)
# Preserve downloads and section links shared before the directory renames.
PREVIOUS_DIRS = {
    "vision": "imagenet",
    "cv": "four-cv-tasks",
    "beyond-imagenet": "four-cv-tasks",
}
SHARE_CARD = "figures/code-vs-nets-card.jpeg"
DIAGRAM = "figures/imagenet-policy.webp"
GO_CHART = "figures/go19-pachi.png"
ELO_CHART = "figures/go19-elo.png"
FIGURES = {
    "figures/code-vs-nets.jpeg": (1817, 866),
    DIAGRAM: (1774, 887),
    GO_CHART: (2200, 1302),
    ELO_CHART: (2200, 1397),
    "figures/code-grows-code.webp": (1817, 866),
    "figures/cifar100-bytes.png": (928, 642),
    "figures/cifar100-vs-nn.png": (800, 660),
    "cifar100/no-imports/results/published.svg": (1800, 1080),
    SHARE_CARD: (1774, 887),
}
PUBLIC = (
    *FIGURES,
    "figures/cifar100-bytes.svg",
    "figures/cifar100-vs-nn.svg",
    "figures/breakout.mp4",
    "figures/breakout.png",
    "figures/pen-spin.mp4",
    "figures/pen-spin.jpg",
    "prompts/go/API.md",
    "prompts/go/prompt.txt",
    "prompts/go/skill.md",
    "prompts/imagenet/6.2/prompt.txt",
    "prompts/imagenet/6.2/task.md",
    "prompts/imagenet/6.3/base.md",
    "prompts/imagenet/6.3/extended.md",
    "prompts/imagenet/6.3/lbg.md",
    "prompts/imagenet/6.3/mac.md",
    "prompts/imagenet/6.3/original/explore-policy/SKILL.md",
    "prompts/imagenet/6.3/revised.md",
    "prompts/imagenet/6.3/revised/explore-policy/SKILL.md",
    "prompts/imagenet/6.3/round-1/task.md",
    "prompts/imagenet/6.3/round-2/task.md",
    "prompts/imagenet/6.3/seed.md",
    "prompts/unitree/prompt.txt",
    "prompts/unitree/followup.txt",
    "prompts/unitree/TASK.md",
    "prompts/unitree/arena.py",
    "prompts/unitree/requirements.txt",
    "prompts/unitree/prepare.py",
    "results/atari57.csv",
    "results/atari-openings.csv",
    "results/mujoco11.csv",
    "results/mujoco-episodes.csv",
    "results/halfcheetah.csv",
    "unitree/365b.py",
    "unitree/365b-thick.py",
    "unitree/eval.py",
    "results/go.csv",
    "results/go-direct.csv",
    "results/go-elo.csv",
    "go/leela.csv.gz",
    "go/elo.py",
    "four-cv-tasks/scores.csv",
    "cifar100/README.md",
    "cifar100/compact/70-fast.py",
    "cifar100/compact/70.py",
    "cifar100/compact/75-fast.py",
    "cifar100/compact/75.py",
    "cifar100/compact/81.py",
    "cifar100/compact/single.py",
    "cifar100/compact/tiny.py",
    "cifar100/evaluate.py",
    "cifar100/freeze.py",
    "cifar100/min70.py",
    "cifar100/no-imports/results/payloads.tsv",
    "cifar100/no-imports/results/predictions.csv.gz",
    "cifar100/one.py",
    "cifar100/options/fast.py",
    "cifar100/options/lowmem.py",
    "cifar100/options/tiny.py",
    "cifar100/predictions.csv.gz",
    "cifar100/solve.py",
    "cifar100/sources.csv",
    "cifar100/two.py",
    "cifar100/val/75.py",
    "results/torchvision.csv.gz",
    "imagenet/6.3/evaluation/classes.csv",
    *(f"imagenet/{v}/evaluation/valid.csv.gz" for v in ("6.2", "6.3")),
    *(
        f"go/{v}/{stage}.csv.gz"
        for v in ("6.2", "6.3")
        for stage in ("cold", "endpoint")
    ),
)


def parse(md):
    html = markdown.markdown(
        md, extensions=["tables", "fenced_code", "sane_lists", "md_in_html"]
    )
    return BeautifulSoup(html, "html.parser")


def render(language, layout):
    zh = language == "zh"
    article = "beating-neural-nets.md" if zh else "beating-neural-nets.en.md"
    guide = "REPRODUCE.zh.md" if zh else "REPRODUCE.md"
    label = "评论" if zh else "Comments"
    hint = "启用 JavaScript 查看评论。" if zh else "Enable JavaScript to view comments."
    doc = parse(
        (ROOT / article).read_text()
        + f'\n\n## {label}\n\n<div class="comments" lang="{language}">'
        + f'<div role="status"><noscript>{hint}</noscript></div></div>'
    )

    # GitHub readers get a Markdown link. On the blog its contents follow the heading.
    link = doc.select_one(f'h2 > a[href="{guide}"]')
    appendix = parse((ROOT / guide).read_text())
    appendix.h1.decompose()

    # The repository and both editions share one list of policy links and commands.
    env = parse((ROOT / "env/README.md").read_text())
    tasks = env.find("h2", string="MuJoCo").find_next("table")
    scores = doc.find("th", string="MuJoCo v5").find_parent("table")
    for policy in tasks.select("td:first-child a"):
        name = policy.get_text().removesuffix("-v5")
        cell = scores.find("td", string=name)
        cell.string.wrap(doc.new_tag("a", href=policy["href"]))
    if zh:
        task, command = tasks.find_all("th")
        task.string, command.string = "策略源码", "单项复现命令"
    appendix.select_one('a[href="env/README.md#mujoco"]').parent.replace_with(tasks)

    for heading in appendix.find_all("h3"):
        heading.name = "h4"
    for number, heading in enumerate(appendix.find_all("h2"), 1):
        heading.name = "h3"
        heading.insert(0, f"A.{number} ")
    link.parent.insert_after(appendix)
    link.unwrap()

    title = doc.h1
    byline = doc.select_one(
        'h1 + blockquote:has(a[href="https://trinkle23897.github.io/cv/"])'
    )
    if byline:
        byline.decompose()
    title.extract()
    items = []
    sections = doc.find_all(["h2", "h3", "h4"])
    for slug, heading in zip(ARTICLE, sections, strict=True):
        name = heading.get_text()
        ident = language + "-" + slug
        heading["id"] = ident
        anchor = doc.new_tag(
            "a", href="#" + ident, attrs={"class": "section-link", "aria-label": name}
        )
        if slug == "appendix":
            anchor["id"] = language + "-reproduce"
        anchor.string = "#"
        heading.insert(0, anchor)
        if slug.startswith("appendix-") and heading.name == "h4":
            continue
        items.append(
            f'<li class="toc-level-{heading.name[-1]}"><a href="#{ident}">{escape(name)}</a></li>'
        )
    for table in doc.find_all("table"):
        table.wrap(
            doc.new_tag(
                "div",
                attrs={
                    "class": "table-scroll",
                    "tabindex": "0",
                    "role": "region",
                    "aria-label": table.th.get_text(" ", strip=True),
                },
            )
        )
        for th in table.select("thead th"):
            th["scope"] = "col"
    for a in doc.select("a[href]"):
        href = a["href"]
        if href.startswith(URL):
            a["href"] = href[len(URL) :] or "index.html"
        if a["href"].endswith((".csv", ".csv.gz")):
            a["download"] = ""
    for img in doc.find_all("img"):
        path = img["src"]
        img["width"], img["height"] = map(str, FIGURES[path])
        data = base64.b64encode((ROOT / path).read_bytes()).decode()
        ext = Path(path).suffix[1:]
        subtype = "svg+xml" if ext == "svg" else ext
        img["src"] = f"data:image/{subtype};base64,{data}"
        if img.parent.get("href", "").endswith(".svg"):
            continue
        if path not in (GO_CHART, ELO_CHART):
            img["class"] = "sketch"
            if path == DIAGRAM:
                img.parent["class"] = "diagram"
            continue
        figure = BeautifulSoup(
            (ROOT / "site/go-chart.html").read_text(), "html.parser"
        ).figure
        img.parent.replace_with(figure)
        figure.insert(0, img)
        metric = "elo" if path == ELO_CHART else "wins"
        figure["data-metric"] = metric
        if metric == "elo":
            legend = figure.select_one(".go-key").extract()
            figure.select_one(".go-test").replace_with(legend)
            figure["id"] = language + "-go-elo"
            figure.select_one(".go-header span").string = "· Elo"
            figure.figcaption.string = (
                "曲线按最近 10 轮估分，全负或全胜时留空。图例里的分数来自终版独立测试和 6.3 Astra 裸下的战绩。"
                if zh
                else "Curves use the last 10 iterations, with gaps for all wins or all losses. The legend shows the selected policies’ held-out ratings and 6.3 Astra’s direct rating."
            )
            continue
        figure.figcaption.string = (
            "浅色线是每轮 32 盘的胜率，粗线是最近 10 轮的均值。点对手名切换，点曲线看胜局数。"
            if zh
            else "Faint lines show 32-game rounds. Bold lines average the last 10 rounds. Pick an opponent, then tap or hover for wins."
        )
    words = sum(
        1 if w.isascii() else len(w) for w in doc.get_text(" ", strip=True).split()
    )
    minutes = max(1, (words + 499) // 500 if zh else (words + 249) // 250)
    read_time = f"约 {minutes} 分钟" if zh else f"{minutes} min read"
    switch = (
        '<a class="switch-language" href="#en" lang="en">English</a>'
        if zh
        else '<a class="switch-language" href="#zh" lang="zh-CN">中文</a>'
    )
    return layout.format(
        lang=language,
        locale="zh-CN" if zh else "en",
        heading=title,
        date=DATE,
        read_time=read_time,
        views="次阅读" if zh else "views",
        contents="文章目录" if zh else "Contents",
        skip="跳到正文 ↓" if zh else "Skip to text ↓",
        switch=switch,
        items="\n".join(items),
        body=doc,
    )


def go_results():
    def read(name):
        with (ROOT / "results" / name).open() as f:
            return list(csv.DictReader(f))

    def values(row):
        return {
            "wins": int(row["wins"]),
            "games": int(row["games"]),
            "elo": int(row["elo"]) if row.get("elo") else None,
        }

    players = ("6.3 Astra", "6.2 Astra")
    scores = read("go-elo.csv")

    def panels(rows, direct, stage, field):
        rounds = {
            (r["opponent"], r["author"], int(r["round"])): values(r)[field]
            for r in rows
            if r["evaluation"] == stage
        }
        final = {
            (r["opponent"], r["author"]): values(r)
            for r in rows
            if r["evaluation"] == "held_out" and r["round"] == "300"
        }
        return {
            name: {
                "direct": direct[name],
                "series": [
                    {
                        "values": [rounds[name, author, n] for n in range(301)],
                        "test": final[name, author],
                    }
                    for author in players
                ],
            }
            for name in direct
        }

    direct = {r["opponent"]: values(r) for r in read("go-direct.csv")}
    elo = {r["opponent"]: values(r) for r in scores if r["evaluation"] == "direct"}
    return {
        "wins": panels(read("go.csv"), direct, "development", "wins"),
        "elo": panels(
            scores, {"All three": elo["All three"], **elo}, "trailing_10", "elo"
        ),
        "opponentElo": {
            r["opponent"]: int(r["opponent_elo"])
            for r in scores
            if r["evaluation"] in ("calibration", "direct") and r["opponent_elo"]
        },
    }


def generate(dest):
    folder = ROOT / "site"
    width, height = FIGURES[SHARE_CARD]
    before, layout, after = (
        (folder / "template.html").read_text().split("<!-- article -->")
    )
    values = {
        "META": (folder / "social.html").read_text().strip(),
        "LANG": "en",
        "TITLE": POST,
        "DESCRIPTION": "No neural nets. Nearly 10 points ahead of AlexNet on ImageNet.",
        "URL": URL,
        "IMAGE": URL + SHARE_CARD,
        "IMAGE_WIDTH": str(width),
        "IMAGE_HEIGHT": str(height),
        "IMAGE_ALT": "A smiling piece of code punches AlexNet and kicks Deep RL in one move.",
        "STYLE": (folder / "style.css").read_text()
        + "\n"
        + (folder / "comments.css").read_text(),
        "EXTRA": (
            '<script type="application/json" id="rounds">'
            + json.dumps(go_results(), separators=(",", ":"))
            + "</script>"
        ),
        "SCRIPT": (folder / "chart.js").read_text()
        + "\n"
        + (folder / "comments.js").read_text(),
    }
    template = before + "__ARTICLES__" + after
    values["ARTICLES"] = "".join(render(lang, layout) for lang in ("en", "zh"))
    for key, value in values.items():
        template = template.replace("__" + key + "__", value)
    (dest / "index.html").write_text(template)


def redirect_guide(dest):
    # Only Pages needs the old URL. Keep its language and deep links intact.
    sections = {
        slug.removeprefix("appendix-"): slug
        for slug in ARTICLE
        if slug.startswith("appendix-")
    }
    sections.update(vision=sections["imagenet"], cv=sections["beyond-imagenet"])
    (dest / "reproduce.html").write_text(f"""<!doctype html>
<meta charset="utf-8">
<title>{POST} · Appendix</title>
<link rel="canonical" href="{URL}">
<script>
const sections = {json.dumps(sections)}
const [, lang, part] = location.hash.match(/^#(zh|en)(?:-([a-z0-9-]+))?$/) || []
let preferred = navigator.language.startsWith('zh') ? 'zh' : 'en'
try {{
  const saved = localStorage.getItem('blog-language')
  if (saved === 'en' || saved === 'zh') preferred = saved
}} catch {{}}
const target = Object.hasOwn(sections, part) ? sections[part] : 'appendix'
location.replace('./' + location.search + '#' + (lang || preferred) + '-' + target)
</script>
<a href="./#en-appendix">Appendix</a> · <a href="./#zh-appendix">附录</a>
""")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--publish",
        action="store_true",
        help="Assemble the Pages artifact in a fresh _site",
    )
    args = p.parse_args()
    dest = SITE if args.publish else ROOT
    if args.publish:
        SITE.mkdir()
        for path in PUBLIC:
            (dest / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / path, dest / path)
        for previous, current in PREVIOUS_DIRS.items():
            shutil.copytree(dest / current, dest / previous)
        redirect_guide(dest)
    generate(dest)


if __name__ == "__main__":
    main()
