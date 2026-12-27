#!/usr/bin/env python3
"""Build and verify the math0 inline figures, and export their readable prose.

Run with the site's Python requirements. --browser also needs Playwright and Chromium.
"""
import argparse
from collections import Counter
from functools import partial
from html.parser import HTMLParser
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
import json
import os
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from threading import Thread

HERE = Path(__file__).resolve().parent
DEFAULT_ROOT = HERE / "math0_inline_visuals_wt"
BASE = "origin/content/blog-eim1-bronze-dial-and-other-artifacts"
FIGURE = re.compile(r"^:::figure (\d+) ([a-z0-9-]+)\b", re.M)
HYGIENE = re.compile(r"—|/home/|\b(?:Track S[\w-]+|EXP-Q[\w-]+|KG-[\w-]+|SOP-[\w-]+|CS-[\w-]+|LPI-[\w-]+|AUDIT-[\w-]+|Portal 8\d{2})|#87\d{2}")
BLOCKS = {
    "article", "blockquote", "dd", "details", "div", "dl", "dt", "figcaption",
    "figure", "h1", "h2", "h3", "h4", "header", "li", "ol", "p", "pre", "section",
    "summary", "table", "tbody", "td", "th", "thead", "tr", "ul",
}
VOID = {"area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "source", "wbr"}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


class Post(HTMLParser):
    """Read the title, summary and article, along with figure and anchor structure."""
    def __init__(self, source, *, static=False):
        super().__init__(convert_charrefs=True)
        self.static = static
        self.stack = []
        self.ids = Counter()
        self.sources = []
        self.figures = []
        self.targets = []
        self.links = []
        self.aria = []
        self.prose = []
        self.heading = ""
        self.feed(source)
        self.close()
        require(not self.stack, f"unclosed elements {self.stack}")

    def within(self, tag):
        return any(el == tag for el, _ in self.stack)

    def reading(self):
        return (self.within("article") or any(
            el == "header" and attrs.get("id" if self.static else "class") == ("top" if self.static else "post-head")
            for el, attrs in self.stack
        )) and not any(el in {"script", "style", "svg"} for el, _ in self.stack)

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if tag not in VOID:
            self.stack.append((tag, attrs))
        if "id" in attrs:
            self.ids[attrs["id"]] += 1
        if tag == "script" and "src" in attrs:
            self.sources.append(attrs["src"])
        if (tag == "section" and self.static) or (tag in {"h2", "h3"} and self.within("article") and not self.within("figure")):
            self.heading = attrs.get("id") or self.heading

        if tag == "figure":
            ident = attrs.get("id")
            require(self.within("article") and "inline-interactive-figure" in attrs.get("class", "").split(),
                    f"figure {ident} is outside the article")
            require(any(target == ident and section == self.heading for target, section in self.targets),
                    f"{ident} has no preceding reference in {self.heading or 'the introduction'}")
            self.figures.append((ident, attrs.get("data-visual"), self.heading, False))
        if tag in {"canvas", "svg"} and self.within("figure") and attrs.get("aria-label"):
            ident, name, section, _ = self.figures[-1]
            self.figures[-1] = (ident, name, section, True)

        if self.reading():
            if tag in BLOCKS:
                self.prose.append(None)
            if tag == "a":
                link = attrs.get("href", "")
                if link.startswith("#") and not self.within("figure") and "anchor" not in attrs.get("class", "").split():
                    self.targets.append((link[1:], self.heading))
                if link.startswith(("https://", "http://")):
                    self.links.append(link)
            for key in ("alt", "title", "aria-label"):
                if attrs.get(key):
                    self.aria.append(attrs[key])

    def handle_endtag(self, tag):
        if tag in VOID:
            return
        require(self.stack and self.stack[-1][0] == tag, f"unexpected closing tag {tag} at {self.getpos()}")
        if tag in BLOCKS and self.reading():
            self.prose.append(None)
        self.stack.pop()

    def handle_data(self, data):
        if self.reading():
            self.prose.append(data)

    def paragraphs(self):
        text = "".join("\0" if part is None else part for part in self.prose)
        return [" ".join(part.split()) for part in text.split("\0") if part.strip()]

    def write_prose(self, path):
        path.write_text("\n\n".join(self.paragraphs() + self.aria + self.links) + "\n", encoding="utf-8")


def static_checks(root, site, prose_dir):
    entries = []
    metadata = {p["slug"]: p for p in json.loads((site / "blog/posts.json").read_text())}
    for path in sorted((root / "content/blog").glob("[0-9]*.md")):
        source = path.read_text()
        number = path.name[:2]
        slug = re.search(r"^slug:\s*(\S+)$", source, re.M)[1]
        require(slug in metadata, f"missing index entry for {path.name}")
        base = subprocess.check_output(["git", "show", f"{BASE}:content/blog/{path.name}"], cwd=root, text=True)
        expected = FIGURE.findall(source)
        require(expected[:len(FIGURE.findall(base))] == FIGURE.findall(base), f"old figure IDs moved or removed in {path.name}")
        page = site / "blog" / slug / "index.html"
        html = page.read_text()
        require(not HYGIENE.search(source) and not HYGIENE.search(html), f"prose leak in {path.name}")
        post = Post(html)
        require(all(count == 1 for count in post.ids.values()), f"duplicate id in {path.name}")
        require([(ident, name) for ident, name, _, _ in post.figures] ==
                [(f"figure-{idx}", name) for idx, name in expected], f"figure markup differs in {path.name}")
        require(all(label for _, _, _, label in post.figures), f"a canvas has no accessible label in {path.name}")
        for name in {name for _, name in expected}:
            module = site / "js/heroes" / f"{name}.js"
            require(module.is_file() and f'M0H.figure("{name}"' in module.read_text(), f"no registration for {name}")
            require(post.sources.count(f"../../js/heroes/{name}.js") == 1, f"script count for {name} in {slug}")
        post.write_prose(prose_dir / f"{number}.txt")
        entries.append((number, f"/blog/{slug}/", len(expected)))

    html = (site / "curvature-rigidity/index.html").read_text()
    require(not HYGIENE.search(html), "prose leak in curvature-rigidity")
    post = Post(html, static=True)
    require(all(count == 1 for count in post.ids.values()), "duplicate id in curvature-rigidity")
    require([(ident, section, label) for ident, _, section, label in post.figures] ==
            [("explorer", "master-law", True), ("spine", "foundation", True)], "curvature figure placement")
    post.write_prose(prose_dir / "curvature-rigidity.txt")
    entries.append(("curvature-rigidity", "/curvature-rigidity/", 2))
    print("HTML, accessible figures, section anchors and module references PASS", flush=True)
    for name, _, count in entries:
        print(f"{name}: {count} inline", flush=True)
    return entries


class QuietHandler(SimpleHTTPRequestHandler):
    def log_message(self, *_):
        pass


def browser_checks(site, entries, chromium):
    from playwright.sync_api import sync_playwright

    handler = partial(QuietHandler, directory=site)
    with ThreadingHTTPServer(("127.0.0.1", 0), handler) as server, sync_playwright() as playwright:
        Thread(target=server.serve_forever, daemon=True).start()
        base_url = f"http://127.0.0.1:{server.server_port}"
        browser = playwright.chromium.launch(
            executable_path=chromium, args=["--disable-gpu", "--disable-dev-shm-usage"]
        )
        for width, height in ((1280, 900), (390, 844)):
            context = browser.new_context(viewport={"width": width, "height": height}, reduced_motion="reduce",
                                          ignore_https_errors=True, has_touch=width < 500,
                                          device_scale_factor=2 if width < 500 else 1)
            page = context.new_page()
            page.set_default_timeout(15_000)
            errors = []
            page.on("console", lambda item: errors.append(item.text) if item.type == "error" else None)
            page.on("pageerror", lambda error: errors.append(str(error)))
            page.add_init_script('''
                localStorage.setItem("m0-plain", "1");
                const getContext = HTMLCanvasElement.prototype.getContext;
                window.figureContexts = new Set();
                HTMLCanvasElement.prototype.getContext = function (...args) {
                    if (this.closest(".blog-inline-figure")) window.figureContexts.add(this);
                    return getContext.apply(this, args);
                };
            ''')
            for name, url, count in entries:
                page.goto(base_url + url, wait_until="domcontentloaded")
                page.wait_for_function("Boolean(window.katex)")
                if name == "curvature-rigidity":
                    require(page.locator("#spine-svg .node").count() == 0, "the spine initialised off screen")
                    require(page.locator("#ex-svg .curve").count() == 0, "the explorer initialised in the header")
                    page.locator("[data-tripod]").click()
                    require(page.locator("#ro-q").inner_text() == "−3.000", "first tripod link")
                    page.locator("#explorer .switch").click()
                    page.wait_for_function("Boolean(document.querySelector('#ex-svg .curve'))")
                    page.locator("#spine").scroll_into_view_if_needed()
                    page.locator("#spine-svg .node").first.wait_for()
                    page.locator("#spine-svg .node").first.click()
                    require(page.locator("#spine-detail h4").is_visible(), "dependency inspector control")
                else:
                    page.wait_for_function("(n) => window.M0H?.live.length === n", arg=count)
                    require(page.evaluate("figureContexts.size") < count, f"eager canvases on {name}")
                    peak = 0
                    for n in range(1, count + 1):
                        fig = page.locator(f"#figure-{n}")
                        fig.evaluate("(el) => window.scrollTo(0, el.getBoundingClientRect().top + scrollY - 78)")
                        page.wait_for_function(
                            "(id) => { const f = document.querySelector(id); return f.querySelector('canvas').width > 1 && f.querySelector('.fig-read').textContent.length > 0; }",
                            arg=f"#figure-{n}",
                        )
                        require(fig.evaluate("(el) => el.scrollWidth <= el.clientWidth + 2"), f"figure {name}/{n} overflows")
                        peak = max(peak, page.locator(".fig-frame canvas:not([width='1'])").count())
                    require(page.evaluate("figureContexts.size") == count, f"a canvas did not start on {name}")
                    require(peak <= 5, f"too many canvas buffers ({peak}) near the viewport on {name}")
                    if name == "05":
                        for n, label, result in ((40, "Spatial XOR", "1.8889"), (43, "Periodic quadrature", "0.015185")):
                            figure = page.locator(f"#figure-{n}")
                            figure.get_by_role("button", name=label).click()
                            require(result in figure.locator(".fig-read").inner_text(), f"figure {n} control result")
                        require(page.locator("#figure-43 input:visible").count() == 1, "only the active view's slider is visible")
                        page.locator("#figure-42").evaluate("(el) => el.scrollIntoView()")
                        wick = page.locator("#figure-42 input")
                        wick.fill("0.01")
                        wick.press("ArrowLeft")
                        require(wick.input_value() == "0", "Wick slider keyboard control")
                        require("1.00000000" in page.locator("#figure-42 .fig-read").inner_text(), "Wick slider at zero")
                        page.locator("#figure-41").evaluate("(el) => el.scrollIntoView()")
                        page.locator("#figure-41 input").fill("89")
                        require("4400.50" in page.locator("#figure-41 .fig-read").inner_text(), "rolling slack crossover")
                require(page.evaluate("document.documentElement.scrollWidth <= innerWidth + 2"), f"page overflow on {name} at {width}px")
                require(page.locator(".katex-error").count() == 0, f"invalid KaTeX on {name}")
                receipt = f", peak {peak} canvas buffers" if name != "curvature-rigidity" else ""
                print(f"Chromium {width}px {name}: {count} figures, controls and layout PASS{receipt}", flush=True)
            # Confirm the real viewport, rather than the preload margin, controls animation.
            page.emulate_media(reduced_motion="no-preference")
            _, eim1, _ = next(entry for entry in entries if entry[0] == "05")
            page.goto(base_url + eim1 + "#figure-1", wait_until="domcontentloaded")
            page.wait_for_function("M0H.live.find(f => f.fig.id === 'figure-1').time > 0.05")
            page.locator("#figure-43").evaluate("(el) => el.scrollIntoView()")
            page.wait_for_function("document.querySelector('#figure-1 canvas').width === 1 && !M0H.live.some(f => f.running)")
            require(not errors, f"Chromium {width}px errors: {errors}")
            context.close()
        browser.close()
        server.shutdown()
    print("Chromium: 0 console errors and 0 uncaught exceptions", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=DEFAULT_ROOT)
    parser.add_argument("--prose-dir", type=Path, required=True)
    parser.add_argument("--browser", action="store_true")
    parser.add_argument("--chromium", default="/usr/bin/chromium")
    args = parser.parse_args()
    os.environ["CUDA_VISIBLE_DEVICES"] = ""
    args.prose_dir.mkdir(parents=True, exist_ok=True)
    root = args.root.resolve()
    with TemporaryDirectory(prefix="math0-inline-site-") as directory:
        site = Path(directory)
        for source in (root / "site").iterdir():
            if source.name != "blog":
                (site / source.name).symlink_to(source, target_is_directory=source.is_dir())
        blog = site / "blog"
        blog.mkdir()
        (blog / "blog.css").symlink_to(root / "site/blog/blog.css")
        subprocess.run([sys.executable, str(root / "scripts/build_blog.py"), "--out", str(blog)],
                       cwd=root, check=True)
        entries = static_checks(root, site, args.prose_dir)
        if args.browser:
            browser_checks(site, entries, args.chromium)


if __name__ == "__main__":
    main()
