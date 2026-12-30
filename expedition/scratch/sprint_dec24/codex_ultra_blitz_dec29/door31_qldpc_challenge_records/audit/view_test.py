"""Check the local review interface against every exact routing file."""

from playwright.sync_api import sync_playwright
from pathlib import Path
import json
import os

base = Path(__file__).resolve().parent.parent


def require(v, label):
    if not v:
        raise ValueError(label)


with sync_playwright() as playwright:
    browser = playwright.chromium.launch(
        executable_path="/usr/bin/chromium",
        headless=True,
        args=["--disable-gpu", "--disable-background-networking"],
    )
    page = browser.new_page(viewport={"width": 1100, "height": 930})
    errors = []
    page.on("pageerror", lambda e: errors.append(str(e)))
    page.goto((base / "schedules.html").as_uri())
    page.screenshot(path=str(base / "audit/view.png"))
    require(page.locator("#codes button").count() == 6, "codes")
    for i in range(6):
        page.locator("#codes button").nth(i).click()
        slug = page.evaluate("curr.slug")
        a = json.loads((base / "routing" / f"{slug}.json").read_text())
        edges = {(j, q): p for p, layer in enumerate(a["edges"]) for j, q in layer}
        f = int(a["flags"])
        expected = {
            (j, q, t + f, edges[j, q])
            for t, layer in enumerate(a["schedule"])
            for j, q in layer
        }
        if f:
            for j in range(len(a["row_weights"])):
                for t in (0, len(a["schedule"]) + 1):
                    expected.add((j, -j - 1, t, 0))
        actual = page.locator("td[data-wire]").evaluate_all(
            "cells=>cells.map(c=>[c.parentNode.sectionRowIndex,+c.dataset.site,+c.dataset.slot,+c.dataset.wire])"
        )
        require(
            len(actual) == len(expected) and set(map(tuple, actual)) == expected, slug
        )
        page.locator("#slots button").first.click()
        require(
            page.locator("td.hot").count() == sum(t == 0 for j, q, t, p in expected),
            "slot",
        )
        page.locator("#site").select_option("0")
        require(
            page.locator("td.hot").count() == sum(q == 0 for j, q, t, p in expected),
            "site",
        )
        page.locator("#clear").click()
        require(page.locator("td.hot").count() == 0, "reset")
        print(slug, len(actual), "CNOTs, selected slot, selected site, reset OK")
    page.set_viewport_size({"width": 390, "height": 844})
    page.locator("#codes button").nth(1).click()
    require(
        page.evaluate("document.documentElement.scrollWidth<=innerWidth"),
        "mobile width",
    )
    require(not errors, errors)
    browser.close()
