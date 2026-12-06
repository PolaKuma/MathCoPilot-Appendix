#!/usr/bin/env python3
"""Build the appendix navigation and preserve links to moved DG modules."""

from __future__ import annotations

import argparse
from html import escape
import json
from pathlib import Path
import re


MODULE_LIST = '<div class="module_list">'
NAV_TAG = re.compile(r"</?(?:div|details)\b[^>]*>")
MODULE_PATH = re.compile(r'(?:data-path|href)="\./([^"#]+)\.html"')
EMPTY_LEAF = re.compile(
    r'<details class="nav_sect" data-path="(?P<path>[^"]+)">'
    r"<summary>(?P<label>[^<]+) "
    r'\(<a href="(?P=path)">file</a>\)</summary></details>'
)
LAYOUT_ID = 'id="mathcopilot-library"'
MOVED_MODULES = {
    "Exp1Core": "Exp1/Method/Core",
    "Exp1Norm": "Exp1/Method/Norm",
    "Exp1Projection": "Exp1/Method/Projection",
    "Exp1Differentiation": "Exp1/Method/Differentiation",
    "Exp1Energy": "Exp1/Method/Energy",
    "Exp1GlobalL2": "Exp1/Estimates/GlobalL2",
    "Exp1ProjectionApproximation": "Exp1/Estimates/ProjectionApproximation",
    "Exp1SobolevSpace": "Exp1/Estimates/SobolevSpace",
    "Exp2AffineMeasure": "Exp2/Projection/AffineMeasure",
    "Exp2Core": "Exp2/Projection/Moments",
    "Exp2FiniteCoordinates": "Exp2/Projection/FiniteCoordinates",
    "Exp2ErrorBound": "Exp2/Projection/Boundedness",
    "Exp2BHProbe": "Exp2/Projection/BrambleHilbert",
    "Exp2SourceStatements": "Exp2/Projection/SourceStatements",
    "Exp2BoundedProbe": "Exp2/Sobolev/TraceBump",
    "Exp2BoundedProof": "Exp2/Sobolev/TestPrimitive",
    "Exp2Trace": "Exp2/Sobolev/WeakPrimitive",
    "Exp2NormProbe": "Exp2/Sobolev/L2Norm",
    "Exp2TraceBoundProbe": "Exp2/Sobolev/TraceBound",
    "Exp2StandardSobolev": "Exp2/Sobolev/StandardSpace",
}


def direct_link(path: str, label: str) -> str:
    return f'<div class="nav_link"><a href="./{escape(path)}">{escape(label)}</a></div>'


def group(section: str, label: str, children: str, *, expanded: bool = False) -> str:
    state = " open" if expanded else ""
    return (
        f'<details class="nav_sect" data-path="appendix-{section}"{state}>'
        f"<summary>{label}</summary>{children}</details>"
    )


def top_level_modules(html: str) -> tuple[list[str], int, int]:
    start = html.index(MODULE_LIST) + len(MODULE_LIST)
    depth = 0
    children = []
    first = start
    for tag in NAV_TAG.finditer(html, start):
        if tag.group().startswith("</"):
            if depth == 0:
                return children, start, tag.start()
            depth -= 1
            if depth == 0:
                children.append(html[first:tag.end()])
        else:
            if depth == 0:
                first = tag.start()
            depth += 1
    raise ValueError("Incomplete doc-gen4 module list")


def dg_links(docs: Path) -> dict[str, list[tuple[str, str]]]:
    if (docs / "Exp1/Estimates/SobolevSpace.html").is_file():
        return {
            "Exp1": [
                ("Exp1/Estimates/SobolevSpace.html#Exp1.sobolev_global_main_theorem_DGSpace",
                 "Verified fixed-time estimate"),
                ("Exp1/Estimates/SobolevSpace.html#Exp1.theorem1AsStated",
                 "Theorem 1 as printed"),
                ("Exp1/Estimates/ProjectionApproximation.html#Exp1.projectionEstimate6",
                 "Projection estimate (6)"),
                ("Exp1/Method/Energy.html#Exp1.discrete_error_gronwall", "Gronwall estimate"),
            ],
            "Exp2": [
                ("Exp2/Sobolev/StandardSpace.html#Exp2.standard_main_theorem",
                 "Gauss–Radau approximation"),
                ("Exp2/Projection/SourceStatements.html#Exp2.standardGaussRadau_moment_and_trace",
                 "Projection moments and trace"),
            ],
        }
    return {
        "Exp1": [("Exp1.html#Exp1.main_theorem", "Upwind DG error estimate")],
        "Exp2": [("Exp2.html#Exp2.main_theorem", "Gauss–Radau approximation")],
    }


def organise_navbar(navbar: Path) -> None:
    html = navbar.read_text(encoding="utf-8")
    if LAYOUT_ID in html:
        return

    children, start, end = top_level_modules(html)
    entries = {}
    old_dg = []
    for child in children:
        if 'id="mathcopilot-dg"' in child or "<summary>DG</summary>" in child:
            old_dg.append(child)
            continue
        path = MODULE_PATH.search(child)
        if path is None:
            raise ValueError(f"Cannot identify doc-gen4 module entry: {child[:160]}")
        entries[path[1]] = EMPTY_LEAF.sub(
            lambda m: f'<div class="nav_link"><a href="{m["path"]}">{m["label"]}</a></div>',
            child,
        )

    links = dg_links(navbar.parent)
    hierarchical = (navbar.parent / "Exp1/Estimates/SobolevSpace.html").is_file()
    dg = []
    for module, label in (("Exp1", "DG-1 · Upwind method"), ("Exp2", "DG-2 · Gauss–Radau")):
        curated = "".join(direct_link(path, name) for path, name in links[module])
        modules = entries.pop(module, "")
        for old in MOVED_MODULES:
            if old.startswith(module):
                legacy = entries.pop(old, "")
                if not hierarchical:
                    modules += legacy
        if modules.startswith("<details"):
            curated += modules.replace(f"<summary>{module}", "<summary>Modules", 1)
        elif modules:
            curated += group(module + "-modules", "Modules", modules)
        dg.append(group(module, label, curated, expanded=True))
    for module, label in (("DGFoundation", "Shared foundations"), ("DGVerification", "Verification")):
        contents = entries.pop(module, "")
        if module == "DGVerification":
            compatibility = entries.pop("AuditExp1Exp2", "")
            if not contents:
                contents = compatibility
        if contents.startswith("<details"):
            dg.append(contents.replace(f"<summary>{module}", f"<summary>{label}", 1))
        elif contents:
            dg.append(group(module, label, contents))

    textbook = []
    if entries.pop("Textbook", ""):
        textbook.append(direct_link("Textbook.html", "Textbook overview"))
    for chapter in range(10):
        item = entries.pop(f"Chapter{chapter:02d}", "")
        textbook.append(item)
    for module, label in (
        ("TextbookFoundation", "Shared foundations"), ("MCMC", "Markov chains"),
        ("share", "Shared proof inputs"),
    ):
        contents = entries.pop(module, "")
        if contents.startswith("<details"):
            textbook.append(contents.replace(f"<summary>{module}", f"<summary>{label}", 1))
        elif contents:
            textbook.append(group(module, label, contents))

    sections = old_dg if old_dg and not hierarchical else [
        group("dg", "Discontinuous Galerkin", "".join(dg), expanded=True)
    ]
    if any(textbook):
        sections.append(group("textbook", "Ergodic Theory", "".join(textbook), expanded=True))
    if entries:
        sections.append(group("dependencies", "Dependencies", "".join(entries.values())))
    opening = '<div class="module_list" id="mathcopilot-library">'
    navbar.write_text(
        html[:start - len(MODULE_LIST)] + opening + "".join(sections) + html[end:],
        encoding="utf-8",
    )


def organise_index(index: Path) -> None:
    html = index.read_text(encoding="utf-8")
    if 'id="mathcopilot-index"' in html:
        return
    links = dg_links(index.parent)
    items = [
        (links["Exp1"][0][0], "DG-1 · Upwind method"),
        (links["Exp2"][0][0], "DG-2 · Gauss–Radau projection"),
    ]
    if (index.parent / "Textbook.html").is_file():
        items.append(("Textbook.html", "Ergodic Theory · Chapters 0–9"))
    links_html = "".join(
        f'<li><a href="./{escape(path)}">{escape(label)}</a></li>' for path, label in items
    )
    intro = f'<section id="mathcopilot-index"><h2>Formalizations</h2><ul>{links_html}</ul></section>'
    if "</main>" not in html:
        raise ValueError("Missing main element in doc-gen4 index")
    html = html.replace("Welcome to the documentation page ", "MathCoPilot Lean Appendix", 1)
    index.write_text(html.replace("</main>", intro + "</main>", 1), encoding="utf-8")


def write_redirects(docs: Path) -> None:
    for previous, current in MOVED_MODULES.items():
        target = f"./{current}.html"
        if not (docs / target).is_file():
            continue
        (docs / f"{previous}.html").write_text(
            '<!doctype html><html lang="en"><meta charset="utf-8"><title>Module moved</title>'
            f"<script>location.replace({json.dumps(target)} + location.search + location.hash);</script>"
            f'<noscript><meta http-equiv="refresh" content="0; url={escape(target)}"></noscript>'
            f'<p><a href="{escape(target)}">Open the module documentation</a></p></html>\n',
            encoding="utf-8",
        )


def update_declaration_colors(style: Path) -> None:
    css = style.read_text(encoding="utf-8")
    css = re.sub(
        r"--structure-and-inductive-color:\s*#[0-9A-Fa-f]{6};",
        "--structure-and-inductive-color: var(--def-color);",
        css,
    )
    css = re.sub(
        r"--structure-and-inductive-color-hsl-angle:\s*\d+;",
        "--structure-and-inductive-color-hsl-angle: var(--def-color-hsl-angle);",
        css,
    )
    style.write_text(css, encoding="utf-8")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("navbar", type=Path)
    parser.add_argument("--index", type=Path)
    parser.add_argument("--style", type=Path)
    args = parser.parse_args()

    organise_navbar(args.navbar)
    write_redirects(args.navbar.parent)
    if args.index is not None:
        organise_index(args.index)
    if args.style is not None:
        update_declaration_colors(args.style)


if __name__ == "__main__":
    main()
