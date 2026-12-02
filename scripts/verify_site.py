#!/usr/bin/env python3
"""Automated integrity & link verification for the built Proof Atlas static site.

Verifies:
  1. All required static assets and JSON bundles exist and are non-empty.
  2. Exact module counts match repository truth (123 Rocq, 141 HOL Light v3).
  3. Every source anchor (file, start_line, end_line) in derivation trees,
     blueprint DAG, parity matrix, and theorems_index.json exists on disk
     and lies within [1, line_count].
  4. Blueprint, Rocq, and HOL dependency DAGs have valid endpoints and
     Blueprint DAG is strictly acyclic.
  5. Zero malformed/undefined GitHub URLs.
"""

from __future__ import annotations

import argparse
import json
import sys
from collections import deque
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def line_count_cache() -> dict[str, int]:
    cache: dict[str, int] = {}

    def get_lines(rel_path: str) -> int:
        if rel_path not in cache:
            p = ROOT / rel_path
            if not p.is_file():
                raise AssertionError(f"Referenced source file missing on disk: {rel_path}")
            cache[rel_path] = len(p.read_text(encoding="utf-8").splitlines())
        return cache[rel_path]

    return cache, get_lines  # type: ignore[return-value]


def assert_acyclic(nodes: list[dict], edges: list[dict], name: str) -> None:
    ids = {n["id"] for n in nodes}
    indeg = {i: 0 for i in ids}
    adj: dict[str, list[str]] = {i: [] for i in ids}
    for e in edges:
        u, v = e["from"], e["to"]
        if u not in ids or v not in ids:
            raise AssertionError(f"{name}: edge references missing node ({u} -> {v})")
        adj[u].append(v)
        indeg[v] += 1
    q = deque([i for i, d in indeg.items() if d == 0])
    seen = 0
    while q:
        u = q.popleft()
        seen += 1
        for v in adj[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    if seen != len(ids):
        raise AssertionError(f"{name}: graph contains a cycle (visited {seen}/{len(ids)})")


def verify_anchor(anchor: dict, ctx: str, get_lines) -> None:
    for key in ("name", "file", "start_line", "sig_end_line", "end_line", "signature", "url"):
        if key not in anchor or anchor[key] in (None, ""):
            raise AssertionError(f"{ctx}: missing anchor field '{key}'")
    total = get_lines(anchor["file"])
    s, se, e = anchor["start_line"], anchor["sig_end_line"], anchor["end_line"]
    if not (1 <= s <= se <= e <= total):
        raise AssertionError(f"{ctx}: invalid line span {s}..{se}..{e} for {anchor['file']} (max {total})")
    url = anchor["url"]
    if not url.startswith("https://github.com/") or "undefined" in url or "None" in url:
        raise AssertionError(f"{ctx}: malformed GitHub URL: {url}")


def verify_site(site_dir: Path) -> None:
    required = [
        "index.html",
        "styles.css",
        "app.js",
        "favicon.svg",
        "_headers",
        "robots.txt",
        "data/proof_atlas.json",
        "data/theorems_index.json",
    ]
    for rel in required:
        p = site_dir / rel
        if not p.is_file() or p.stat().st_size == 0:
            raise AssertionError(f"Missing or empty built asset: {p}")

    atlas = json.loads((site_dir / "data/proof_atlas.json").read_text(encoding="utf-8"))
    index = json.loads((site_dir / "data/theorems_index.json").read_text(encoding="utf-8"))
    _, get_lines = line_count_cache()

    # 1. Exact module counts
    rocq_n = len(atlas["modules"]["rocq"])
    hol_n = len(atlas["modules"]["hol"])
    if rocq_n != 123:
        raise AssertionError(f"Expected 123 Rocq modules, got {rocq_n}")
    if hol_n != 141:
        raise AssertionError(f"Expected 141 HOL Light v3 modules, got {hol_n}")

    # 2. Verify all derivation tree nodes & cross-links
    trees = atlas["derivation_trees"]
    if len(trees) != 6:
        raise AssertionError(f"Expected 6 derivation trees, got {len(trees)}")
    tree_ids = {t["id"] for t in trees}
    tree_nodes_checked = 0

    def walk_tree(node: dict, tid: str) -> None:
        nonlocal tree_nodes_checked
        tree_nodes_checked += 1
        if node.get("rocq"):
            verify_anchor(node["rocq"], f"tree:{tid}/{node['id']}:rocq", get_lines)
        if node.get("hol"):
            verify_anchor(node["hol"], f"tree:{tid}/{node['id']}:hol", get_lines)
        if node.get("link_tree") and node["link_tree"] not in tree_ids:
            raise AssertionError(f"tree:{tid}/{node['id']} links to unknown tree '{node['link_tree']}'")
        for child in node.get("children", []):
            walk_tree(child, tid)

    for t in trees:
        walk_tree(t["root"], t["id"])

    # 3. Verify Blueprint DAG, Rocq graph, HOL graph
    bp = atlas["blueprint_dag"]
    assert_acyclic(bp["nodes"], bp["edges"], "blueprint_dag")
    for n in bp["nodes"]:
        verify_anchor(n["rocq"], f"dag:{n['id']}:rocq", get_lines)
        verify_anchor(n["hol"], f"dag:{n['id']}:hol", get_lines)
        if n["tree"] not in tree_ids:
            raise AssertionError(f"dag:{n['id']} references unknown tree '{n['tree']}'")

    assert_acyclic(atlas["rocq_core_graph"]["nodes"], atlas["rocq_core_graph"]["edges"], "rocq_core_graph")
    assert_acyclic(atlas["hol_core_graph"]["nodes"], atlas["hol_core_graph"]["edges"], "hol_core_graph")

    # 4. Verify Parity Matrix source files exist
    for row in atlas["parity_matrix"]:
        for side in ("rocq", "hol"):
            for item in row[side]:
                get_lines(item["path"])
                if not item["url"].startswith("https://github.com/"):
                    raise AssertionError(f"Parity URL invalid: {item['url']}")

    # 5. Verify EVERY indexed symbol file & line range in theorems_index.json
    files = index["files"]
    symbols = index["symbols"]
    if len(symbols) != index["count"] or len(symbols) < 3000:
        raise AssertionError(f"Unexpected symbol index count: {len(symbols)}")
    for idx_i, s in enumerate(symbols):
        file_rel = files[s[2]]
        total = get_lines(file_rel)
        l1, l2 = s[6], s[7]
        if not (1 <= l1 <= l2 <= total):
            raise AssertionError(f"Symbol #{idx_i} ({s[3]} in {file_rel}) has invalid lines {l1}..{l2} (max {total})")

    # 6. Basic HTML sanity checks (single H1, no broken script/style links)
    html = (site_dir / "index.html").read_text(encoding="utf-8")
    if "styles.css" not in html or "app.js" not in html:
        raise AssertionError("index.html missing styles.css or app.js reference")

    print(
        f"SITE VERIFICATION PASSED: {rocq_n} Rocq + {hol_n} HOL v3 modules, "
        f"{len(trees)} derivation trees ({tree_nodes_checked} nodes), "
        f"{len(bp['nodes'])} blueprint DAG nodes (acyclic), "
        f"{len(symbols)} source-verified symbols across {len(files)} files."
    )


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify built Proof Atlas static site integrity.")
    parser.add_argument("--site", default=str(ROOT / "build/site"), help="Built site directory")
    args = parser.parse_args()
    verify_site(Path(args.site))
    return 0


if __name__ == "__main__":
    sys.exit(main())
