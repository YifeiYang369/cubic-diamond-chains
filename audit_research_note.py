"""Audit the manuscript's explicit data independently of project graph code."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent


def manuscript_data():
    text = (ROOT / "docs/diamond_chain_research_note.md").read_text(encoding="utf-8")
    section = text.split("whose 27 edges are:", 1)[1].split("```text", 1)[1].split("```", 1)[0]
    edges = set()
    for token in section.split():
        ends = tuple(map(int, token.split("-"))) if "-" in token else tuple(map(int, token))
        assert len(ends) == 2 and 0 <= ends[0] < ends[1] < 18
        assert ends not in edges
        edges.add(ends)
    assert len(edges) == 27
    rows = text.split("| T | Bad vertices |", 1)[1].split("In particular", 1)[0]
    table = {}
    for selected, bad in re.findall(r"\| \{([^}]+)\} \| \{([^}]+)\} \|", rows):
        table[frozenset(map(int, selected.split(",")))] = frozenset(map(int, bad.split(",")))
    assert len(table) == 4
    return edges, table


def check():
    edges, published_table = manuscript_data()
    # Independently audit the edge list in the submitted LaTeX draft as well.
    latex = (ROOT / "paper/diamond_chain.tex").read_text(encoding="utf-8")
    block = latex.split("\\begin{align*}", 1)[1].split("\\end{align*}", 1)[0]
    normalized = block.replace(r"\!\!\mathord{-}\!", "-")
    tokens = re.findall(r"(?<![\d-])\d+-\d+(?!\d)|(?<![\d-])\d{2}(?![\d-])", normalized)
    latex_edges = set()
    for token in tokens:
        ends = tuple(map(int, token.split("-"))) if "-" in token else tuple(map(int, token))
        assert ends not in latex_edges
        latex_edges.add(ends)
    assert len(tokens) == 27 and latex_edges == edges
    table_block = latex.split(r"\begin{tabular}{l|l}", 1)[1].split(r"\end{tabular}", 1)[0]
    latex_table = {}
    for left, right in re.findall(r"\$\\\{([0-9,]+)\\\}\$\s*&\s*\$\\\{([0-9,]+)\\\}\$", table_block):
        latex_table[frozenset(map(int, left.split(",")))] = frozenset(map(int, right.split(",")))
    assert latex_table == published_table
    assert (0, 2) in edges
    core_edges = edges - {(0, 2)}
    graph = [set() for _ in range(18)]
    for u, v in core_edges:
        graph[u].add(v)
        graph[v].add(u)
    assert [len(ns) for ns in graph] == [2 if v in (0, 2) else 3 for v in range(18)]
    reached = {0}
    while True:
        expanded = reached | set().union(*(graph[v] for v in reached))
        if expanded == reached:
            break
        reached = expanded
    assert len(reached) == 18

    # The Lean input is parsed directly, not through the Python graph module.
    lean = (ROOT / "lean/DiamondCore.lean").read_text(encoding="utf-8")
    definitions = re.findall(r"\| (\d+) => \[([^]]*)\]", lean.split("def selected", 1)[0])
    lean_graph = {int(v): set(map(int, neighbors.split(","))) for v, neighbors in definitions}
    assert lean_graph == {v: graph[v] for v in range(18)}

    # A separately decoded graph6 string checks the manuscript's stated encoding.
    encoded = "Q}GWOGA?gB?H?C?@_?O?A??K??w"
    assert ord(encoded[0]) - 63 == 18
    bits = "".join(f"{ord(char)-63:06b}" for char in encoded[1:])
    pairs = ((u, v) for v in range(1, 18) for u in range(v))
    graph6_edges = {edge for edge, bit in zip(pairs, bits) if bit == "1"}
    assert graph6_edges == edges

    observed = {}
    count_by_size = Counter()
    for size in range(11, 19):
        for values in combinations(range(18), size):
            selected = set(values)
            if not all(len(graph[v] & selected) in ((1, 2) if v in (0, 2) else (2,))
                       for v in values):
                continue
            count_by_size[size] += 1
            bad = frozenset(v for v in range(18) if v not in selected and v not in (0, 2)
                            and graph[v] <= selected)
            observed[frozenset(selected)] = bad
    assert count_by_size == {11: 4}
    assert observed == published_table
    witness = {4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16}
    assert witness.isdisjoint({0, 2})
    assert all(len(graph[v] & witness) == 2 for v in witness)
    print("LaTeX and note edges and tables, graph6, Lean core, connectedness and witness agree.")


if __name__ == "__main__":
    check()
