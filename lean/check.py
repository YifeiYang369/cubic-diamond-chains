"""Compile Lean modules without putting generated objects in the repository."""
import os
from pathlib import Path
import sys
import subprocess
import tempfile

here = Path(__file__).resolve().parent
lean = os.environ.get("LEAN_EXE", "lean")
with tempfile.TemporaryDirectory(prefix="axiom-lean-") as directory:
    env = os.environ.copy()
    env["LEAN_PATH"] = directory
    for module in ("Axiom", "Layer", "Graph", "Bridge", "Completion", "Properties", "General", "GraphAudit", "DiamondCore", "DiamondTransfer", "DiamondAudit", "DiamondCoreAudit", "DiamondBridge"):
        subprocess.run([lean, "-o", str(Path(directory) / (module + ".olean")), module + ".lean"],
                       cwd=here, env=env, check=True)
    result = subprocess.run([lean, "--run", "GraphAudit.lean"], cwd=here, env=env,
                            check=True, text=True, capture_output=True)
    sys.path.insert(0, str(here.parent))
    from axiom.families import h_graph
    observed = {k: set() for k in range(1, 6)}
    for line in result.stdout.splitlines():
        k, x, y = map(int, line.split(","))
        if (x,y) in observed[k]:
            raise AssertionError(f"duplicate directed edge: {k}, {x}, {y}")
        observed[k].add((x,y))
    for k in observed:
        graph = h_graph(k)
        expected = {(x,y) for x, ns in enumerate(graph) for y in ns}
        if observed[k] != expected:
            raise AssertionError(f"Lean/Python edge mismatch at k={k}")
    from axiom.diamond_chain import chain_graph
    result = subprocess.run([lean, "--run", "DiamondAudit.lean"], cwd=here, env=env,
                            check=True, text=True, capture_output=True)
    observed = {k: set() for k in range(6)}
    for line in result.stdout.splitlines():
        k, x, y = map(int, line.split(","))
        if (x, y) in observed[k]:
            raise AssertionError(f"duplicate diamond-chain directed edge: {k}, {x}, {y}")
        observed[k].add((x, y))
    for k in observed:
        graph = chain_graph(k)
        expected = {(x, y) for x, ns in enumerate(graph) for y in ns}
        if observed[k] != expected:
            raise AssertionError(f"Lean/Python diamond-chain edge mismatch at k={k}")
    import json
    core_cases = json.loads((here.parent / "results" / "diamond_chain_core_maxima.json").read_text(encoding="utf-8"))
    expected_bad = {(sum(1 << v for v in case['selected']), bad)
                    for case in core_cases for bad in case['internal_bad']}
    result = subprocess.run([lean, "--run", "DiamondCoreAudit.lean"], cwd=here, env=env,
                            check=True, text=True, capture_output=True)
    observed_bad = {tuple(map(int, line.split(','))) for line in result.stdout.splitlines()}
    if observed_bad != expected_bad:
        raise AssertionError("Lean/Python core maximum or bad-vertex mismatch")
print("All Lean modules checked; H(k) edges agree for k=1..5; diamond-chain edges agree for k=0..5; core maxima agree.")
