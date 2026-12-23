"""Compile Lean modules without putting generated objects in the repository."""
import os
from pathlib import Path
import subprocess
import tempfile

here = Path(__file__).resolve().parent
lean = os.environ.get("LEAN_EXE", "lean")
with tempfile.TemporaryDirectory(prefix="axiom-lean-") as directory:
    env = os.environ.copy()
    env["LEAN_PATH"] = directory
    for module in ("Axiom", "Layer", "Graph", "Bridge"):
        subprocess.run([lean, "-o", str(Path(directory) / (module + ".olean")), module + ".lean"],
                       cwd=here, env=env, check=True)
print("All Lean modules checked.")
