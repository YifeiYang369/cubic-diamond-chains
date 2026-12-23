"""Build a private reproducibility archive; does not upload or publish it."""
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile

root = Path(__file__).resolve().parents[1]
fixed = ["paper/diamond_chain.tex", "paper/diamond_chain.pdf", "paper/check_core.py",
         "paper/README.md", "paper/submission_readiness.md", "audit_research_note.py",
         "verify_diamond_core.py", "diamond_chain_experiment.py", "lean/check.py",
         "lean/lean-toolchain", "docs/diamond_chain_research_note.md",
         "docs/diamond_chain_lean.md", "docs/diamond_chain_novelty_audit.md",
         "results/diamond_chain_core_maxima.json", "results/diamond_chain_core_histogram.json"]
files = [root / name for name in fixed]
files += sorted((root / "lean").glob("*.lean"))
files += sorted((root / "axiom").glob("*.py"))
target = root / "paper" / "referee_materials.zip"
with ZipFile(target, "w", compression=ZIP_DEFLATED) as archive:
    for path in files:
        if not path.is_file():
            raise FileNotFoundError(path)
        archive.write(path, path.relative_to(root).as_posix())
with ZipFile(target) as archive:
    assert archive.testzip() is None
    assert len(archive.namelist()) == len(set(archive.namelist()))
    print(f"Built private archive with {len(archive.namelist())} verified entries: {target}")
