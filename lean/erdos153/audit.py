"""Check dependency pins and all public theorem and lemma reports."""

import json
from pathlib import Path
import re
import subprocess

for package in json.loads(Path("lake-manifest.json").read_text())["packages"]:
    path = Path(".lake/packages") / package["name"]
    git = ["git", "-C", path]
    rev = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
    if rev != package["rev"]:
        raise SystemExit(f"Unexpected revision for {path}: {rev}")
    subprocess.run([*git, "diff", "--quiet", "HEAD", "--"], check=True)

names = []
for path in sorted(Path("Erdos153").glob("*.lean")):
    for name in re.findall(r"^(?:theorem|lemma) (\w+)", path.read_text(), re.M):
        names.append("Erdos153." + name)
if len(names) != 32 or len(set(names)) != 32 or "Erdos153.upstream_reduction" not in names:
    raise SystemExit("Expected 32 public declarations including the upstream equivalence")

source = "import Erdos153\n" + "".join(f"#print axioms {n}\n" for n in names)
proc = subprocess.run(["lake", "env", "lean", "--stdin"], input=source, text=True,
                      stdout=subprocess.PIPE)
print(proc.stdout, end="")
proc.check_returncode()
reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", proc.stdout)
if sorted(name for name, _ in reports) != sorted(names):
    raise SystemExit("Axiom reports do not match the declarations")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, axioms in reports:
    if not set(axioms.replace(",", " ").split()) <= allowed:
        raise SystemExit(f"Unexpected axioms for {name}: {axioms}")
print(f"Verified {len(reports)} axiom reports.")
