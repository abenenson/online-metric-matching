"""Check the public import, its kernel dependencies and the selected statements."""

from collections import Counter
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def sources():
    """Inventory authored names independently of compiler-generated declarations."""
    imports = {}
    names = set()
    for path in [Path("OnlineMetricMatching.lean"), *sorted(Path("OnlineMetricMatching").rglob("*.lean"))]:
        module = ".".join(path.with_suffix("").parts)
        imports[module] = set()
        scopes = []
        for line in path.read_text().splitlines():
            if line.startswith("public import OnlineMetricMatching."):
                imports[module].add(line.split()[2])
            # Track named scopes for matching end commands. Only a namespace
            # contributes to a Lean name. Anonymous sections have no name to match.
            if line.startswith(("namespace ", "section ")):
                scopes.append(tuple(line.split()[:2]))
            if line.startswith("end "):
                require(scopes and scopes.pop()[1] == line.split()[1],
                        f"Named scope mismatch in {module}")
            match = re.match(r"^(?:@\[.*?\] )?(private )?"
                             r"(?:theorem|lemma|def|structure|inductive|abbrev) (\S+)", line)
            if match:
                prefix = [n for kind, n in scopes if kind == "namespace"]
                name = ".".join([*prefix, match[2]])
                if match[1]:
                    name = f"_private.{module}.0.{name}"
                names.add((module, name))
        require(not scopes, f"Unclosed named scope in {module}")
    seen = set()
    pending = {"OnlineMetricMatching"}
    while pending:
        module = pending.pop()
        require(module in imports, f"Missing source for {module}")
        seen.add(module)
        pending.update(imports[module] - seen)
    require(seen == imports.keys(), f"Outside public import {imports.keys() - seen}")
    return seen, names


def statements(index, size):
    arities = {}
    for line in Path(f"scripts/{index}.txt").read_text().splitlines():
        name, sep, count = line.partition(":")
        require(name.startswith("OnlineMetricMatching.") and sep and count.isdecimal(),
                f"Bad statement entry {line}")
        require(name not in arities, f"Duplicate statement {name}")
        arities[name] = int(count)
    require(len(arities) == size, f"Unexpected size of {index} list")
    return arities


def check_headers(text, arities):
    """Count binders before the top-level colon in the pinned printer's #check output."""
    headers = re.split(r"\n(?=OnlineMetricMatching\.)", text.strip())
    mismatches = []
    for (name, k), header in zip(arities.items(), headers, strict=True):
        head = re.match(re.escape(name) + r"(?:\.\{[^}]+\})?\s+", header)
        require(head, f"Unexpected type header for {name}")
        depth = count = 0
        for i in range(head.end(), len(header)):
            char = header[i]
            if char == ":" and depth == 0:
                break
            if char in "({[⦃":
                if depth == 0:
                    start = i + 1
                depth += 1
            elif char in ")}]⦄":
                depth -= 1
                if depth == 0:
                    # An instance such as [∀ (i : ι), IsProbabilityMeasure (μ i)]
                    # is a single binder, including when its type contains a colon.
                    if header[start - 1] == "[":
                        count += 1
                        continue
                    group = header[start:i]
                    count += len(group.split(":")[0].split()) if ":" in group else 1
        else:
            raise SystemExit(f"Missing conclusion for {name}")
        if count != k:
            mismatches.append(f"{name} has {count} binders, expected {k}")
    require(not mismatches, "\n".join(mismatches))


# An ordinary Lean client sees private declarations and anonymous instances as well.
# Verify checks their axioms during the build. Here we inventory them against the source.
DRIVER = """
import OnlineMetricMatching
import Batteries.Tactic.Lint.Misc

open Lean Elab Command

run_cmd do
  let env ← getEnv
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod.getRoot != `OnlineMetricMatching then continue
    IO.println s!"MODULE {mod} {data.constants.size}"
    for info in data.constants do
      let n := info.name
      IO.println s!"CONST {mod} {n} {info.isTheorem}"

elab "#inspectArgs " n:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  liftTermElabM do
    let unused ← Batteries.Tactic.Lint.unusedArguments.test name
    logInfo m!"ARGS {name} {unused}"
"""


def audit():
    readme = Path("README.md").read_text()
    example, = re.findall(r"^```lean\n(.*?)^```$", readme, re.M | re.S)
    client = Path("Verify.lean").read_text()
    require(client.startswith("import OnlineMetricMatching\n"), "Verify.lean must use the public import")
    require(example.startswith("import OnlineMetricMatching\n\nopen OnlineMetricMatching\n\n")
            and client.endswith(example.split("\n\n", 2)[2]), "README and Verify example differ")
    modules, names = sources()
    arities = statements("statements", 35)
    auxiliary = statements("auxiliary", 41)
    require(arities.keys().isdisjoint(auxiliary), "Overlapping statement lists")
    arities.update(auxiliary)
    # Include the constructions and further comparisons that accompany the proof.
    supplement = Path("scripts/supplement.txt").read_text().splitlines()
    reports = list(arities) + supplement
    require(len(supplement) == 23 and len(reports) == len(set(reports)),
            "Unexpected size or duplication in supplemental declarations")
    require(all(re.fullmatch(r"OnlineMetricMatching\.\w+(?:\.\w+)*", n) for n in supplement),
            "Invalid supplemental declaration")
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder, "Audit.lean")
        path.write_text(DRIVER + "".join(f"#inspectArgs {n}\n" for n in arities)
                        + "".join(f"#check {n}\n" for n in arities)
                        + "".join(f"#print axioms {n}\n" for n in reports))
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(path)],
                                stdout=subprocess.PIPE, text=True)
        if result.returncode:
            print("\n".join(line for line in result.stdout.splitlines()
                            if not line.startswith(("CONST ", "MODULE "))))
            sys.exit(result.returncode)

    inventory, types = result.stdout.split("\nOnlineMetricMatching.", 1)
    types, dependencies = types.split("\n'", 1)
    actual = re.findall(r"^'([^']+)' (?:depends on axioms|does not depend on any axioms)",
                        "'" + dependencies, re.M)
    require(actual == reports, "Missing or unexpected dependency report")
    print("'" + dependencies, end="")
    check_headers("OnlineMetricMatching." + types, arities)
    counts = {m: int(n) for m, n in re.findall(r"^MODULE (\S+) (\d+)$", inventory, re.M)}
    entries = re.findall(r"^CONST (\S+) (\S+) (true|false)$", inventory, re.M)
    require(counts.keys() == modules, f"Module mismatch {counts.keys() ^ modules}")
    require(Counter(m for m, _, _ in entries) == Counter(counts), "Incomplete kernel inventory")
    missing = names - {(m, n) for m, n, _ in entries}
    require(not missing, f"Missing declarations {missing}")
    theorems = {n for _, n, thm in entries if thm == "true"}
    require(arities.keys() <= theorems, f"Missing statements {arities.keys() - theorems}")
    checked = re.findall(r"^ARGS (\S+) none$", inventory, re.M)
    require(checked == list(arities), f"Check unused arguments in {arities.keys() - set(checked)}")
    print(f"Checked {len(entries)} kernel entries in {len(modules)} modules "
          f"and {len(arities)} theorem headers and argument lists.")


if __name__ == "__main__":
    audit()
