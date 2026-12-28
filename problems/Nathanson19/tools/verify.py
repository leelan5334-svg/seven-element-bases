"""Offline project check. Keep .olean files in this problem's own .build directory."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from datetime import datetime, timezone
from hashlib import sha256
from tempfile import mkdtemp
from time import perf_counter

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "lean"
BUILD = ROOT / ".build"
LEAN_REV = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
lines = []


def say(s):
    print(s, flush=True)
    lines.append(s)


def run(cmd, cwd=ROOT, env=None):
    proc = subprocess.run(cmd, cwd=cwd, env=env, text=True, encoding="utf-8",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    text = proc.stdout.rstrip()
    if proc.returncode:
        raise RuntimeError(f"{cmd[0]} returned {proc.returncode}\n{text}")
    return text


def verify_lean():
    packages = json.loads((SRC / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    if {p["name"]: p["rev"] for p in packages}.get("mathlib") != MATHLIB_REV:
        raise RuntimeError("Unexpected Mathlib pin")
    project = Path(os.getenv("N19_PROJECT", SRC)).resolve()
    bin_name = "lean.exe" if os.name == "nt" else "lean"
    exe = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin" / bin_name
    tool = os.getenv("N19_LEAN") or (str(exe) if exe.is_file() else shutil.which("lean"))
    if not tool:
        raise RuntimeError("Lean 4.36.0 not found. Set N19_LEAN.")
    version = run([tool, "--version"], cwd=SRC)
    if "version 4.36.0," not in version or LEAN_REV not in version:
        raise RuntimeError("Wrong Lean toolchain: " + version)
    say(version)
    libs = []
    for pkg in packages:
        directory = project / ".lake/packages" / pkg["name"]
        path = directory / ".lake/build/lib/lean"
        if not directory.is_dir():
            raise RuntimeError(f"Missing {directory}. Set N19_PROJECT or provision via Lake.")
        got = run(["git", "-C", str(directory), "rev-parse", "HEAD"])
        if got != pkg["rev"]:
            raise RuntimeError(f"Unexpected {pkg['name']} revision: {got}")
        if path.is_dir():
            libs.append(path)
    say(f"Mathlib {MATHLIB_REV}. Checked all {len(packages)} manifest revisions.")
    BUILD.mkdir(parents=True, exist_ok=True)
    out = Path(mkdtemp(prefix="clean-", dir=BUILD))
    if any(out.iterdir()):
        raise RuntimeError("Output directory is not empty")
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [out, *libs])
    env["LEAN_NUM_THREADS"] = "2"
    command = [tool, "-j2", "-DwarningAsError=true"]
    say("Fresh project object directory: " + str(out.relative_to(ROOT)))
    say("Search path: empty output directory followed only by locked dependency libraries.")
    say("Compiler flags: -j2 -DwarningAsError=true. No pre-existing project objects.")
    files = {p.stem: p for p in sorted(SRC.glob("*.lean"))}
    content = {name: p.read_bytes() for name, p in files.items()}
    ordered = []
    visiting = set()
    def visit(name):
        if name in ordered:
            return
        if name in visiting or name not in files:
            raise RuntimeError("Unresolved or cyclic module: " + name)
        visiting.add(name)
        source = content[name].decode("utf-8")
        if re.search(r"\b(sorry|admit|native_decide|axiom|sorryAx|ofReduceBool|unsafe|implemented_by)\b", source):
            raise RuntimeError("Forbidden declaration or proof shortcut in " + name)
        for module in re.findall(r"^(?:public )?import\s+(\S+)", source, re.M):
            if not module.startswith("Mathlib."):
                visit(module)
        visiting.remove(name)
        ordered.append(name)
    for name in files:
        if name not in ("Audit", "MainAudit"):
            visit(name)
    visit("Audit")
    visit("MainAudit")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    audit_count = 0
    audited = set()
    for name in ordered:
        before = perf_counter()
        log = run(command + ["-o", str(out / (name + ".olean")), name + ".lean"], SRC, env)
        say(f"PASS {name}.lean  {perf_counter()-before:.2f}s  SHA256 {sha256(content[name]).hexdigest()}")
        if log:
            say(log)
        for entry in re.findall(r"^#print axioms\s+(\S+)", content[name].decode("utf-8"), re.M):
            pattern = re.escape("'" + entry + "'") + r" (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
            result = re.search(pattern, log)
            if not result:
                raise RuntimeError("Missing axiom report: " + entry)
            actual = {s.strip() for s in (result.group(1) or "").split(",") if s.strip()}
            if not actual <= allowed:
                raise RuntimeError(f"Unexpected axioms for {entry}: {actual - allowed}")
            audit_count += 1
            audited.add(entry)
    for name in ("zero_padding", "threshold_26", "witness26", "bounded_26", "seven_bounded",
                 "seven_rigid", "seven_classification", "effective_bound", "seven_interval",
                 "bounded_of_packing", "bounded_of_sharp", "DifferenceDet.det_bound",
                 "eventual_bounded", "eventual_endpoint", "bounded_26_small", "relation_bound"):
        if "Nathanson19." + name not in audited:
            raise RuntimeError("Audit omits " + name)
    expected = {name for code in content.values() for name in
                re.findall(r"^#print axioms\s+(\S+)",code.decode("utf-8"),re.M)}
    if audited != expected or len(ordered) != 26 or len(audited) != 84 or audit_count != 84:
        raise RuntimeError("Incomplete audit or duplicate requests")
    for name in ("seven_original", "effective_original", "eventual_original", "block_lemma",
                 "packing_formulas", "full_relations", "seven_threshold", "seven_scale",
                 "two_tag_comparison", "three_tag_comparison", "gap_small_product", "table_minima"):
        if "Nathanson19.Original." + name not in audited:
            raise RuntimeError("Missing statement: " + name)
    if any(p.read_bytes() != content[n] for n, p in files.items()):
        raise RuntimeError("Source changed during verification. Rerun.")
    say(f"PASS {len(ordered)} Lean modules, {audit_count} axiom reports, allowed subset of "
        "[propext, Classical.choice, Quot.sound].")
    say("PASS all integer extremal seven-element bases, every h >= 2; diameter <= 6*h^5.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true", help="refresh verification/rebuild.txt")
    parser.add_argument("--lean-only", action="store_true", help="skip the numeric cross-checks")
    args = parser.parse_args()
    if args.lean_only and args.record:
        parser.error("record the full check only")
    start = perf_counter()
    say("Started UTC " + datetime.now(timezone.utc).isoformat(timespec="seconds"))
    if not args.lean_only:
        say("Python " + sys.version.split()[0])
        say(run([sys.executable, "-B", "-X", "utf8", "tools/seed_table.py"]))
        say(run([sys.executable, "-B", "-X", "utf8", "experiments/construction/verify_wide.py"]))
        say(run([sys.executable, "-B", "-X", "utf8", "paper/check_table.py", "--compare",
                 "experiments/construction/seed_rows.csv"]))
    verify_lean()
    say(f"Total {perf_counter()-start:.2f}s")
    say("Finished UTC " + datetime.now(timezone.utc).isoformat(timespec="seconds"))
    if args.record:
        report = ROOT / "verification" / "rebuild.txt"
        report.parent.mkdir(exist_ok=True)
        report.write_text("\n".join(lines) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
