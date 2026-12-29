#!/usr/bin/env bash
# Check the archived sources and logs. No Lean compilation is performed.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --quiet --check SHA256SUMS
sha256sum --quiet --check verification/reference-47.sha256
sha256sum --quiet --check verification/reference-64.sha256
python3 - <<'PY'
from pathlib import Path
import re
def require(valid,message):
    if not valid:
        raise SystemExit(message)
def verify(count,suffix,declarations):
    modules=Path(f"lean/order{suffix}.txt").read_text().splitlines()
    log=Path(f"verification/lean{suffix}-2026-12-28.txt").read_text()
    inventory=[Path(row.split()[1]).stem for row in
               Path(f"verification/reference-{count}.sha256").read_text().splitlines()]
    saved=re.findall(r"^== (\w+)\s*$",log,re.M)
    require(inventory==saved==modules[:count] and len(saved)==count,"Module order mismatch")
    require(len(set(modules))==len(modules),"Duplicate module")
    seen={"Mathlib"}
    for m in modules:
        source=Path("lean",m+".lean").read_text()
        for i in re.findall(r"^import\s+(\w+)",source,re.M):
            require(i in seen,f"Unexpected import {i} in {m}")
        seen.add(m)
    require(log.count("declaration uses `sorry`")==2,"Unexpected warning count")
    for decl in declarations:
        lines=[l for l in log.splitlines() if l.startswith("'"+decl+"' depends on axioms:")]
        require(lines==[f"'{decl}' depends on axioms: [propext, Classical.choice, Quot.sound]"],decl)
        print("Archived standard axiom list verified for",decl)
    print(count,"archived modules match the audit")
    return set(saved)
s=verify(47,"",["Fermeture.selberg_N_dim2","CribleB.theoreme_B_final"])
t=verify(64,"-k",["SelbergNK.selberg_N","CribleBK.theoreme_B_k","CribleBK.theoreme_B_k_Gamma"])
require(len(s & t)==39,"Unexpected intersection")
print("Archive checks passed. No Lean compilation performed.")
PY
