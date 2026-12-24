#!/usr/bin/env python3
"""Compile every local proof from source, report types, then run kernel replay."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import shutil
import os
import sys
import re
import argparse

ROOT = Path(__file__).resolve().parent
MLCOMMIT = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"
LEANCOMMIT = "797c613eb9b6d4ec95db23e3e00af9ac6657f24b"
MODULES = ("Lift Bands Packing Endpoint Counting Blocks Assemble Deletion Doubling "
           "Auxiliary Incidence Sparse GraphBound Uniform Pairing Detours Minimal").split()
DEPS = ["Mathlib/Analysis/SpecialFunctions/Log/Base.lean",
        "Mathlib/Tactic/Linarith.lean", "Mathlib/Tactic/NormNum.lean",
        "Mathlib/Tactic/Ring.lean", "Mathlib/Tactic/Positivity.lean",
        "Mathlib/Tactic/Push.lean","Mathlib/Data/Finset/Card.lean",
        "Mathlib/Data/Finset/Prod.lean","Mathlib/Data/Finset/Range.lean"]

def check(ok, reason):
    if not ok:
        raise RuntimeError(reason)

def output(command, cwd, env):
    return subprocess.check_output(command, cwd=cwd, env=env, text=True).strip()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("mathlib",type=Path,help="mathlib4 checkout at tag v4.24.0")
    p.add_argument("--prepare", action="store_true",
                   help="If absent clone the official tag, then fetch the needed module cache")
    args=p.parse_args()
    ml=args.mathlib.resolve()
    env=dict(os.environ)
    env.pop("LEAN_PATH",None)
    version=output(["lean","--version"],ROOT,env)
    print(version,flush=True)
    check(LEANCOMMIT in version,"Use Lean 4.24.0 from the provided lean-toolchain")
    if args.prepare and not ml.exists():
        subprocess.run(["git","clone","--depth","1","--branch","v4.24.0",
                        "https://github.com/leanprover-community/mathlib4.git",str(ml)],
                       check=True,env=env,cwd=ROOT)
    rev=output(["git","rev-parse","HEAD"],ml,env)
    print("mathlib4",rev,flush=True)
    check(rev == MLCOMMIT,"Incorrect Mathlib revision")
    check(not output(["git","status","--porcelain","--untracked-files=no"],ml,env),
          "Use a clean Mathlib checkout")
    if args.prepare:
        subprocess.run(["lake","exe","cache","get",*DEPS],cwd=ml,env=env,check=True)
    search=output(["lake","env","printenv","LEAN_PATH"],ml,env)
    search=os.pathsep.join(str((ml/part).resolve()) for part in search.split(os.pathsep) if part)
    check(sorted(p.stem for p in ROOT.glob("*.lean")) == sorted(MODULES+["Inspect","Replay"]),
          "Untracked or missing Lean module")
    with TemporaryDirectory(prefix="eg64check-") as td:
        temp=Path(td)
        shutil.copyfile(ROOT/"lean-toolchain",temp/"lean-toolchain")
        env["LEAN_PATH"]=str(temp)+os.pathsep+search
        for m in MODULES+["Inspect","Replay"]:
            src=ROOT/(m+".lean")
            check(not re.search(r"\b(sorry|admit|native_decide|axiom|unsafe|extern)\b",
                                src.read_text()) if m not in ("Inspect","Replay") else True,
                  "Unexpected token in "+src.name)
            shutil.copyfile(src,temp/src.name)
        for m in MODULES:
            print("checking",m,flush=True)
            subprocess.run(["lean","-o",m+".olean",m+".lean"],cwd=temp,env=env,check=True)
        subprocess.run(["lean","Inspect.lean"],cwd=temp,env=env,check=True)
        subprocess.run(["lean","--run","Replay.lean"],cwd=temp,env=env,check=True)
        print("ALL PROJECT PROOFS CHECKED",flush=True)

if __name__=="__main__":
    main()
