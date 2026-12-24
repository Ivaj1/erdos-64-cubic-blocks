"""Verify the local files, the examples, and optionally every Lean source."""
from pathlib import Path
import argparse,hashlib,subprocess,sys
if not __debug__: raise RuntimeError("Python optimization disables the finite checks")
root=Path(__file__).resolve().parent

def verify_files():
    count=0
    for line in (root/"SHA256SUMS").read_text().splitlines():
        expected,name=line.split("  ",1)
        file=(root/name).resolve()
        assert file.is_relative_to(root) and file.is_file()
        assert hashlib.sha256(file.read_bytes()).hexdigest()==expected, name
        count+=1
    assert count
    print(f"Verified {count} SHA-256 digests",flush=True)

def run(*args):
    print("Running",*args,flush=True)
    subprocess.run([sys.executable,"-B",*args],check=True,cwd=root)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--mathlib",type=Path,help="Prepared mathlib4 checkout, tag v4.24.0")
    args=ap.parse_args()
    verify_files()
    for src in ("stress.py","forks.py","regression.py"):
        run(src)
    for key in ("corridor","forks","122"):
        run("check_cycle.py",f"examples/{key}.graph.json",f"examples/{key}.cert.json")
    if args.mathlib: run("Lean/verify_lean.py",str(args.mathlib.resolve()))
    else: print("Finite checks only. Supply --mathlib PATH to run the Lean verifier.")
    verify_files()
    print("OK",flush=True)
if __name__=="__main__": main()
