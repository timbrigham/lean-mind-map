"""Build the current commit under several Lean toolchains, one detached worktree each.

  python ci/build_versions.py v4.28.0 v4.32.2 v4.34.1 v4.36.0 [--target LeanMindMap] [--workdir DIR]

Each toolchain gets its own worktree under --workdir (default: the system temp folder), so
their .lake folders never mix. `lake +leanprover/lean4:<v> build <target>` runs there; the
pinned lean-toolchain file is left alone. Per toolchain this prints the errors and the count
of warnings, then one summary line per toolchain, and the very last line is the overall result.
Exit status 1 if any toolchain fails to build.
"""
import argparse, os, re, subprocess, sys, tempfile, time

def run(cmd, cwd=None):
    return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, encoding='utf-8', errors='replace')

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('versions', nargs='+')
    ap.add_argument('--target', default='')
    ap.add_argument('--workdir', default=os.path.join(tempfile.gettempdir(), 'lmm-versions'))
    a = ap.parse_args()
    repo = run(['git', 'rev-parse', '--show-toplevel']).stdout.strip()
    head = run(['git', 'rev-parse', '--short', 'HEAD'], cwd=repo).stdout.strip()
    os.makedirs(a.workdir, exist_ok=True)
    results = []
    for v in a.versions:
        wt = os.path.join(a.workdir, v)
        if os.path.isdir(wt):
            run(['git', 'worktree', 'remove', '--force', wt], cwd=repo)
        r = run(['git', 'worktree', 'add', '--detach', wt, 'HEAD'], cwd=repo)
        if r.returncode:
            print(r.stderr); results.append((v, 'SETUP FAILED', 0, 0)); continue
        t0 = time.time()
        cmd = ['lake', f'+leanprover/lean4:{v}', 'build'] + ([a.target] if a.target else [])
        b = run(cmd, cwd=wt)
        out = b.stdout + b.stderr
        errs = [l for l in out.splitlines() if re.match(r'^error', l)]
        warns = [l for l in out.splitlines() if re.match(r'^warning', l)]
        print(f'== {v} ({int(time.time() - t0)} s)')
        for l in errs[:40]: print('  ' + l[:220])
        for l in warns[:10]: print('  ' + l[:220])
        status = 'ok' if b.returncode == 0 else 'FAILED'
        results.append((v, status, len(errs), len(warns)))
    print()
    for v, s, e, w in results:
        print(f'{v}: {s}, {e} errors, {w} warnings')
    bad = [v for v, s, _, _ in results if s != 'ok']
    print(f'commit {head}: ' + (f'FAILED on {", ".join(bad)}' if bad else f'builds on all {len(results)} toolchains'))
    sys.exit(1 if bad else 0)

main()
