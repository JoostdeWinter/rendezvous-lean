"""Compile the proof in the right order, two files at a time. Run this in the root of a Lake project with Mathlib."""
import os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait

OUT = '.lake/build/lib/lean'; WORKERS = 2
src = lambda f: f.replace('.', '/') + '.lean'
need, order = {}, []

def visit(f):
    if f in need: return
    need[f] = [i for i in re.findall(r'^import (\S+)', open(src(f)).read(), re.M) if os.path.exists(src(i))]
    for i in need[f]: visit(i)
    order.append(f)

def build(f):
    out = f'{OUT}/{f.replace(".", "/")}.olean'; os.makedirs(os.path.dirname(out), exist_ok=True); t = time.time()
    p = subprocess.run(['lake', 'env', 'lean', '-j1', '-o', out, src(f)], capture_output=True, text=True)
    return f, p.returncode, time.time() - t, p.stdout + p.stderr

visit('RendezvousFinal'); done, running, todo = set(), {}, list(order)
with ThreadPoolExecutor(WORKERS) as pool:
    while todo or running:
        for f in [f for f in todo if all(i in done for i in need[f])][:WORKERS - len(running)]:
            todo.remove(f); running[pool.submit(build, f)] = f
        for r in wait(running, return_when=FIRST_COMPLETED).done:
            f, code, sec, text = r.result(); del running[r]
            if code: print(f, 'FAILED\n', text); os._exit(1)
            done.add(f); print(f'{len(done)}/{len(order)} {f} {sec:.0f} s', flush=True)
            if f == 'RendezvousFinal': print(text)
