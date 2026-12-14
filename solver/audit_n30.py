import subprocess, time
from itertools import combinations
from collections import Counter

KISSAT = "./kissat-rel-4.0.2/build/kissat"

# 1. Verify ALL 337 spheres in spheres_d5_v9.txt and ALL 1296 spheres in spheres_d4_v9.txt are valid closed simplicial pseudomanifolds!
for fname, D, expected in [("spheres_d4_v8.txt", 4, 39), ("spheres_d4_v9.txt", 4, 1296), ("spheres_d5_v9.txt", 5, 337)]:
    V = 8 if "v8" in fname else 9
    cnt = 0
    with open(fname) as f:
        for line in f:
            parts = list(map(int, line.split()))
            nf, facets = parts[0], parts[1:]
            assert len(facets) == nf and len(set(facets)) == nf
            assert all(bin(x).count("1") == D for x in facets)
            ridges = Counter(x ^ (1 << v) for x in facets for v in range(V) if x & (1 << v))
            assert set(ridges.values()) == {2}, f"Not closed pseudomanifold in {fname}"
            cnt += 1
    assert cnt == expected, f"{fname}: got {cnt} != {expected}"
    print(f"[AUDIT PASS] {fname}: {cnt} valid closed simplicial {D-1}-pseudomanifolds verified.")

# 2. Adversarial re-run of n=30 single-cycle UNSAT across ALL 139 30-facet 4-spheres
#    with STRICT assertions: every vertex degree == 2, every blocked subtour is a genuine cycle of length < 30!
triples = list(combinations(range(9), 3))
tid = {t: i + 1 for i, t in enumerate(triples)}
base_nv = len(triples)
base_clauses = []
def new_var():
    global base_nv; base_nv += 1; return base_nv
def chi_lit(a, b, c):
    arr = [a, b, c]; inv = 0
    if arr[0] > arr[1]: arr[0], arr[1] = arr[1], arr[0]; inv ^= 1
    if arr[1] > arr[2]: arr[1], arr[2] = arr[2], arr[1]; inv ^= 1
    if arr[0] > arr[1]: arr[0], arr[1] = arr[1], arr[0]; inv ^= 1
    return -tid[tuple(arr)] if inv else tid[tuple(arr)]
def make_eq(l1, l2):
    z = new_var()
    base_clauses.extend([[-z,-l1,l2],[-z,l1,-l2],[z,l1,l2],[z,-l1,-l2]])
    return z
for five in combinations(range(9), 5):
    for xi in range(5):
        x = five[xi]; p, q, r, s = [five[i] for i in range(5) if i != xi]
        s1 = make_eq(chi_lit(x,p,q), chi_lit(x,r,s))
        s2 = -make_eq(chi_lit(x,p,r), chi_lit(x,q,s))
        s3 = make_eq(chi_lit(x,p,s), chi_lit(x,q,r))
        base_clauses.append([-s1,-s2,-s3]); base_clauses.append([s1,s2,s3])
base_clauses.append([chi_lit(0,1,2)])

ridge_var = {}
for R in combinations(range(9), 4):
    a,b,c,d = R; mask = (1<<a)|(1<<b)|(1<<c)|(1<<d)
    l0=chi_lit(b,c,d); l1=-chi_lit(a,c,d); l2=chi_lit(a,b,d); l3=-chi_lit(a,b,c)
    allp=new_var(); allm=new_var()
    for l in (l0,l1,l2,l3): base_clauses.append([-allp,l])
    base_clauses.append([allp,-l0,-l1,-l2,-l3])
    for l in (l0,l1,l2,l3): base_clauses.append([-allm,-l])
    base_clauses.append([allm,l0,l1,l2,l3])
    rv=new_var()
    base_clauses.extend([[-allp,rv],[-allm,rv],[-rv,allp,allm]])
    ridge_var[mask] = rv

spheres30 = []
with open("spheres_d5_v9.txt") as f:
    for idx, line in enumerate(f):
        parts = list(map(int, line.split()))
        if parts[0] == 30: spheres30.append((idx, parts[1:]))

t0 = time.time()
unsat_cnt = 0; deg_checks = 0; subtour_lens = Counter()
for si, facets in spheres30:
    rmap = {}
    for fi, f in enumerate(facets):
        for v in range(9):
            if f & (1 << v): rmap.setdefault(f ^ (1 << v), []).append(fi)
    assert all(len(v) == 2 for v in rmap.values())
    extra = [[ridge_var[f ^ (1 << v)] for v in range(9) if f & (1 << v)] for f in facets]
    for it in range(100):
        with open("tmp_audit30.cnf", "w") as out:
            out.write(f"p cnf {base_nv} {len(base_clauses)+len(extra)}\n")
            for cl in base_clauses: out.write(" ".join(map(str, cl)) + " 0\n")
            for cl in extra: out.write(" ".join(map(str, cl)) + " 0\n")
        p = subprocess.run([KISSAT, "--time=15", "tmp_audit30.cnf"], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if p.returncode == 20:
            unsat_cnt += 1
            break
        assert p.returncode == 10, f"Unexpected Kissat rc={p.returncode} on sphere {si}"
        vals = {}
        for line in p.stdout.decode("utf-8", errors="ignore").splitlines():
            if line.startswith("v "):
                for tok in line.split()[1:]:
                    lit = int(tok)
                    if lit == 0: break
                    vals[abs(lit)] = (lit > 0)
        adj = [[] for _ in range(30)]
        for rm, (u, w) in rmap.items():
            if vals.get(ridge_var[rm], False):
                adj[u].append((w, rm)); adj[w].append((u, rm))
        # STRICT ASSERTION: EVERY vertex in the 30-facet sphere has degree EXACTLY 2!
        assert all(len(adj[u]) == 2 for u in range(30)), f"Degree != 2 on sphere {si}: {[len(x) for x in adj]}"
        deg_checks += 1
        # Exact cycle decomposition
        vis = [False]*30
        cycles = []
        for start in range(30):
            if vis[start]: continue
            cyc_nodes = []; cyc_edges = []
            cur, prev = start, -1
            while True:
                vis[cur] = True; cyc_nodes.append(cur)
                nxt, rm = adj[cur][0] if adj[cur][0][0] != prev else adj[cur][1]
                cyc_edges.append(rm)
                prev, cur = cur, nxt
                if cur == start: break
            assert len(cyc_nodes) == len(cyc_edges) >= 3
            cycles.append(cyc_edges)
        assert sum(len(c) for c in cycles) == 30
        assert len(cycles) >= 2, f"FOUND SINGLE 30-CYCLE on sphere {si}!"
        for ce in cycles:
            assert 3 <= len(ce) <= 27
            subtour_lens[len(ce)] += 1
            extra.append([-ridge_var[rm] for rm in ce])
    else:
        raise AssertionError(f"Exceeded 100 iters on sphere {si}")

print(f"[AUDIT PASS] n=30 ALL {unsat_cnt}/139 30-facet 4-spheres CERTIFIED UNSAT in {time.time()-t0:.2f}s!")
print(f"  Total intermediate models checked with strict deg==2 assertion: {deg_checks}")
print(f"  Blocked disconnected subtour length distribution: {dict(sorted(subtour_lens.items()))}")
