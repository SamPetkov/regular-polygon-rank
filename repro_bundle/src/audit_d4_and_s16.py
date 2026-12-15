#!/usr/bin/env python3
"""Independent audit of spheres_d4_v9.txt (1,296 combinatorial 3-spheres on 9 vertices)
and exact primitive 16th root mod 97 for VGG S_16 control.
"""
import itertools, time
from collections import Counter

t0 = time.perf_counter()

# 1. Exact primitive 16th root mod 97 matching test_s16_control.cpp
p, n = 97, 16
root = None
for g in range(2, p):
    r = pow(g, (p - 1) // n, p)
    if r != 1 and all(pow(r, k, p) != 1 for k in range(1, n)):
        root = r
        break
assert root is not None and pow(root, 16, 97) == 1 and pow(root, 8, 97) == 96
print(f"[S_16 CONTROL ROOT] p={p}, first primitive 16th root = {root} (root^8 mod 97 = {pow(root,8,p)})")

# 2. Audit all 1,296 spheres in ../spheres_d4_v9.txt:
#    - 4-bit facets, closed 3-pseudomanifold (ridge count == 2), all 9 vertices used
#    - EVERY vertex link is a connected closed triangulated 2-sphere (V - E + F == 2)
#    - Pairwise non-isomorphic under S_9 canonicalization!
def canon_s9(facets):
    deg = [0]*9
    pair = [[0]*9 for _ in range(9)]
    for f in facets:
        bs = [v for v in range(9) if (f >> v) & 1]
        for a in range(4):
            u = bs[a]; deg[u] += 1
            for b in range(a+1, 4):
                w = bs[b]; pair[u][w] += 1; pair[w][u] += 1
    inv = [(deg[i], tuple(sorted(pair[i][j] for j in range(9) if j != i))) for i in range(9)]
    order = sorted(range(9), key=lambda i: inv[i])
    buckets = []
    i = 0
    while i < 9:
        j = i + 1
        while j < 9 and inv[order[j]] == inv[order[i]]: j += 1
        buckets.append((i, j)); i = j
    best = None; perm = [0]*9
    def dfs(bi):
        nonlocal best
        if bi == len(buckets):
            cur = sorted(sum(1 << perm[v] for v in range(9) if (f >> v) & 1) for f in facets)
            tcur = tuple(cur)
            if best is None or tcur < best: best = tcur
            return
        l, r = buckets[bi]
        for pr in itertools.permutations(range(l, r)):
            for k in range(r - l): perm[order[l + k]] = pr[k]
            dfs(bi + 1)
    dfs(0)
    return best

spheres = []
with open("../spheres_d4_v9.txt") as f:
    for line in f:
        pts = list(map(int, line.split()))
        if pts: spheres.append(pts[1:])
assert len(spheres) == 1296

canon_set = set()
for si, facets in enumerate(spheres):
    assert len(facets) == len(set(facets))
    vmask = 0
    ridges = Counter()
    for fm in facets:
        assert bin(fm).count("1") == 4
        vmask |= fm
        for v in range(9):
            if (fm >> v) & 1:
                ridges[fm ^ (1 << v)] += 1
    assert vmask == 511, f"Sphere {si} missing vertex"
    assert set(ridges.values()) == {2}, f"Sphere {si} not closed 3-pseudomanifold"
    # Check every vertex link is a connected triangulated 2-sphere (chi = 2, edge incidence = 2)
    for v in range(9):
        tris = [fm ^ (1 << v) for fm in facets if (fm >> v) & 1]
        lk_verts = set()
        lk_edges = Counter()
        adj = {}
        for tr in tris:
            vs = [u for u in range(9) if (tr >> u) & 1]
            assert len(vs) == 3
            for u in vs:
                lk_verts.add(u)
                adj.setdefault(u, set())
            for a, b in ((vs[0], vs[1]), (vs[0], vs[2]), (vs[1], vs[2])):
                lk_edges[(a, b)] += 1
                adj[a].add(b); adj[b].add(a)
        assert set(lk_edges.values()) == {2}, f"Non-manifold vertex link on sphere {si}, v={v}"
        # Connectivity of link
        start = next(iter(lk_verts))
        seen = {start}; stack = [start]
        while stack:
            u = stack.pop()
            for w in adj[u]:
                if w not in seen: seen.add(w); stack.append(w)
        assert len(seen) == len(lk_verts), f"Disconnected link on sphere {si}, v={v}"
        # Euler characteristic V - E + F == 2
        chi = len(lk_verts) - len(lk_edges) + len(tris)
        assert chi == 2, f"Link chi={chi} != 2 on sphere {si}, v={v}"
    ck = canon_s9(facets)
    assert ck not in canon_set, f"Duplicate isomorphic sphere at {si}"
    canon_set.add(ck)

print(f"[D=4 V=9 SPHERE AUDIT PASS] 1,296/1,296 pairwise non-isomorphic closed 3-manifolds with all 9*1,296=11,664 vertex links certified 2-spheres in {time.perf_counter()-t0:.2f}s!")
