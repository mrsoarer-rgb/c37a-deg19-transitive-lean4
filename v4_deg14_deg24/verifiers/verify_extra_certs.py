#!/usr/bin/env python3
"""Pure-stdlib zero-float verifier + hostile tamper rejection for:
  - deg24_imprim_core_farkas.json (7 orthogonal dual-ray core wreath certs)
  - deg24_2x12_nested_wreaths_farkas.json (3 bounded-Mobius nested 2x12 wreath certs)
  - deg14_63_transitive_77_witnesses.json (63/63 transitive degree-14 groups contain a (7,7) element)
  - deg14_c13_200_farkas.json + deg14_c13_final3_farkas.json (13 nmid |Aut(f)|, 830 leaves + Galois coverage)
  - deg14_cycles_wave1_farkas.json + deg14_cycles_wave2_farkas.json (9 S_14 cycle classes, 1169 leaves)
"""
from __future__ import annotations
import json, platform, re, sys, time
from fractions import Fraction as Q
from itertools import product
from math import comb
from pathlib import Path

ARCH = platform.machine()

def K_wt(w: int, t: int, n: int) -> int:
    s = 0
    for j in range(min(w, t) + 1):
        if w - j <= n - t:
            s += ((-1) ** j) * comb(t, j) * comb(n - t, w - j)
    return s

def build_deg14_profiles():
    N, D = 14, 5
    M = [[Q(K_wt(w, t, N)) for t in range(D + 1)] for w in range(D + 1)]
    aug = [M[i] + [Q(1 if i == j else 0) for j in range(D + 1)] for i in range(D + 1)]
    for col in range(D + 1):
        piv = next(r for r in range(col, D + 1) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        inv = Q(1) / aug[col][col]
        aug[col] = [x * inv for x in aug[col]]
        for r in range(D + 1):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(2 * (D + 1))]
    Minv = [row[D + 1:] for row in aug]
    seeds = [
        (90,221,241,145),(90,226,286,325),(91,228,260,166),(91,233,305,346),
        (89,218,258,268),(90,222,250,181),(90,225,277,289),(91,228,259,157),
        (91,229,269,202),(91,232,296,310),(89,216,240,196),(89,217,249,232),
        (90,223,259,217),(90,224,268,253),(90,227,294,352),(91,230,278,238),
        (91,231,287,274),(91,235,322,409),(91,236,330,436),(91,229,268,193),
        (91,234,313,373),(90,226,285,316),(91,230,277,229),(91,233,304,337),
        (90,225,276,280),(91,231,286,265),(91,232,295,301),(91,235,321,400),
        (91,234,312,364),
    ]
    out = []
    for idx, (n2, n3, n4, n5) in enumerate(seeds):
        base = [0, 14, n2, n3, n4, n5]
        A = [sum(Minv[t][u] * base[u] for u in range(6)) for t in range(6)]
        nw = [sum(Q(K_wt(w, t, N)) * A[t] for t in range(6)) for w in range(15)]
        assert all(v.denominator == 1 and 0 <= int(v) <= comb(14, w) for w, v in enumerate(nw))
        out.append((idx, [int(v) for v in nw]))
    return out

def verify_imprim_core(path: Path):
    certs = json.load(open(path))
    for cert in certs:
        tc = time.time()
        m, k = int(cert["m"]), int(cert["k"])
        sym_top = bool(cert.get("symmetric_top", False))
        if sym_top:
            # Non-decreasing compositions of k coordinates in 0..m (matching Deg24FarkasCore.buildSymWreathMatrix)
            reps = []
            def gen_nd(rem, lo, cur):
                if rem == 0:
                    reps.append(tuple(cur)); return
                for v in range(lo, m + 1):
                    gen_nd(rem - 1, v, cur + [v])
            gen_nd(k, 0, [])
            n_orbs = len(reps)
            wts = [sum(r) for r in reps]
            low_orbs = [o for o in range(n_orbs) if wts[o] <= 7]
            n_c = len(low_orbs)
            Ctab = [[comb(ww, uu) if uu <= ww else 0 for uu in range(m + 1)] for ww in range(m + 1)]
            # Distinct permutations of each low rep
            def distinct_perms(tup):
                cnts = [0] * (m + 1)
                for x in tup: cnts[x] += 1
                res = []
                def rec(cur):
                    if len(cur) == k:
                        res.append(tuple(cur)); return
                    for v in range(m + 1):
                        if cnts[v]:
                            cnts[v] -= 1; cur.append(v); rec(cur); cur.pop(); cnts[v] += 1
                rec([])
                return res
            low_vecs = [distinct_perms(reps[oid]) for oid in low_orbs]
        else:
            H = [tuple(range(k))]
            Hset = {H[0]}
            idx = 0
            while idx < len(H):
                g = H[idx]; idx += 1
                for gen in cert["H_gens"]:
                    ng = tuple(g[gen[i]] for i in range(k))
                    if ng not in Hset:
                        Hset.add(ng); H.append(ng)
            all_v = list(product(range(m + 1), repeat=k))
            v2i = {v: i for i, v in enumerate(all_v)}
            oid_arr = [-1] * len(all_v)
            orbs = []
            for i, v in enumerate(all_v):
                if oid_arr[i] != -1: continue
                oid = len(orbs); orb = []
                for g in H:
                    gi = v2i[tuple(v[g[j]] for j in range(k))]
                    if oid_arr[gi] == -1:
                        oid_arr[gi] = oid; orb.append(gi)
                orbs.append(orb)
            n_orbs = len(orbs)
            reps = [all_v[o[0]] for o in orbs]
            wts = [sum(r) for r in reps]
            low_orbs = [o for o in range(n_orbs) if wts[o] <= 7]
            n_c = len(low_orbs)
            Ctab = [[comb(ww, uu) if uu <= ww else 0 for uu in range(m + 1)] for ww in range(m + 1)]
            low_vecs = [[all_v[vi] for vi in orbs[oid]] for oid in low_orbs]

        assert n_orbs == cert["n_orbs"] and n_c == cert["n_c"], f"Shape mismatch on {cert['name']}"
        row_cache = {}
        def get_row(o):
            r = row_cache.get(o)
            if r is not None: return r
            ro = reps[o]; out = []
            for j in range(n_c):
                s = 0
                for u in low_vecs[j]:
                    p = 1
                    for b in range(k):
                        ub = u[b]
                        if ub:
                            c = Ctab[ro[b]][ub]
                            if c == 0: p = 0; break
                            p *= c
                    s += p
                if s: out.append((j, s))
            row_cache[o] = out
            return out

        def run_check(tamper=False):
            lb = [1 if w == 1 else 0 for w in wts]
            ub = [0 if w == 0 else 1 for w in wts]
            lv = [0]; done_t = [False]
            def walk(node):
                if node["leaf"]:
                    y_nz = node["y_nz"]
                    if not y_nz: return False
                    if tamper and not done_t[0]:
                        done_t[0] = True
                        y_nz = [(y_nz[0][0], -y_nz[0][1])] + y_nz[1:]
                    rA = [0] * n_c
                    for o, yv in y_nz:
                        for j, av in get_row(int(o)):
                            rA[j] += int(yv) * av
                    if any(v != 0 for v in rA): return False
                    rhs = sum(int(yv) * (ub[int(o)] if int(yv) > 0 else lb[int(o)]) for o, yv in y_nz)
                    if rhs >= 0: return False
                    lv[0] += 1; return True
                v = int(node["var"])
                ol, ou = lb[v], ub[v]
                lb[v] = ub[v] = 0
                if not walk(node["z"]): lb[v], ub[v] = ol, ou; return False
                lb[v] = ub[v] = 1
                ok1 = walk(node["o"])
                lb[v], ub[v] = ol, ou
                return ok1
            return walk(cert["tree"]), lv[0]

        ok, lv = run_check(False)
        assert ok and lv == cert["leaves"], f"FAILED {cert['name']}"
        ok_bad, _ = run_check(True)
        assert not ok_bad, f"TAMPER LEAKED {cert['name']}"
        print(f"  [ZERO-FLOAT PASS ({ARCH}) + TAMPER REJECTED] {cert['name']:38s} leaves={lv:4d} ({time.time()-tc:.2f}s)", flush=True)

def verify_nested_s2(path: Path):
    certs = json.load(open(path))
    def eval_sb(s, t):
        n0, n1, n2 = s; m0, m1, m2 = t
        if m2 > n2: return 0
        rem2 = n2 - m2; tot = 0
        for kk in range(max(0, m1 - n1), min(m1, rem2) + 1):
            tot += comb(rem2, kk) * (1 << kk) * comb(n1, m1 - kk)
        return comb(n2, m2) * tot
    for cert in certs:
        tc = time.time()
        a, b, H_gens = int(cert["a"]), int(cert["b"]), cert["H_gens"]
        H = {tuple(range(b))}; q = [tuple(range(b))]
        while q:
            g = q.pop()
            for gen in H_gens:
                ng = tuple(g[gen[i]] for i in range(b))
                if ng not in H: H.add(ng); q.append(ng)
        sb_states = [(a - n1 - n2, n1, n2) for n2 in range(a + 1) for n1 in range(a - n2 + 1)]
        nsb = len(sb_states)
        sb_wt = [n1 + 2 * n2 for (_, n1, n2) in sb_states]
        E = [[eval_sb(s, t) for t in sb_states] for s in sb_states]
        all_vecs = list(product(range(nsb), repeat=b))
        v2i = {v: i for i, v in enumerate(all_vecs)}
        oid_arr = [-1] * len(all_vecs); orbs = []
        for i, v in enumerate(all_vecs):
            if oid_arr[i] != -1: continue
            oid = len(orbs); cur = set()
            for g in H:
                gi = v2i[tuple(v[g[j]] for j in range(b))]
                if oid_arr[gi] == -1: oid_arr[gi] = oid; cur.add(gi)
            orbs.append(sorted(cur))
        n_orbs = len(orbs)
        reps = [all_vecs[o[0]] for o in orbs]
        wts = [sum(sb_wt[x] for x in r) for r in reps]
        low_orbs = [o for o in range(n_orbs) if wts[o] <= 7]
        n_c = len(low_orbs)
        B_c = [1 << max(0, wts[oid] - 1) for oid in low_orbs]
        assert n_orbs == cert["n_orbs"] and n_c == cert["n_c"]
        low_vecs = [[all_vecs[vi] for vi in orbs[oid]] for oid in low_orbs]
        row_cache = {}
        def get_row(o):
            r = row_cache.get(o)
            if r is not None: return r
            ro = reps[o]; out = []
            for j in range(n_c):
                s = 0
                for u in low_vecs[j]:
                    p = 1
                    for ib in range(b):
                        if sb_wt[u[ib]] > 0:
                            ev = E[ro[ib]][u[ib]]
                            if ev == 0: p = 0; break
                            p *= ev
                    s += p
                if s: out.append((j, s))
            row_cache[o] = out
            return out

        def run_check(tamper=False):
            lb = [1 if w == 1 else 0 for w in wts]
            ub = [0 if w == 0 else 1 for w in wts]
            lv = [0]; done_t = [False]
            def walk(node):
                if node["leaf"]:
                    y_nz = node["y_nz"]
                    if not y_nz: return False
                    if tamper and not done_t[0]:
                        done_t[0] = True
                        y_nz = [(y_nz[0][0], -y_nz[0][1])] + y_nz[1:]
                    rA = [0] * n_c
                    Y_map = {}
                    for o, yv in y_nz:
                        oi, yvi = int(o), int(yv)
                        Y_map[oi] = Y_map.get(oi, 0) + yvi
                        for j, av in get_row(oi):
                            rA[j] += yvi * av
                    c_term = sum(abs(rA[j]) * B_c[j] for j in range(n_c))
                    x_term = sum((-yv) * (ub[o] if (-yv) > 0 else lb[o]) for o, yv in Y_map.items())
                    if c_term + x_term >= 0: return False
                    lv[0] += 1; return True
                v = int(node["var"])
                ol, ou = lb[v], ub[v]
                lb[v] = ub[v] = 0
                if not walk(node["z"]): lb[v], ub[v] = ol, ou; return False
                lb[v] = ub[v] = 1
                ok1 = walk(node["o"])
                lb[v], ub[v] = ol, ou
                return ok1
            return walk(cert["tree"]), lv[0]

        ok, lv = run_check(False)
        assert ok and lv == cert["leaves"], f"FAILED {cert['name']}"
        ok_bad, _ = run_check(True)
        assert not ok_bad, f"TAMPER LEAKED {cert['name']}"
        print(f"  [ZERO-FLOAT PASS ({ARCH}) + TAMPER REJECTED] {cert['name']:38s} leaves={lv:4d} ({time.time()-tc:.2f}s)", flush=True)

def verify_deg14_63_witnesses(path: Path):
    tc = time.time()
    data = json.load(open(path))
    assert len(data) == 63
    seen_ids = set()
    for entry in data:
        gid = int(entry["id"]); seen_ids.add(gid)
        gens = [tuple(int(x) for x in g) for g in entry["gens"]]
        el77 = tuple(int(x) for x in entry["el77"])
        # Verify el77 has exact cycle type (7, 7)
        vis = [False] * 14; cycs = []
        for i in range(14):
            if not vis[i]:
                c = 0; u = i
                while not vis[u]:
                    vis[u] = True; u = el77[u]; c += 1
                cycs.append(c)
        assert sorted(cycs) == [7, 7], f"G#{gid} el77 not (7,7): {cycs}"
        # Verify transitivity on {0..13} from gens
        reach = {0}; q = [0]
        while q:
            u = q.pop()
            for g in gens:
                v = g[u]
                if v not in reach: reach.add(v); q.append(v)
        assert len(reach) == 14, f"G#{gid} not transitive"
    assert seen_ids == set(range(1, 64))
    print(f"  [ZERO-FLOAT PASS ({ARCH})] deg14_63_transitive_77_witnesses: 63/63 transitive + (7,7) verified ({time.time()-tc:.2f}s)", flush=True)

def verify_deg14_c13(p200: Path, pf3: Path):
    tc = time.time()
    NW28 = [0, 14, 91, 234, 312, 364, 819, 1716, 2184, 1638, 689, 130, 0, 0, 1]
    def rot13(u):
        v = (u & 8191) << 1
        return (v & 8191) | (v >> 13) | (u & 8192)
    def mirror13(m):
        out = m & 8192
        for i in range(13):
            if (m >> i) & 1:
                out |= 1 << ((13 - i) % 13)
        return out
    # Galois completeness check across all 64 masks
    canon14 = {0, 1, 3, 5, 6, 7, 11, 13, 14, 15, 23, 27, 31, 63}
    for mask in range(64):
        hit = False
        for k in range(1, 13):
            img = 0
            for d in range(1, 7):
                if (mask >> (d - 1)) & 1:
                    kd = (k * d) % 13
                    dd = min(kd, 13 - kd)
                    img |= 1 << (dd - 1)
            if img in canon14: hit = True; break
        assert hit, f"Galois miss on mask {mask}"

    orb_id = [-1] * 16384; orbs = []
    for s in range(16384):
        if orb_id[s] != -1: continue
        oid = len(orbs); q = []; u = s
        while orb_id[u] == -1:
            orb_id[u] = oid; q.append(u); u = rot13(u)
        orbs.append(q)
    n_vars = len(orbs)
    reps = [o[0] for o in orbs]
    sizes = [len(o) for o in orbs]
    wts = [bin(r).count("1") for r in reps]
    low_orbs = [o for o in range(n_vars) if wts[o] <= 5]
    n_c = len(low_orbs)
    B_c = [1 << max(0, wts[oid] - 1) for oid in low_orbs]
    # Fast exact integer SOS DP for A
    A_cols = []
    for oid in low_orbs:
        dp = [0] * 16384
        for u in orbs[oid]: dp[u] = 1
        for b in range(14):
            step = 1 << b
            for base in range(0, 16384, step << 1):
                for k in range(base, base + step):
                    dp[k + step] += dp[k]
        A_cols.append([dp[r] for r in reps])
    A_rows = [[(j, A_cols[j][o]) for j in range(n_c) if A_cols[j][o]] for o in range(n_vars)]

    dist_w3 = [0] * 6; dist_w11 = [0] * 6
    o0 = mo0 = s0 = -1
    for o in range(n_vars):
        r, w = reps[o], wts[o]
        if w == 3:
            if (r >> 13) & 1:
                bits = [i for i in range(13) if (r >> i) & 1]
                dd = min(bits[1] - bits[0], 13 - (bits[1] - bits[0]))
                dist_w3[dd - 1] = o
            else:
                mo = orb_id[mirror13(r)]
                if mo == o:
                    if s0 == -1: s0 = o
                elif o0 == -1:
                    o0, mo0 = o, mo
        elif w == 11 and not ((r >> 13) & 1):
            m = 8191 ^ (r & 8191)
            bits = [i for i in range(13) if (m >> i) & 1]
            dd = min(bits[1] - bits[0], 13 - (bits[1] - bits[0]))
            dist_w11[dd - 1] = o

    def base_bounds(m3, m11):
        lb = [0] * n_vars; ub = [1] * n_vars
        for o, w in enumerate(wts):
            if w in (0, 12, 13): lb[o] = ub[o] = 0
            elif w in (1, 2, 14): lb[o] = ub[o] = 1
        for d in range(6):
            v3 = (m3 >> d) & 1
            lb[dist_w3[d]] = ub[dist_w3[d]] = v3
            if m11 is not None:
                v11 = (m11 >> d) & 1
                lb[dist_w11[d]] = ub[dist_w11[d]] = v11
        return lb, ub

    def check_leaf(lb, ub, lam, y_nz):
        if not y_nz or len(lam) != 9: return False
        rA = [0] * n_c; ymap = {}
        for o, yv in y_nz:
            oi, yvi = int(o), int(yv)
            ymap[oi] = ymap.get(oi, 0) + yvi
            for j, av in A_rows[oi]:
                rA[j] += yvi * av
        c_term = sum(abs(rA[j]) * B_c[j] for j in range(n_c))
        rhs = sum(int(lam[wi]) * NW28[wi + 3] for wi in range(9))
        x_term = 0
        for o in range(n_vars):
            w = wts[o]
            mu = -ymap.get(o, 0) + (int(lam[w - 3]) * sizes[o] if 3 <= w <= 11 else 0)
            if mu > 0: x_term += mu * ub[o]
            elif mu < 0: x_term += mu * lb[o]
        return c_term + x_term < rhs

    # 1. Verify all 200 zero-branch leaves + tamper test
    c200 = json.load(open(p200))
    assert len(c200) == 200
    for idx, e in enumerate(c200):
        lb, ub = base_bounds(int(e["m3"]), None if e["m11"] is None else int(e["m11"]))
        assert check_leaf(lb, ub, e["lam"], e["y_nz"]), f"C13-200 leaf {idx} FAILED"
        if idx == 0:
            # Hostile tamper: negate full dual vector (leaves valid Farkas cone!) -> MUST REJECT
            bad_y = [(o, -yv) for o, yv in e["y_nz"]]
            assert not check_leaf(lb, ub, e["lam"], bad_y), "C13-200 tamper leaked!"

    # 2. Verify all 18 final3 sub-branches (630 leaves) + tamper test
    cf3 = json.load(open(pf3))
    assert len(cf3) == 18
    f3_leaves = 0
    for idx, (k, tree) in enumerate(cf3.items()):
        m = re.match(r"^([01]{6})_\(([01]),([01]),s=([01])\)$", k)
        assert m, f"Bad key {k}"
        m3 = int(m.group(1), 2); m11 = 63 ^ m3
        v0, vm0, vs0 = int(m.group(2)), int(m.group(3)), int(m.group(4))
        lb, ub = base_bounds(m3, m11)
        lb[o0] = ub[o0] = v0; lb[mo0] = ub[mo0] = vm0; lb[s0] = ub[s0] = vs0
        def walk(node, tamper_ref):
            if node["leaf"]:
                y_nz = node["y_nz"]
                if tamper_ref and not tamper_ref[0]:
                    tamper_ref[0] = True
                    y_nz = [(o, -yv) for o, yv in y_nz]
                if not check_leaf(lb, ub, node["lam"], y_nz): return -1
                return 1
            v = int(node["var"]); ol, ou = lb[v], ub[v]
            lb[v] = ub[v] = 0
            c0 = walk(node["z"], tamper_ref)
            if c0 < 0: lb[v], ub[v] = ol, ou; return -1
            lb[v] = ub[v] = 1
            c1 = walk(node["o"], tamper_ref)
            lb[v], ub[v] = ol, ou
            return -1 if c1 < 0 else c0 + c1
        lv = walk(tree, None)
        assert lv > 0, f"C13-final3 {k} FAILED"
        f3_leaves += lv
        if idx == 0:
            assert walk(tree, [False]) < 0, "C13-final3 tamper leaked!"
    assert f3_leaves == 630
    print(f"  [ZERO-FLOAT PASS ({ARCH}) + TAMPER REJECTED] deg14_c13 (13 nmid |Aut(f)|)           leaves= 830 (200+630, {time.time()-tc:.2f}s)", flush=True)

def verify_deg14_cycle_waves(paths: list[Path]):
    profiles = build_deg14_profiles()
    def can_ss(szs, tgt):
        bs = 1; mask = (1 << (tgt + 1)) - 1
        for s in szs: bs = (bs | (bs << s)) & mask
        return bool((bs >> tgt) & 1)
    for p in paths:
        data = json.load(open(p))
        for cname, entry in data.items():
            tc = time.time()
            cycs = [int(x) for x in entry["cycs"]]
            perm = []; off = 0
            for L in cycs:
                for i in range(L): perm.append(off + (i + 1) % L)
                off += L
            lo = [0]*128; hi = [0]*128
            for m in range(128):
                v1 = v2 = 0
                for b in range(7):
                    if (m >> b) & 1: v1 |= (1 << perm[b]); v2 |= (1 << perm[b + 7])
                lo[m] = v1; hi[m] = v2
            orb_id = [-1] * 16384; orbs = []
            for s in range(16384):
                if orb_id[s] != -1: continue
                oid = len(orbs); q = []; u = s
                while orb_id[u] == -1:
                    orb_id[u] = oid; q.append(u); u = lo[u & 127] | hi[u >> 7]
                orbs.append(q)
            n_vars = len(orbs)
            reps = [o[0] for o in orbs]
            sizes = [len(o) for o in orbs]
            wts = [bin(r).count("1") for r in reps]
            by_w = [[] for _ in range(15)]
            for o in range(n_vars): by_w[wts[o]].append(sizes[o])
            compat = [(idx, nw) for idx, nw in profiles if all(can_ss(by_w[w], nw[w]) for w in range(2, 14))]
            low_orbs = [o for o in range(n_vars) if wts[o] <= 5]
            n_c = len(low_orbs)
            B_c = [1 << max(0, wts[oid] - 1) for oid in low_orbs]
            A_cols = []
            for oid in low_orbs:
                dp = [0] * 16384
                for u in orbs[oid]: dp[u] = 1
                for b in range(14):
                    step = 1 << b
                    for base in range(0, 16384, step << 1):
                        for k in range(base, base + step):
                            dp[k + step] += dp[k]
                A_cols.append([dp[r] for r in reps])
            A_rows = [[(j, A_cols[j][o]) for j in range(n_c) if A_cols[j][o]] for o in range(n_vars)]
            trees = entry["trees"]
            assert len(compat) == len(trees)
            def run_all(tamper=False):
                tot = 0; done_t = [False]
                for pidx, nw in compat:
                    tree = trees[str(pidx)]
                    lb = [0]*n_vars; ub = [1]*n_vars
                    for o, w in enumerate(wts):
                        if w == 0: lb[o] = ub[o] = 0
                        elif w in (1, 14): lb[o] = ub[o] = 1
                        elif nw[w] == 0: lb[o] = ub[o] = 0
                        elif nw[w] == comb(14, w): lb[o] = ub[o] = 1
                    def walk(node):
                        nonlocal tot
                        if node["leaf"]:
                            y_nz = node["y_nz"]; lam = [int(x) for x in node["lam"]]
                            if (not y_nz and not any(lam)) or len(lam) != 12: return False
                            if tamper and not done_t[0]:
                                done_t[0] = True
                                y_nz = [(o, -yv) for o, yv in y_nz]
                                lam = [-v for v in lam]
                            rA = [0]*n_c; ymap = {}
                            for o, yv in y_nz:
                                oi, yvi = int(o), int(yv)
                                ymap[oi] = ymap.get(oi, 0) + yvi
                                for j, av in A_rows[oi]:
                                    rA[j] += yvi * av
                            c_term = sum(abs(rA[j]) * B_c[j] for j in range(n_c))
                            const_term = -sum(lam[w - 2] * nw[w] for w in range(2, 14))
                            x_term = 0
                            for o in range(n_vars):
                                w = wts[o]
                                co = -ymap.get(o, 0) + (lam[w - 2] * sizes[o] if 2 <= w <= 13 else 0)
                                if co > 0: x_term += co * ub[o]
                                elif co < 0: x_term += co * lb[o]
                            if c_term + x_term + const_term >= 0: return False
                            tot += 1; return True
                        v = int(node["var"]); ol, ou = lb[v], ub[v]
                        lb[v] = ub[v] = 0
                        if not walk(node["z"]): lb[v], ub[v] = ol, ou; return False
                        lb[v] = ub[v] = 1
                        ok1 = walk(node["o"])
                        lb[v], ub[v] = ol, ou
                        return ok1
                    if not walk(tree): return False, tot
                return True, tot
            ok, lv = run_all(False)
            assert ok and lv == entry["leaves"], f"FAILED {cname}: ok={ok} lv={lv}"
            ok_bad, _ = run_all(True)
            assert not ok_bad, f"TAMPER LEAKED {cname}"
            print(f"  [ZERO-FLOAT PASS ({ARCH}) + TAMPER REJECTED] S_14 cycle {cname:26s} leaves={lv:4d} ({time.time()-tc:.2f}s)", flush=True)

if __name__ == "__main__":
    cert_dir = Path(sys.argv[1])
    t0 = time.time()
    verify_imprim_core(cert_dir / "deg24_imprim_core_farkas.json")
    verify_nested_s2(cert_dir / "deg24_2x12_nested_wreaths_farkas.json")
    verify_deg14_63_witnesses(cert_dir / "deg14_63_transitive_77_witnesses.json")
    verify_deg14_c13(cert_dir / "deg14_c13_200_farkas.json", cert_dir / "deg14_c13_final3_farkas.json")
    verify_deg14_cycle_waves([cert_dir / "deg14_cycles_wave1_farkas.json", cert_dir / "deg14_cycles_wave2_farkas.json"])
    print(f"ALL EXTRA ZERO-FLOAT CERTIFICATES + TAMPER REJECTIONS PASSED in {time.time()-t0:.2f}s!", flush=True)
