from __future__ import annotations
import json, platform, sys, time
from math import comb
from fractions import Fraction as Q

# BLIND ZERO-FLOAT INDEPENDENT VERIFIER + HOSTILE TAMPER CONTROL
# FOR (n=14, d=5) SUBGROUP Z-FARKAS CERTIFICATES (ALL 29 KRAWTCHOUK PROFILES)!
N, D = 14, 5
ALL_MASKS = 1 << N
def K_wt(w, t, n=N):
    s = 0
    for j in range(min(w, t) + 1):
        if w - j <= n - t: s += ((-1) ** j) * comb(t, j) * comb(n - t, w - j)
    return s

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
    (91,234,312,364)
]
PROFILES = []
for idx, (n2, n3, n4, n5) in enumerate(seeds):
    base = [0, 14, n2, n3, n4, n5]
    A = [sum(Minv[t][u] * base[u] for u in range(6)) for t in range(6)]
    PROFILES.append((idx, [int(sum(Q(K_wt(w, t, N)) * A[t] for t in range(6))) for w in range(15)]))

def verify_cert(cert, tamper=False):
    gens = cert["gens"]
    tabs = []
    for perm in gens:
        lo = [0]*128; hi = [0]*128
        for m in range(128):
            v1 = v2 = 0
            for b in range(7):
                if (m >> b) & 1: v1 |= (1 << perm[b]); v2 |= (1 << perm[b + 7])
            lo[m] = v1; hi[m] = v2
        tabs.append((lo, hi))
    orb_id = [-1] * ALL_MASKS; orbs = []
    for start in range(ALL_MASKS):
        if orb_id[start] != -1: continue
        oid = len(orbs); orb_id[start] = oid; q = [start]; idx = 0
        while idx < len(q):
            u = q[idx]; idx += 1
            ulo = u & 127; uhi = u >> 7
            for lo, hi in tabs:
                v = lo[ulo] | hi[uhi]
                if orb_id[v] == -1: orb_id[v] = oid; q.append(v)
        orbs.append(q)
    n_vars = len(orbs)
    assert n_vars == cert["n_vars"]
    reps = [o[0] for o in orbs]
    sizes = [len(o) for o in orbs]
    wts = [bin(r).count("1") for r in reps]
    by_w = [[] for _ in range(15)]
    for o in range(n_vars): by_w[wts[o]].append(sizes[o])
    def can_ss(szs, tgt):
        bs = 1; mask = (1 << (tgt + 1)) - 1
        for s in szs: bs = (bs | (bs << s)) & mask
        return bool((bs >> tgt) & 1)
    compat = [(idx, nw) for idx, nw in PROFILES if all(can_ss(by_w[w], nw[w]) for w in range(2, 14))]
    assert len(compat) == cert["compat"]

    low_orbs = [o for o in range(n_vars) if wts[o] <= D]
    n_c = len(low_orbs)
    assert n_c == cert["n_c"]
    B_c = [1 << max(0, wts[oid] - 1) for oid in low_orbs]
    # Build sparse rows of A via subset enumeration on each representative rep[o] (wt <= 14 -> at most 2^14? No, fast: map each low_mask -> j!)
    low_map = {}
    for j, oid in enumerate(low_orbs):
        for m in orbs[oid]:
            low_map[m] = j
    # For each orbit o, row A[o][j] = #{u in orbs[low_orbs[j]] : u subset of reps[o]}!
    # Cache lazily per orbit o!
    row_cache = {}
    def get_row(o):
        r = row_cache.get(o)
        if r is not None: return r
        mask = reps[o]
        counts = {}
        # iterate over all subsets of mask of weight <= 5!
        bits = [b for b in range(N) if (mask >> b) & 1]
        nb = len(bits)
        # weight 0
        counts[low_map[0]] = 1
        for i1 in range(nb):
            m1 = 1 << bits[i1]
            j1 = low_map[m1]; counts[j1] = counts.get(j1, 0) + 1
            for i2 in range(i1 + 1, nb):
                m2 = m1 | (1 << bits[i2])
                j2 = low_map[m2]; counts[j2] = counts.get(j2, 0) + 1
                for i3 in range(i2 + 1, nb):
                    m3 = m2 | (1 << bits[i3])
                    j3 = low_map[m3]; counts[j3] = counts.get(j3, 0) + 1
                    for i4 in range(i3 + 1, nb):
                        m4 = m3 | (1 << bits[i4])
                        j4 = low_map[m4]; counts[j4] = counts.get(j4, 0) + 1
                        for i5 in range(i4 + 1, nb):
                            m5 = m4 | (1 << bits[i5])
                            j5 = low_map[m5]; counts[j5] = counts.get(j5, 0) + 1
        out = list(counts.items())
        row_cache[o] = out
        return out

    tot_lv = 0
    tampered_done = [False]
    for pidx, nw in compat:
        tree = cert["prof_trees"][str(pidx)]
        lb = [0]*n_vars; ub = [1]*n_vars
        for o in range(n_vars):
            w = wts[o]
            if w == 0 or (w == 12 and nw[12] == 0) or (w == 13 and nw[13] == 0): lb[o] = ub[o] = 0
            elif w == 1 or w == 14 or (w == 2 and nw[2] == 91): lb[o] = ub[o] = 1

        def check_node(node):
            nonlocal tot_lv
            if node["leaf"]:
                y_nz = node["y_nz"]; lam = [int(v) for v in node["lam"]]
                assert len(lam) == 12
                assert len(y_nz) > 0 or any(v != 0 for v in lam)
                if tamper and not tampered_done[0]:
                    tampered_done[0] = True
                    y_nz = [(o, -v) for o, v in y_nz]; lam = [-v for v in lam]
                rA = [0] * n_c
                Y_map = {}
                for o, yv in y_nz:
                    yv = int(yv)
                    Y_map[o] = Y_map.get(o, 0) + yv
                    for j, aoj in get_row(o):
                        rA[j] += yv * aoj
                c_term = sum(abs(rA[j]) * B_c[j] for j in range(n_c))
                const_term = -sum(lam[w - 2] * nw[w] for w in range(2, 14))
                x_term = 0
                for o in range(n_vars):
                    w = wts[o]
                    co = -Y_map.get(o, 0) + (lam[w - 2] * sizes[o] if 2 <= w <= 13 else 0)
                    if co > 0: x_term += co * ub[o]
                    elif co < 0: x_term += co * lb[o]
                if c_term + x_term + const_term >= 0: return False
                tot_lv += 1
                return True
            v = int(node["var"])
            ol, ou = lb[v], ub[v]
            lb[v] = ub[v] = 0
            ok0 = check_node(node["z"])
            lb[v] = ub[v] = 1
            ok1 = check_node(node["o"])
            lb[v], ub[v] = ol, ou
            return ok0 and ok1

        if not check_node(tree):
            return False, tot_lv
    return True, tot_lv

t0 = time.time()
certs = json.load(open(sys.argv[1]))
for cert in certs:
    tc = time.time()
    ok, lv = verify_cert(cert, tamper=False)
    assert ok and lv == cert["leaves"], f"FAILED {cert['name']} ok={ok} lv={lv}"
    ok_bad, _ = verify_cert(cert, tamper=True)
    assert not ok_bad, f"TAMPER LEAKED ON {cert['name']}"
    print(f"  [ZERO-FLOAT PASS ({platform.machine()}) + TAMPER REJECTED] {cert['name']:24s} profs={cert['compat']:2d}/29 leaves={lv:4d} ({time.time()-tc:.2f}s)", flush=True)
print(f"ALL {len(certs)} (14,5) SUBGROUP CERTIFICATES BLINDLY VERIFIED WITH 0 FLOATS in {time.time()-t0:.2f}s!", flush=True)
