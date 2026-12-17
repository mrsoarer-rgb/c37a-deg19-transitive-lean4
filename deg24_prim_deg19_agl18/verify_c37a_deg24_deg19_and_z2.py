"""Standalone Zero-Dependency Exact Verifier: Degree-24 Primitive Elimination (d=7),
Degree-19 Maximal-Transitive Elimination (d=6), and Unsymmetrized 9-Bit Degree-4 z_2 <= 1.

Pure Python 3.10+ standard library (zero external dependencies, zero floating-point arithmetic).
Runs deterministically and identically on x86_64-linux and aarch64-linux.

Certifies from first principles:
  1. Theorem 1 (Degree-24 Primitive Elimination at Degree 7):
     - PSL(2,23) generators -> |H|=6,072, even perms (<= A_24 <= S_24), exact P^1(F_23) maps
       (<= PGL(2,23)), 2-transitive (552/552), 3-homogeneous (2,024/2,024).
     - Extended binary Golay code G_24 built from scratch (dim=12, 4,096 words, exact weight
       distribution {0:1, 8:759, 12:2576, 16:759, 24:1}); all 3 generators preserve G_24 (<= M_24).
     - Full rebuild of all 105 orbits (w=2..7, 536,130 subsets), constructive subset-witness
       verification of 1,432/1,432 OPB rows (6 GCD-forced equalities + 1,426 inequalities), and
       exact 90-leaf max-depth-17 integer Farkas tree verification (U < R strictly at every leaf).
  2. Theorem 2 (Degree-19 Maximal-Transitive Elimination at Degree 6):
     - Exhaustive 32-case exact integer elimination of A_19 and S_19 weight-symmetric functions.
     - AGL(1,19) generators -> |G|=342, sharply 2-transitive (342/342), full rebuild of all
       141 orbits (w=2..6, 43,776 subsets), constructive subset-witness verification of
       1,882/1,882 OPB rows (2 GCD-forced equalities + 1,880 inequalities), and exact 283-leaf
       max-depth-24 integer Farkas tree verification (U < R strictly at every leaf).
  3. Theorem 3 (Unsymmetrized 9-Bit Degree-4 Missing-Pair Extremality z_2(f) <= 1):
     - Exhaustive S_9 classification of all C(36,2)=630 2-edge pairs into 2 orbits (378 disjoint,
       252 adjacent).
     - Exact verbatim rebuild of all 297 equations (two_disj_pairs.opb) and 292 equations
       (path_2.opb) in 502 vars; depth-0 single-leaf integer Farkas certification directly over
       [0,1]^502 for both.
     - Full exact Mobius + Walsh-Hadamard audit of sharpness witness H_9 (wt=224, deg=4,
       126 nonzero monomials, 29 of degree 4, unique missing pair {0,1} => z_2=1).
  4. Mandatory Tamper Controls (5/5 rejected): negative multiplier on >= row, incomplete branch,
     weakened leaf RHS, truncated depth-0 dual, and H_9 truth-table bit flip.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
import os
import sys
import time
from collections import Counter


def file_sha256(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def load_generators(path: str) -> tuple[int, list[list[int]]]:
    with open(path, "r", encoding="utf-8") as fh:
        lines = [ln.strip() for ln in fh if ln.strip() and not ln.strip().startswith("#")]
    n, k = map(int, lines[0].split())
    gens = [list(map(int, lines[1 + i].split())) for i in range(k)]
    for g in gens:
        assert len(g) == n and sorted(g) == list(range(n)), "Invalid permutation generator"
    return n, gens


def perm_is_even(p: list[int]) -> bool:
    vis = [False] * len(p)
    swaps = 0
    for i in range(len(p)):
        if not vis[i]:
            clen = 0
            cur = i
            while not vis[cur]:
                vis[cur] = True
                cur = p[cur]
                clen += 1
            swaps += clen - 1
    return (swaps & 1) == 0


def generate_group(n: int, gens: list[list[int]]) -> list[tuple[int, ...]]:
    ident = tuple(range(n))
    seen = {ident}
    group = [ident]
    for g in group:
        for gen in gens:
            ng = tuple(gen[x] for x in g)
            if ng not in seen:
                seen.add(ng)
                group.append(ng)
    return group


def make_3byte_lut(n: int, g: list[int]) -> tuple[list[int], list[int], list[int]]:
    lo = [0] * 256
    mid = [0] * 256
    hi = [0] * 256
    for m in range(256):
        v0 = v1 = v2 = 0
        for b in range(8):
            if (m >> b) & 1:
                if b < n:
                    v0 |= 1 << g[b]
                if b + 8 < n:
                    v1 |= 1 << g[b + 8]
                if b + 16 < n:
                    v2 |= 1 << g[b + 16]
        lo[m] = v0
        mid[m] = v1
        hi[m] = v2
    return lo, mid, hi


def build_orbits_by_min_mask(n: int, gens: list[list[int]], d: int):
    luts = [make_3byte_lut(n, g) for g in gens]
    orb_id: dict[int, int] = {}
    reps: list[tuple[int, int]] = []
    counts_by_w: list[int] = []
    total_subsets = 0
    for w in range(2, d + 1):
        w_orbs: list[tuple[int, list[int]]] = []
        w_subs = 0
        for comb_t in itertools.combinations(range(n), w):
            m = 0
            for i in comb_t:
                m |= 1 << i
            w_subs += 1
            if m in orb_id:
                continue
            q = [m]
            orb_id[m] = -1
            min_m = m
            for cur in q:
                if cur < min_m:
                    min_m = cur
                c0, c1, c2 = cur & 255, (cur >> 8) & 255, cur >> 16
                for lo, mid, hi in luts:
                    nm = lo[c0] | mid[c1] | hi[c2]
                    if nm not in orb_id:
                        orb_id[nm] = -1
                        q.append(nm)
            w_orbs.append((min_m, q))
        assert w_subs == math.comb(n, w)
        total_subsets += w_subs
        w_orbs.sort(key=lambda t: t[0])
        counts_by_w.append(len(w_orbs))
        for min_m, q in w_orbs:
            oid = len(reps)
            reps.append((w, min_m))
            for x in q:
                orb_id[x] = oid
    assert len(orb_id) == total_subsets
    return orb_id, reps, counts_by_w, total_subsets


def parse_opb(path: str) -> tuple[int, list[tuple[str, int, tuple[tuple[int, int], ...]]]]:
    nvars = None
    ncons = None
    rows: list[tuple[str, int, tuple[tuple[int, int], ...]]] = []
    with open(path, "r", encoding="utf-8") as fh:
        for raw in fh:
            ln = raw.strip()
            if not ln:
                continue
            if ln.startswith("*"):
                if "#variable=" in ln and "#constraint=" in ln:
                    parts = ln.split()
                    for idx, tok in enumerate(parts):
                        if tok == "#variable=":
                            nvars = int(parts[idx + 1])
                        elif tok == "#constraint=":
                            ncons = int(parts[idx + 1])
                continue
            assert ln.endswith(";"), f"Missing semicolon: {ln}"
            ln = ln[:-1].strip()
            if ">=" in ln:
                op = ">="
                lhs, rhs_s = ln.split(">=")
            elif "=" in ln:
                op = "="
                lhs, rhs_s = ln.split("=")
            else:
                raise ValueError(f"Unsupported OPB operator: {ln}")
            rhs = int(rhs_s.strip())
            toks = lhs.split()
            assert len(toks) % 2 == 0
            terms: dict[int, int] = {}
            for i in range(0, len(toks), 2):
                c = int(toks[i])
                vtok = toks[i + 1]
                assert vtok.startswith("x")
                v = int(vtok[1:]) - 1
                assert v >= 0
                terms[v] = terms.get(v, 0) + c
            nz = tuple(sorted((v, c) for v, c in terms.items() if c != 0))
            rows.append((op, rhs, nz))
    assert nvars is not None and ncons is not None
    assert len(rows) == ncons
    for _, _, nz in rows:
        for v, _ in nz:
            assert 0 <= v < nvars
    return nvars, rows


def hockey_stick_rows_for_subset(
    s_bits: list[int], d: int, orb_id: dict[int, int]
) -> list[tuple[str, int, tuple[tuple[int, int], ...]]]:
    k = len(s_bits)
    assert k > d
    c1 = k * ((-1) ** (d - 1)) * math.comb(k - 2, d - 1)
    coeffs: dict[int, int] = {}
    for w in range(2, d + 1):
        wt = ((-1) ** (d - w)) * math.comb(k - w - 1, d - w)
        if wt == 0:
            continue
        for sub in itertools.combinations(s_bits, w):
            m = 0
            for b in sub:
                m |= 1 << b
            oid = orb_id[m]
            coeffs[oid] = coeffs.get(oid, 0) + wt
    nz = [(v, c) for v, c in sorted(coeffs.items()) if c != 0]
    if not nz:
        return []
    g = 0
    for _, c in nz:
        g = math.gcd(g, abs(c))
    lo, hi = -c1, 1 - c1
    if g >= 2:
        d_lo = (lo % g == 0)
        d_hi = (hi % g == 0)
        if d_lo and not d_hi:
            return [("=", lo // g, tuple((v, c // g) for v, c in nz))]
        if d_hi and not d_lo:
            return [("=", hi // g, tuple((v, c // g) for v, c in nz))]
    return [
        (">=", lo, tuple(nz)),
        (">=", -hi, tuple((v, -c) for v, c in nz)),
    ]


def verify_all_opb_rows_from_subsets(
    n: int,
    d: int,
    k_max: int,
    orb_id: dict[int, int],
    reps: list[tuple[int, int]],
    rows: list[tuple[str, int, tuple[tuple[int, int], ...]]],
) -> dict:
    target_set = set(rows)
    assert len(target_set) == len(rows)
    matched: set[tuple[str, int, tuple[tuple[int, int], ...]]] = set()
    witness_by_k: dict[int, int] = {}
    prev_masks = [m for w, m in reps if w == d]
    for k in range(d + 1, k_max + 1):
        cand_masks: set[int] = set()
        for pm in prev_masks:
            for b in range(n):
                if not ((pm >> b) & 1):
                    cand_masks.add(pm | (1 << b))
        next_reps: dict[tuple[tuple[int, int], ...], int] = {}
        k_hits = 0
        for m in sorted(cand_masks):
            s_bits = [i for i in range(n) if (m >> i) & 1]
            wd_cnt: dict[int, int] = {}
            for sub in itertools.combinations(s_bits, d):
                sm = 0
                for b in sub:
                    sm |= 1 << b
                oid = orb_id[sm]
                wd_cnt[oid] = wd_cnt.get(oid, 0) + 1
            sig = tuple(sorted(wd_cnt.items()))
            if sig in next_reps:
                continue
            next_reps[sig] = m
            for dr in hockey_stick_rows_for_subset(s_bits, d, orb_id):
                if dr in target_set and dr not in matched:
                    matched.add(dr)
                    k_hits += 1
        witness_by_k[k] = k_hits
        prev_masks = list(next_reps.values())
        if len(matched) == len(target_set):
            break
    assert len(matched) == len(target_set)
    return {
        "rows_total": len(rows),
        "rows_verified_from_witness_subsets": len(matched),
        "matched_by_k": {str(k): v for k, v in sorted(witness_by_k.items())},
    }


def verify_farkas_tree(
    nvars: int,
    rows: list[tuple[str, int, tuple[tuple[int, int], ...]]],
    tree: dict,
) -> dict:
    leaves = 0
    max_depth = 0
    max_abs_mult = 0
    total_mults = 0
    min_gap = None

    def walk(node: dict, lo: list[int], hi: list[int], depth: int):
        nonlocal leaves, max_depth, max_abs_mult, total_mults, min_gap
        if depth > max_depth:
            max_depth = depth
        if not isinstance(node, dict) or "leaf" not in node or type(node["leaf"]) is not bool:
            raise ValueError("Malformed certificate node")
        if node["leaf"]:
            mults = node.get("mults")
            if not isinstance(mults, list) or len(mults) == 0:
                raise ValueError("Empty or invalid leaf multipliers")
            c: dict[int, int] = {}
            R = 0
            seen_r: set[int] = set()
            for pair in mults:
                if not isinstance(pair, list) or len(pair) != 2:
                    raise ValueError("Malformed multiplier pair")
                r, y = pair
                if type(r) is not int or type(y) is not int:
                    raise ValueError(f"Non-int multiplier entry: {pair!r}")
                if r < 0 or r >= len(rows):
                    raise ValueError(f"Row index out of range: {r}")
                if r in seen_r:
                    raise ValueError(f"Duplicate row index {r} in leaf")
                seen_r.add(r)
                op, rhs, nz = rows[r]
                if op == ">=" and y < 0:
                    raise ValueError(f"Negative multiplier {y} on >= row {r}")
                if abs(y) > max_abs_mult:
                    max_abs_mult = abs(y)
                if y != 0:
                    total_mults += 1
                    R += y * rhs
                    for v, a in nz:
                        c[v] = c.get(v, 0) + y * a
            U = 0
            for v, cv in c.items():
                if cv > 0:
                    U += cv * hi[v]
                elif cv < 0:
                    U += cv * lo[v]
            gap = R - U
            if gap <= 0:
                raise ValueError(f"Farkas leaf FAILED: U={U} >= R={R} (gap={gap})")
            if min_gap is None or gap < min_gap:
                min_gap = gap
            leaves += 1
            return

        if "var" not in node or "lo" not in node or "hi" not in node:
            raise ValueError("Internal node missing var/lo/hi")
        v = node["var"]
        if type(v) is not int or v < 0 or v >= nvars:
            raise ValueError(f"Invalid branch var: {v!r}")
        if lo[v] == hi[v]:
            raise ValueError(f"Redundant branch on already-fixed var {v}")
        old_hi = hi[v]
        hi[v] = 0
        walk(node["lo"], lo, hi, depth + 1)
        hi[v] = old_hi

        old_lo = lo[v]
        lo[v] = 1
        walk(node["hi"], lo, hi, depth + 1)
        lo[v] = old_lo

    walk(tree, [0] * nvars, [1] * nvars, 0)
    return {
        "leaves": leaves,
        "max_depth": max_depth,
        "total_nonzero_mults": total_mults,
        "max_abs_mult": max_abs_mult,
        "min_strict_gap_R_minus_U": min_gap,
    }


def audit_theorem_1_deg24(base: str) -> dict:
    tdir = os.path.join(base, "deg24_primitive_theorem")
    gpath = os.path.join(tdir, "g24_psl2_23.txt")
    opath = os.path.join(tdir, "24_7_g24_psl2_23.opb")
    cpath = os.path.join(tdir, "24_7_g24_psl2_23.cert.json")

    n, gens = load_generators(gpath)
    assert n == 24 and len(gens) == 3
    exp_g0 = [(z + 1) % 23 for z in range(23)] + [23]
    exp_g1 = [(2 * z) % 23 for z in range(23)] + [23]
    exp_g2 = [23] + [(-pow(z, -1, 23)) % 23 for z in range(1, 23)] + [0]
    assert gens[0] == exp_g0 and gens[1] == exp_g1 and gens[2] == exp_g2
    assert all(perm_is_even(g) for g in gens)

    H = generate_group(24, gens)
    assert len(H) == 6072
    pairs = {(g[0], g[1]) for g in H}
    assert len(pairs) == 552
    triples = {tuple(sorted((g[0], g[1], g[2]))) for g in H}
    assert len(triples) == 2024

    # Extended binary Golay code G_24 from scratch
    qr23 = {(x * x) % 23 for x in range(1, 23)}
    raw_vecs = [(1 << 24) - 1]
    for s in range(23):
        v = 1 << 23
        for q in qr23:
            v |= 1 << ((q + s) % 23)
        raw_vecs.append(v)
    basis: list[int] = []
    for v in raw_vecs:
        x = v
        for b in basis:
            msb = b.bit_length() - 1
            if (x >> msb) & 1:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    assert len(basis) == 12
    codewords = [0]
    for b in basis:
        codewords.extend([cw ^ b for cw in codewords])
    assert len(codewords) == 4096
    wt_dist = Counter(cw.bit_count() for cw in codewords)
    assert dict(wt_dist) == {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1}
    cw_set = set(codewords)
    for g in gens:
        for b in basis:
            img = 0
            for i in range(24):
                if (b >> i) & 1:
                    img |= 1 << g[i]
            assert img in cw_set

    orb_id, reps, counts_by_w, total_subsets = build_orbits_by_min_mask(24, gens, 7)
    assert counts_by_w == [1, 1, 5, 7, 34, 57] and len(reps) == 105 and total_subsets == 536130

    nvars, rows = parse_opb(opath)
    assert nvars == 105 and len(rows) == 1432
    eq_cnt = sum(1 for op, _, _ in rows if op == "=")
    ge_cnt = sum(1 for op, _, _ in rows if op == ">=")
    assert eq_cnt == 6 and ge_cnt == 1426

    row_match = verify_all_opb_rows_from_subsets(24, 7, 10, orb_id, reps, rows)

    with open(cpath, "r", encoding="utf-8") as fh:
        cert = json.load(fh)
    assert cert["vars"] == 105 and cert["cons"] == 1432
    farkas = verify_farkas_tree(nvars, rows, cert["tree"])
    assert farkas["leaves"] == 90 and farkas["max_depth"] == 17

    return {
        "group_order": len(H),
        "all_gens_even_A24": True,
        "p1_f23_verified": True,
        "pairs_2trans": len(pairs),
        "triples_3hom": len(triples),
        "golay_dim": len(basis),
        "golay_wt_dist": {str(k): v for k, v in sorted(wt_dist.items())},
        "preserves_G24_M24": True,
        "orbits_by_w": counts_by_w,
        "total_subsets_w2_to_7": total_subsets,
        "opb_eq_rows": eq_cnt,
        "opb_ge_rows": ge_cnt,
        "row_reconstruction": row_match,
        "farkas": farkas,
        "sha256_inputs": {
            "g24_psl2_23.txt": file_sha256(gpath),
            "24_7_g24_psl2_23.opb": file_sha256(opath),
            "24_7_g24_psl2_23.cert.json": file_sha256(cpath),
        },
        "_tamper_ctx": (nvars, rows, cert["tree"]),
    }


def audit_theorem_2_deg19(base: str) -> dict:
    sym_valid = 0
    for assign in itertools.product((0, 1), repeat=5):
        vals = [0, 1] + list(assign)
        ok = True
        for k in range(7, 20):
            pk = 0
            for t in range(7):
                pk += ((-1) ** (6 - t)) * math.comb(k - t - 1, 6 - t) * vals[t]
            if pk not in (0, 1):
                ok = False
                break
        if ok:
            sym_valid += 1
    assert sym_valid == 0

    tdir = os.path.join(base, "deg19_agl18_theorem")
    gpath = os.path.join(tdir, "g19_agl1_19_18.txt")
    opath = os.path.join(tdir, "19_6_g19_agl1_19_18.opb")
    cpath = os.path.join(tdir, "19_6_g19_agl1_19_18.cert.json")

    n, gens = load_generators(gpath)
    assert n == 19 and len(gens) == 2
    assert gens[0] == [(z + 1) % 19 for z in range(19)]
    assert gens[1] == [(2 * z) % 19 for z in range(19)]

    G = generate_group(19, gens)
    assert len(G) == 342
    pairs = {(g[0], g[1]) for g in G}
    assert len(pairs) == 342

    orb_id, reps, counts_by_w, total_subsets = build_orbits_by_min_mask(19, gens, 6)
    assert len(reps) == 141 and total_subsets == 43776

    nvars, rows = parse_opb(opath)
    assert nvars == 141 and len(rows) == 1882
    eq_cnt = sum(1 for op, _, _ in rows if op == "=")
    ge_cnt = sum(1 for op, _, _ in rows if op == ">=")
    assert eq_cnt == 2 and ge_cnt == 1880

    row_match = verify_all_opb_rows_from_subsets(19, 6, 10, orb_id, reps, rows)

    with open(cpath, "r", encoding="utf-8") as fh:
        cert = json.load(fh)
    assert cert["vars"] == 141 and cert["cons"] == 1882
    farkas = verify_farkas_tree(nvars, rows, cert["tree"])
    assert farkas["leaves"] == 283 and farkas["max_depth"] == 24

    return {
        "a19_s19_exhaustive_32_valid": sym_valid,
        "group_order": len(G),
        "sharply_2trans_pairs": len(pairs),
        "orbits_by_w": counts_by_w,
        "total_subsets_w2_to_6": total_subsets,
        "opb_eq_rows": eq_cnt,
        "opb_ge_rows": ge_cnt,
        "row_reconstruction": row_match,
        "farkas": farkas,
        "sha256_inputs": {
            "g19_agl1_19_18.txt": file_sha256(gpath),
            "19_6_g19_agl1_19_18.opb": file_sha256(opath),
            "19_6_g19_agl1_19_18.cert.json": file_sha256(cpath),
        },
        "_tamper_ctx": (nvars, rows, cert["tree"]),
    }


def build_mobius_rows_9bit(missing_pairs: list[tuple[int, int]]):
    masks_ge2 = [m for m in range(512) if m.bit_count() >= 2]
    assert len(masks_ge2) == 502
    m2v = {m: idx for idx, m in enumerate(masks_ge2)}
    pair_masks = [(1 << a) | (1 << b) for a, b in missing_pairs]
    rows: list[tuple[str, int, tuple[tuple[int, int], ...]]] = []
    for s in range(512):
        k = s.bit_count()
        include = (k >= 5) or (k == 4 and any((s & pm) == pm for pm in pair_masks))
        if not include:
            continue
        terms = []
        sub = s
        while sub:
            t_wt = sub.bit_count()
            if t_wt >= 2:
                sgn = 1 if ((k - t_wt) & 1) == 0 else -1
                terms.append((m2v[sub], sgn))
            sub = (sub - 1) & s
        terms.sort()
        rhs = k if (k & 1) == 0 else -k
        rows.append(("=", rhs, tuple(terms)))
    return m2v, rows


def audit_theorem_3_deg4_z2(base: str) -> dict:
    all_edges = list(itertools.combinations(range(9), 2))
    disj_cnt = adj_cnt = 0
    for i in range(len(all_edges)):
        e1 = set(all_edges[i])
        for j in range(i + 1, len(all_edges)):
            ov = len(e1 & set(all_edges[j]))
            if ov == 0:
                disj_cnt += 1
            elif ov == 1:
                adj_cnt += 1
            else:
                raise AssertionError("Impossible edge overlap")
    assert disj_cnt + adj_cnt == 630

    tdir = os.path.join(base, "deg4_z2_theorem")
    cases_out = {}
    tamper_path2_ctx = None
    for cname, mpairs, exp_cons, exp_nnz, exp_max_y in (
        ("two_disj_pairs", [(0, 1), (2, 3)], 297, 243, 958),
        ("path_2", [(0, 1), (1, 2)], 292, 258, 1172),
    ):
        opath = os.path.join(tdir, f"{cname}.opb")
        cpath = os.path.join(tdir, f"{cname}.cert.json")
        _, expected_rows = build_mobius_rows_9bit(mpairs)
        nvars, opb_rows = parse_opb(opath)
        assert nvars == 502 and len(opb_rows) == exp_cons
        assert opb_rows == expected_rows

        with open(cpath, "r", encoding="utf-8") as fh:
            cert = json.load(fh)
        assert cert["vars"] == 502 and cert["cons"] == exp_cons
        farkas = verify_farkas_tree(nvars, opb_rows, cert["tree"])
        assert farkas["leaves"] == 1 and farkas["max_depth"] == 0
        assert farkas["total_nonzero_mults"] == exp_nnz and farkas["max_abs_mult"] == exp_max_y
        cases_out[cname] = {
            "cons": len(opb_rows),
            "verbatim_mobius_match": True,
            "farkas": farkas,
            "opb_sha256": file_sha256(opath),
            "cert_sha256": file_sha256(cpath),
        }
        if cname == "path_2":
            tamper_path2_ctx = (nvars, opb_rows, cert["tree"])

    h9_path = os.path.join(tdir, "h9_sharpness_witness.json")
    with open(h9_path, "r", encoding="utf-8") as fh:
        h9_doc = json.load(fh)
    tt = h9_doc["truth_table"]
    assert isinstance(tt, list) and len(tt) == 512
    assert all(type(x) is int and x in (0, 1) for x in tt)
    assert tt[0] == 0 and all(tt[1 << i] == 1 for i in range(9))
    hw = sum(tt)
    assert hw == 224

    mob = list(tt)
    for bit in range(9):
        step = 1 << bit
        for m in range(512):
            if m & step:
                mob[m] -= mob[m ^ step]
    max_deg = max(m.bit_count() for m in range(512) if mob[m] != 0)
    assert max_deg == 4
    nnz_mono = sum(1 for c in mob if c != 0)
    deg4_mono = sum(1 for m in range(512) if m.bit_count() == 4 and mob[m] != 0)
    max_abs_c = max(abs(c) for c in mob)
    assert nnz_mono == 126 and deg4_mono == 29 and max_abs_c == 1

    missing_pairs_h9 = []
    for i in range(9):
        for j in range(i + 1, 9):
            pm = (1 << i) | (1 << j)
            if not any(m.bit_count() == 4 and (m & pm) == pm and mob[m] != 0 for m in range(512)):
                missing_pairs_h9.append([i, j])
    assert missing_pairs_h9 == [[0, 1]]

    walsh = [1 - 2 * x for x in tt]
    for bit in range(9):
        step = 1 << bit
        for m in range(0, 512, 2 * step):
            for k in range(step):
                a, b = walsh[m + k], walsh[m + k + step]
                walsh[m + k] = a + b
                walsh[m + k + step] = a - b
    walsh_spec = Counter(abs(w) for w in walsh)
    assert dict(walsh_spec) == {0: 460, 64: 48, 128: 4}

    _, rows_01 = build_mobius_rows_9bit([(0, 1)])
    x_h9 = [tt[m] for m in range(512) if m.bit_count() >= 2]
    assert len(rows_01) == 277
    for _, rhs, nz in rows_01:
        assert sum(c * x_h9[v] for v, c in nz) == rhs
    _, rows_disj = build_mobius_rows_9bit([(0, 1), (2, 3)])
    disj_viol = sum(1 for _, rhs, nz in rows_disj if sum(c * x_h9[v] for v, c in nz) != rhs)
    _, rows_p2 = build_mobius_rows_9bit([(0, 1), (1, 2)])
    p2_viol = sum(1 for _, rhs, nz in rows_p2 if sum(c * x_h9[v] for v, c in nz) != rhs)
    assert disj_viol > 0 and p2_viol > 0

    tt_bad = list(tt)
    tt_bad[511] ^= 1
    mob_bad = list(tt_bad)
    for bit in range(9):
        step = 1 << bit
        for m in range(512):
            if m & step:
                mob_bad[m] -= mob_bad[m ^ step]
    assert max(m.bit_count() for m in range(512) if mob_bad[m] != 0) > 4

    return {
        "two_edge_classification": {"disjoint_pairs": disj_cnt, "adjacent_pairs": adj_cnt, "total": 630},
        "cases": cases_out,
        "h9_sharpness": {
            "hamming_weight": hw,
            "degree": max_deg,
            "nnz_monomials": nnz_mono,
            "deg4_monomials": deg4_mono,
            "max_abs_coeff": max_abs_c,
            "missing_pairs": missing_pairs_h9,
            "z2": len(missing_pairs_h9),
            "walsh_abs_spectrum": {str(k): v for k, v in sorted(walsh_spec.items())},
            "satisfies_277_single_pair_eqs": True,
            "violates_two_disj_eqs": disj_viol,
            "violates_path2_eqs": p2_viol,
            "tamper_bitflip_breaks_deg4": True,
            "sha256": file_sha256(h9_path),
        },
        "_tamper_ctx": tamper_path2_ctx,
    }


def run_tamper_controls(t1_ctx, t2_ctx, t3_ctx) -> dict:
    nvars1, rows1, tree1 = t1_ctx
    bad_tree1 = json.loads(json.dumps(tree1))
    cur = bad_tree1
    while not cur["leaf"]:
        cur = cur["lo"]
    for pair in cur["mults"]:
        r, y = pair
        if rows1[r][0] == ">=" and y > 0:
            pair[1] = -y
            break
    c1 = False
    try:
        verify_farkas_tree(nvars1, rows1, bad_tree1)
    except ValueError as e:
        c1 = "Negative multiplier" in str(e)
    assert c1

    bad_tree1b = json.loads(json.dumps(tree1))
    del bad_tree1b["hi"]
    c2 = False
    try:
        verify_farkas_tree(nvars1, rows1, bad_tree1b)
    except ValueError as e:
        c2 = "missing var/lo/hi" in str(e)
    assert c2

    nvars2, rows2, tree2 = t2_ctx
    rows2_bad = list(rows2)
    cur2 = tree2
    while not cur2["leaf"]:
        cur2 = cur2["lo"]
    r_hit, y_hit = cur2["mults"][0]
    op, rhs, nz = rows2_bad[r_hit]
    rows2_bad[r_hit] = (op, rhs - (10**9 if y_hit > 0 else -(10**9)), nz)
    c3 = False
    try:
        verify_farkas_tree(nvars2, rows2_bad, tree2)
    except ValueError as e:
        c3 = "Farkas leaf FAILED" in str(e)
    assert c3

    nvars3, rows3, tree3 = t3_ctx
    bad_tree3 = {"leaf": True, "mults": [tree3["mults"][0]]}
    c4 = False
    try:
        verify_farkas_tree(nvars3, rows3, bad_tree3)
    except ValueError as e:
        c4 = "Farkas leaf FAILED" in str(e)
    assert c4

    return {
        "tamper1_neg_ge_mult_rejected": c1,
        "tamper2_incomplete_branch_rejected": c2,
        "tamper3_weakened_deg19_leaf_rejected": c3,
        "tamper4_broken_depth0_dual_rejected": c4,
    }


def main():
    t0 = time.perf_counter()
    default_data = os.path.join(os.path.dirname(os.path.abspath(__file__)), "data")
    base = sys.argv[1] if len(sys.argv) > 1 and os.path.isdir(sys.argv[1]) else default_data
    out_json = sys.argv[2] if len(sys.argv) > 2 else (sys.argv[1] if len(sys.argv) > 1 and not os.path.isdir(sys.argv[1]) else None)

    r1 = audit_theorem_1_deg24(base)
    r2 = audit_theorem_2_deg19(base)
    r3 = audit_theorem_3_deg4_z2(base)
    tamper = run_tamper_controls(r1.pop("_tamper_ctx"), r2.pop("_tamper_ctx"), r3.pop("_tamper_ctx"))

    report = {
        "theorem_1_deg24_primitive": r1,
        "theorem_2_deg19_agl18": r2,
        "theorem_3_deg4_m9_z2": r3,
        "tamper_controls": tamper,
        "ALL_C37A_DEG24_DEG19_Z2_CERTIFIED": True,
    }
    canon = json.dumps(report, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    sha = hashlib.sha256(canon).hexdigest()
    print(f"ALL_C37A_DEG24_DEG19_Z2_CERTIFIED=True elapsed={time.perf_counter()-t0:.3f}s canonical_sha256={sha}")
    if out_json:
        report["canonical_sha256"] = sha
        with open(out_json, "w", encoding="utf-8", newline="\n") as fh:
            json.dump(report, fh, indent=2, sort_keys=True, allow_nan=False)


if __name__ == "__main__":
    main()
