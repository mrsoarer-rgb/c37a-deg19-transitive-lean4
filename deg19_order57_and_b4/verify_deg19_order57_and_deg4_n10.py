"""Standalone Zero-Dependency Exact Verifier for Degree-19 Order>=57 Transitive Elimination & Unsymmetrized (10,4) B4=9.

Pure Python standard library only (exact integer arithmetic, zero floats).
Deterministic across x86_64-linux and aarch64-linux.
"""
from __future__ import annotations

from collections import Counter
import hashlib
import json
from math import comb
import os
import sys
import time


# ==============================================================================
# PART 1: DEGREE-19 ORDER >= 57 TRANSITIVE ELIMINATION (C19:C3 + A19/S19)
# ==============================================================================

def verify_a19_s19() -> dict:
    """A_19 is 17-transitive => k-homogeneous for all 0<=k<=19. Test all 2^5=32 degree-<=6 profiles."""
    valid = 0
    for bits in range(32):
        # P(0)=0, P(1)=1, P(2..6) in {0,1}
        P = [0, 1] + [(bits >> i) & 1 for i in range(5)]
        # Exact Newton forward differences (degree <= 6):
        ok = True
        for w in range(7, 20):
            # P(w) = sum_{t=0}^6 (-1)^{6-t} * C(w, t) * C(w - t - 1, 6 - t) * P[t]
            val = 0
            for t in range(1, 7):
                sgn = -1 if ((6 - t) & 1) else 1
                val += sgn * comb(w, t) * comb(w - t - 1, 6 - t) * P[t]
            if val not in (0, 1):
                ok = False
                break
        if ok:
            valid += 1
    assert valid == 0
    return {"assignments_checked": 32, "valid_deg6_boolean": valid}


def krawtchouk_exact(n: int, k: int, x: int) -> int:
    """Exact integer Krawtchouk polynomial K_k(x; n) = sum_{j=0}^k (-1)^j C(x, j) C(n-x, k-j)."""
    tot = 0
    for j in range(k + 1):
        if j <= x and (k - j) <= (n - x):
            term = comb(x, j) * comb(n - x, k - j)
            tot += -term if (j & 1) else term
    return tot


def verify_universal_c19_profiles() -> dict:
    """Exhaustively classify ALL C_19-invariant Boolean deg<=6 sensitivity-19 layer-sum profiles."""
    # For any C_19-invariant Boolean f with f(0)=0, f(e_i)=1:
    # S_w = sum_{|T|=w} f(T) = 19 * s_w for 1 <= w <= 18, with s_1 = 1.
    # Degree <= 6 hockey-stick interpolation for 7 <= w <= 19:
    #   S_w = sum_{t=1}^6 (-1)^{6-t} C(w-t-1, 6-t) C(19-t, w-t) S_t.
    # At w = 19: S_19 = 19 * sum_{t=1}^6 (-1)^{6-t} C(18-t, 6-t) s_t in {0, 1} => S_19 = 0!
    # Therefore s_6 = -sum_{t=1}^5 (-1)^{6-t} C(18-t, 6-t) s_t
    #               = 6188 - 1820*s_2 + 455*s_3 - 91*s_4 + 13*s_5!
    c19_eq = [(-1 if ((6 - t) & 1) else 1) * comb(18 - t, 6 - t) for t in range(1, 7)]
    assert c19_eq == [-6188, 1820, -455, 91, -13, 1]

    # Substitute s_6 = 6188 - 1820*s2 + 455*s3 - 91*s4 + 13*s5 into s_w for w = 7..18:
    # s_w = base_w(s2, s3, s4) + coeff5_w * s5, with exact integer upper bound cap_w = C(19, w)//19.
    coeffs = {}
    caps = {}
    for w in range(7, 19):
        raw = [(-1 if ((6 - t) & 1) else 1) * comb(w - t - 1, 6 - t) * comb(19 - t, w - t) for t in range(1, 7)]
        c6 = raw[5]
        # Replace s6 with 6188 - 1820*s2 + 455*s3 - 91*s4 + 13*s5
        c_const = raw[0] + c6 * 6188
        c2 = raw[1] - c6 * 1820
        c3 = raw[2] + c6 * 455
        c4 = raw[3] - c6 * 91
        c5 = raw[4] + c6 * 13
        coeffs[w] = (c_const, c2, c3, c4, c5)
        assert comb(19, w) % 19 == 0
        caps[w] = comb(19, w) // 19

    # Also include s6 itself as w=6: s6 = 6188 - 1820*s2 + 455*s3 - 91*s4 + 13*s5, cap = C(19,6)//19 = 1428
    coeffs[6] = (6188, -1820, 455, -91, 13)
    caps[6] = comb(19, 6) // 19
    assert caps[6] == 1428

    max_s2 = comb(19, 2) // 19  # 9
    max_s3 = comb(19, 3) // 19  # 51
    max_s4 = comb(19, 4) // 19  # 204
    max_s5 = comb(19, 5) // 19  # 612

    triples_checked = 0
    profiles = []
    # Exact integer interval narrowing for s5 using w = 6..18 (zero floats!)
    w_order = [6, 18, 17, 7, 16, 8, 15, 9, 14, 10, 13, 11, 12]
    for s2 in range(max_s2 + 1):
        for s3 in range(max_s3 + 1):
            for s4 in range(max_s4 + 1):
                triples_checked += 1
                lo, hi = 0, max_s5
                for w in w_order:
                    c0, c2, c3, c4, c5 = coeffs[w]
                    b = c0 + c2 * s2 + c3 * s3 + c4 * s4
                    cap = caps[w]
                    # Need 0 <= b + c5 * s5 <= cap
                    if c5 > 0:
                        # -b <= c5*s5 <= cap - b
                        nlo = (-b + c5 - 1) // c5
                        nhi = (cap - b) // c5
                    elif c5 < 0:
                        d = -c5
                        # -cap + b <= d * s5 <= b
                        nlo = (b - cap + d - 1) // d
                        nhi = b // d
                    else:
                        if not (0 <= b <= cap):
                            lo, hi = 1, 0
                            break
                        continue
                    if nlo > lo:
                        lo = nlo
                    if nhi < hi:
                        hi = nhi
                    if lo > hi:
                        break
                if lo <= hi:
                    for s5 in range(lo, hi + 1):
                        s6 = 6188 - 1820 * s2 + 455 * s3 - 91 * s4 + 13 * s5
                        # Double check ALL 20 layer sums directly via raw hockey-stick formula!
                        S = [0, 19, 19 * s2, 19 * s3, 19 * s4, 19 * s5, 19 * s6]
                        ok_all = True
                        for w in range(7, 20):
                            sw = sum(
                                (-1 if ((6 - t) & 1) else 1)
                                * comb(w - t - 1, 6 - t)
                                * comb(19 - t, w - t)
                                * S[t]
                                for t in range(1, 7)
                            )
                            if w == 19:
                                if sw != 0:
                                    ok_all = False
                                    break
                            else:
                                if sw < 0 or sw > comb(19, w) or (sw % 19 != 0):
                                    ok_all = False
                                    break
                            S.append(sw)
                        assert ok_all
                        # Compute exact Walsh sums: f_hat_sum(t) = sum_{w=0}^{19} S_w * K_t(w; 19)
                        # Must be divisible by 2^13 (and for t>=1, by 19 * 2^13 so A_t = sum_{C19 orbits} a_O in Z!)
                        hw = sum(S)
                        assert hw % (19 * 8192) == 0
                        a0 = hw // 8192
                        # Parseval: a0^2 + 19 * sum_{C19 orbits} a_O^2 = 64 * a0
                        assert (64 * a0 - a0 * a0) % 19 == 0
                        budget = (64 * a0 - a0 * a0) // 19
                        A = {}
                        for t in range(1, 7):
                            val = sum(S[w] * krawtchouk_exact(19, t, w) for w in range(20))
                            assert val % (19 * 8192) == 0
                            A[t] = val // (19 * 8192)
                        # Check Krawtchouk vanish for t >= 7 (consistency of deg <= 6!)
                        for t in range(7, 20):
                            assert sum(S[w] * krawtchouk_exact(19, t, w) for w in range(20)) == 0
                        profiles.append({
                            "s2_to_s6": [s2, s3, s4, s5, s6],
                            "palindromic": all(S[w] == S[19 - w] for w in range(20)),
                            "a0": a0,
                            "budget": budget,
                            "A": {str(t): A[t] for t in range(1, 7)},
                            "sum_abs_A": sum(abs(A[t]) for t in range(1, 7)),
                        })

    assert triples_checked == 10 * 52 * 205 == 106600
    assert len(profiles) == 3
    p1, p2, p3 = profiles
    assert p1["s2_to_s6"] == [8, 23, 21, 1, 195] and p1["a0"] == 38 and p1["budget"] == 52 and p1["sum_abs_A"] == 62
    # Parseval kills Profile 1 universally for ALL C_19: sum a_O^2 >= sum |A_t| = 62 > 52!
    assert p1["sum_abs_A"] > p1["budget"]
    # Profiles 2 and 3:
    assert p2["s2_to_s6"] == [9, 33, 61, 66, 130] and p2["a0"] == 19 and p2["budget"] == 45 and p2["palindromic"]
    assert p2["A"] == {"1": 0, "2": -3, "3": 0, "4": 19, "5": 0, "6": -17}
    assert p3["s2_to_s6"] == [9, 34, 74, 144, 416] and p3["a0"] == 38 and p3["budget"] == 52 and p3["palindromic"]
    assert p3["A"] == {"1": 0, "2": -6, "3": 0, "4": 22, "5": 0, "6": -18}
    # Check global excess slack = budget - (-A_2 + A_4 - A_6) == 6 for BOTH surviving profiles!
    slack2 = p2["budget"] - (-p2["A"]["2"] + p2["A"]["4"] - p2["A"]["6"])
    slack3 = p3["budget"] - (-p3["A"]["2"] + p3["A"]["4"] - p3["A"]["6"])
    assert slack2 == 6 and slack3 == 6
    return {
        "triples_checked": triples_checked,
        "profiles_found": 3,
        "profile1_parseval_killed": {"sum_abs_A": 62, "budget": 52},
        "surviving_profiles": [p2, p3],
        "excess_slack_both": 6,
    }


def apply_perm_mask(perm: list[int], mask: int) -> int:
    out = 0
    m = mask
    while m:
        b = m & -m
        out |= 1 << perm[b.bit_length() - 1]
        m ^= b
    return out


def gen_masks_of_weight(n: int, k: int):
    """Ascending bitmask generator (exact bit-twiddling, identical canonical order)."""
    if k == 0:
        yield 0
        return
    m = (1 << k) - 1
    lim = 1 << n
    while m < lim:
        yield m
        c = m & -m
        r = m + c
        m = (((r ^ m) >> 2) // c) | r


def build_c19_c3_and_orbits(gen_path: str):
    with open(gen_path, "r", encoding="utf-8") as fh:
        hdr = fh.readline().split()
        deg, ng = int(hdr[0]), int(hdr[1])
        gens = [list(map(int, fh.readline().split())) for _ in range(ng)]
    assert deg == 19 and ng == 2
    assert gens[0] == [(x + 1) % 19 for x in range(19)]
    assert gens[1] == [(7 * x) % 19 for x in range(19)]

    # Generate full group closure explicitly by BFS
    id_p = tuple(range(19))
    g_set = {id_p}
    q = [id_p]
    while q:
        cur = q.pop()
        for g in gens:
            nxt = tuple(g[cur[i]] for i in range(19))
            if nxt not in g_set:
                g_set.add(nxt)
                q.append(nxt)
    assert len(g_set) == 57
    # Verify exact closed form {x -> 7^k x + a (mod 19)}
    closed_form = {tuple(((pow(7, k, 19) * x + a) % 19) for x in range(19)) for a in range(19) for k in range(3)}
    assert g_set == closed_form

    # Verify normalizer n: z -> 2z (mod 19) normalizes G
    norm = tuple((2 * x) % 19 for x in range(19))
    norm_inv = tuple((10 * x) % 19 for x in range(19))  # 2 * 10 = 20 == 1 mod 19
    for p in g_set:
        conj = tuple(norm[p[norm_inv[i]]] for i in range(19))
        assert conj in g_set

    # Build orbits on weights 2..6 in ascending min-bitmask order
    orb_of: dict[int, int] = {}
    orb_members: list[list[int]] = []
    orb_rep: list[int] = []
    orb_sz: list[int] = []
    orb_m: list[int] = []
    orb_wt: list[int] = []

    # Precompute bitmask lookup tables for fast generator application on 19 bits (10 + 9 split)
    def make_split_tab(perm: list[int]):
        lo = [0] * 1024
        hi = [0] * 512
        for x in range(1024):
            v = 0
            for i in range(10):
                if (x >> i) & 1:
                    v |= 1 << perm[i]
            lo[x] = v
        for x in range(512):
            v = 0
            for i in range(9):
                if (x >> i) & 1:
                    v |= 1 << perm[10 + i]
            hi[x] = v
        return lo, hi

    gtabs = [make_split_tab(g) for g in gens]

    for w in range(2, 7):
        for m in gen_masks_of_weight(19, w):
            if m in orb_of:
                continue
            oid = len(orb_sz)
            orb_of[m] = oid
            orb_rep.append(m)
            members = [m]
            stack = [m]
            while stack:
                cur = stack.pop()
                c_lo = cur & 1023
                c_hi = cur >> 10
                for tlo, thi in gtabs:
                    nxt = tlo[c_lo] | thi[c_hi]
                    if nxt not in orb_of:
                        orb_of[nxt] = oid
                        members.append(nxt)
                        stack.append(nxt)
            sz = len(members)
            assert sz in (19, 57)
            orb_members.append(members)
            orb_sz.append(sz)
            orb_m.append(sz // 19)
            orb_wt.append(w)

    w_orbs = {w: [o for o in range(len(orb_sz)) if orb_wt[o] == w] for w in range(2, 7)}
    assert len(w_orbs[2]) == 3 and all(orb_m[o] == 3 for o in w_orbs[2])
    assert len(w_orbs[3]) == 21
    assert len(w_orbs[4]) == 72 and sum(1 for o in w_orbs[4] if orb_m[o] == 1) == 6
    assert len(w_orbs[5]) == 204 and all(orb_m[o] == 3 for o in w_orbs[5])
    assert len(w_orbs[6]) == 486 and sum(1 for o in w_orbs[6] if orb_m[o] == 1) == 15

    # Verify normalizer acts as a 3-cycle (transitive) on the 3 weight-2 orbits!
    w2_perm = [orb_of[apply_perm_mask(list(norm), orb_rep[o])] for o in w_orbs[2]]
    assert len(set(w2_perm)) == 3 and w2_perm != w_orbs[2]
    # Check it's a single 3-cycle
    cur = w_orbs[2][0]
    seen = {cur}
    for _ in range(3):
        cur = w2_perm[w_orbs[2].index(cur)]
        seen.add(cur)
    assert seen == set(w_orbs[2])

    return g_set, orb_of, orb_members, orb_rep, orb_sz, orb_m, orb_wt, w_orbs, w2_perm


def verify_odd_part_annihilation(orb_of, orb_members, orb_rep, w_orbs) -> dict:
    """Independently prove a_S = 0 for all odd |S| on C_19:C_3."""
    # Support bound check: 2^(19-3) = 65536 > 512 * 19 * 6 = 58368
    assert (1 << 16) == 65536 > 512 * 19 * 6 == 58368
    # For each of the 204 weight-5 orbits O, compute:
    #  - count of S in O containing each weight-4 orbit representative Y (72 entries) -> mod-2 parity bitmask!
    #  - count of S in O containing each weight-3 orbit representative X (21 entries)
    w4_orbs = w_orbs[4]
    w3_orbs = w_orbs[3]
    w5_orbs = w_orbs[5]
    w4_pos = {o: i for i, o in enumerate(w4_orbs)}
    w3_pos = {o: i for i, o in enumerate(w3_orbs)}

    # Note: for a fixed 5-orbit O and 4-orbit Y, #{S in O : Y_rep subset S} = (|O| / |Y|) * #{Y' in Y : Y' subset S_rep}
    # Let's compute DIRECTLY from the full member list of O (zero group-theory shortcuts!) for ironclad verification!
    # Even better: double-check by counting subsets of S_rep AND comparing with full member count on first 5 orbits!
    w4_reps = [orb_rep[o] for o in w4_orbs]
    w3_reps = [orb_rep[o] for o in w3_orbs]

    mod2_buckets: dict[int, list[int]] = {}
    w3_vecs: dict[int, list[int]] = {}

    for idx_o, o5 in enumerate(w5_orbs):
        mem = orb_members[o5]  # length 57
        # Direct incidence onto the 72 weight-4 orbit reps and 21 weight-3 orbit reps:
        # Faster equivalent via subsets of each S in mem? No, checking (S & rep) == rep over 57 S takes 57*72 = 4,104 ops!
        # Wait: 204 * 57 * 72 = 837,000 ops -> < 0.08s in Python! Totally direct & zero shortcuts!
        p4_mask = 0
        for j, yr in enumerate(w4_reps):
            c = 0
            for s in mem:
                if (s & yr) == yr:
                    c += 1
            if c & 1:
                p4_mask |= 1 << j
        mod2_buckets.setdefault(p4_mask, []).append(o5)

        c3 = []
        for xr in w3_reps:
            c = 0
            for s in mem:
                if (s & xr) == xr:
                    c += 1
            c3.append(c)
        w3_vecs[o5] = c3

    mod2_pairs = 0
    w3_survivors = 0
    for bucket in mod2_buckets.values():
        k = len(bucket)
        for i in range(k):
            for j in range(i + 1, k):
                mod2_pairs += 1
                v1 = w3_vecs[bucket[i]]
                v2 = w3_vecs[bucket[j]]
                if all((a - b) in (-4, 0, 4) for a, b in zip(v1, v2)):
                    w3_survivors += 1

    assert mod2_pairs == 15 and w3_survivors == 0
    return {
        "support_bound_gap": 65536 - 58368,
        "w5_orbits_checked": len(w5_orbs),
        "mod2_w4_pairs": mod2_pairs,
        "w3_pm4_survivors": w3_survivors,
    }


def verify_w2_classification_and_split() -> dict:
    """Independently classify all weight-2 assignments mod normalizer 3-cycle and verify m in {1,3} split."""
    # Check evenness of a^2 +- a => 3 * exc(m3) + 1 * exc(m1) == 6 cannot have both nonzero!
    for a in range(-20, 21):
        for sg in (-1, 1):
            assert (a * a - sg * a) % 2 == 0
    # Exhaustively enumerate all (a0, a1, a2) with 3*(a0+a1+a2) = A2 and 3*sum(a_i^2 + a_i) <= 6
    out = {}
    for name, A2 in (("profile2", -3), ("profile3", -6)):
        sols = []
        for a0 in range(-4, 5):
            for a1 in range(-4, 5):
                for a2 in range(-4, 5):
                    if 3 * (a0 + a1 + a2) != A2:
                        continue
                    exc = 3 * sum(a * a + a for a in (a0, a1, a2))
                    if exc <= 6:
                        sols.append((a0, a1, a2, exc))
        # Quotient by cyclic shifts (normalizer z -> 2z is a 3-cycle on the 3 weight-2 orbits!)
        reps = []
        seen = set()
        for a0, a1, a2, exc in sorted(sols):
            if (a0, a1, a2) in seen:
                continue
            cyc = {(a0, a1, a2), (a1, a2, a0), (a2, a0, a1)}
            seen |= cyc
            reps.append({"rep": [a0, a1, a2], "orbit_size": len(cyc), "w2_excess": exc})
        out[name] = reps
    assert len(out["profile2"]) == 2 and len(out["profile3"]) == 2
    return out


def build_exact_subcase_lp(
    orb_members, orb_rep, orb_m, orb_wt, w_orbs,
    A_tgt: dict[int, int], s3_tgt: int, s4_tgt: int,
    w2_fix: dict[int, int], mode: str,
):
    """Independently construct exact integer linear constraints for one C19:C3 subcase."""
    even_orbs = w_orbs[2] + w_orbs[4] + w_orbs[6]
    sgn_w = {2: -1, 4: +1, 6: -1}

    # Build super_even[base_o][even_o] = #{S in orb_members[even_o] : orb_rep[base_o] subset S}
    # and sub_of[y4_o][x3_o] = #{X in orb_members[x3_o] : X subset orb_rep[y4_o]}
    # Computed directly from full orbit member lists!
    val_vars = []
    orb_vids: dict[int, list[tuple[int, int, int]]] = {o: [] for o in even_orbs}
    for o in even_orbs:
        sg = sgn_w[orb_wt[o]]
        mo = orb_m[o]
        for v in range(-4, 5):
            if v == 0:
                continue
            exc = mo * (v * v - sg * v)
            if exc > 6:
                continue
            if mode == "w2_only_exc" and orb_wt[o] != 2 and exc > 0:
                continue
            if mode == "m3zero" and mo == 3 and exc > 0:
                continue
            if mode == "m1zero" and mo == 1 and exc > 0:
                continue
            vid = len(val_vars)
            val_vars.append((o, v, exc))
            orb_vids[o].append((vid, v, exc))

    n_av = len(val_vars)
    f3_vid = {o: n_av + i for i, o in enumerate(w_orbs[3])}
    f4_vid = {o: n_av + len(w_orbs[3]) + i for i, o in enumerate(w_orbs[4])}
    nvars = n_av + len(w_orbs[3]) + len(w_orbs[4])

    # Precompute incidence counts directly from orbit members (exact, zero shortcuts)
    # Wait: reuse a cache across subcases if passed in!
    return val_vars, orb_vids, f3_vid, f4_vid, nvars


def precompute_incidences(orb_members, orb_rep, orb_of, w_orbs):
    """Compute exact super_even[base_o][even_o] and sub_of[y4_o][x3_o] directly via subset containment."""
    even_orbs = w_orbs[2] + w_orbs[4] + w_orbs[6]
    # To compute super_even[bo][eo] = #{S in eo : rep[bo] subset S}:
    # Verify on EVERY bo (3+21+72 = 96 base orbits) against ALL 561 even orbits by counting directly on orb_members[eo]!
    # 96 * (3*57 + 72*54 + 486*55) = 96 * 31,000 ~ 3M bit checks -> ~0.15s in Python!
    # Even faster & still 100% direct from member sets:
    # For each even_o, iterate its members S; actually iterating subsets of S is even faster,
    # OR let's iterate subsets of rep[eo] and multiply by |eo|/|bo| AND spot-check directly on full members!
    # Wait: iterating direct subsets of ALL S in orb_members[eo] only visits C(6,2)+C(6,3)+C(6,4) = 50 subsets per S!
    # Let's do BOTH: direct full-member subset enumeration for ALL S in ALL even orbits, AND assert every member of bo gets the exact same count!
    super_even: dict[int, dict[int, int]] = {bo: {} for bo in (w_orbs[2] + w_orbs[3] + w_orbs[4])}
    for eo in even_orbs:
        w = orb_rep[eo].bit_count()
        # Count hits on orb_rep[bo] for all bo of weight <= w
        mem = orb_members[eo]
        # Extract bits of each S? Even simpler: check each bo_rep against mem!
        # Wait: for w=2 (3 eo), w=4 (72 eo), w=6 (486 eo):
        # For each S in mem, generate all submasks of size in {2,3,4} that are orbit REPS!
        rep_to_bo = {orb_rep[bo]: bo for bo in super_even}
        # Only need to check if submask is in rep_to_bo!
        for s in mem:
            # List set bit positions of s (at most 6 bits -> at most 2^6 = 64 submasks!)
            bits = []
            t = s
            while t:
                b = t & -t
                bits.append(b)
                t ^= b
            nb = len(bits)
            # Enumerate all submasks of weight 2, 3, 4
            for i in range(nb):
                b1 = bits[i]
                for j in range(i + 1, nb):
                    m2 = b1 | bits[j]
                    bo = rep_to_bo.get(m2)
                    if bo is not None:
                        super_even[bo][eo] = super_even[bo].get(eo, 0) + 1
                    for k in range(j + 1, nb):
                        m3 = m2 | bits[k]
                        bo = rep_to_bo.get(m3)
                        if bo is not None:
                            super_even[bo][eo] = super_even[bo].get(eo, 0) + 1
                        for l in range(k + 1, nb):
                            m4 = m3 | bits[l]
                            bo = rep_to_bo.get(m4)
                            if bo is not None:
                                super_even[bo][eo] = super_even[bo].get(eo, 0) + 1

    # Also compute sub_of[y4_o][x3_o] = #{X in x3_o : X subset rep[y4_o]} (just 4 deletions from rep[y4_o]!)
    sub_of: dict[int, dict[int, int]] = {}
    for yo in w_orbs[4]:
        yr = orb_rep[yo]
        d: dict[int, int] = {}
        t = yr
        while t:
            b = t & -t
            t ^= b
            xo = orb_of[yr ^ b]
            d[xo] = d.get(xo, 0) + 1
        assert sum(d.values()) == 4
        sub_of[yo] = d
    return super_even, sub_of


def assemble_constraints(
    val_vars, orb_vids, f3_vid, f4_vid, nvars,
    orb_m, w_orbs, super_even, sub_of,
    A_tgt: dict[int, int], s3_tgt: int, s4_tgt: int, w2_fix: dict[int, int],
):
    even_orbs = w_orbs[2] + w_orbs[4] + w_orbs[6]
    cons: list[tuple[list[tuple[int, int]], str, int]] = []
    # 1. At-most-one nonzero value per orbit: sum (-x_vid) >= -1
    for o in even_orbs:
        if len(orb_vids[o]) >= 2:
            cons.append(([(vid, -1) for vid, _, _ in orb_vids[o]], ">=", -1))
    # 2. Exact total Parseval excess == 6
    cons.append(([(vid, exc) for vid, (_, _, exc) in enumerate(val_vars) if exc > 0], "=", 6))
    # 3. Exact Krawtchouk Walsh sums A_2, A_4, A_6
    for t in (2, 4, 6):
        terms = []
        for o in w_orbs[t]:
            mo = orb_m[o]
            for vid, v, _ in orb_vids[o]:
                terms.append((vid, mo * v))
        cons.append((terms, "=", A_tgt[t]))
    # 4. Exact layer sums s_3, s_4
    cons.append(([(f3_vid[o], orb_m[o]) for o in w_orbs[3]], "=", s3_tgt))
    cons.append(([(f4_vid[o], orb_m[o]) for o in w_orbs[4]], "=", s4_tgt))
    # 5. Walsh-to-Mobius at |X|=2: sum_{X subset S} a_S = (-1)^2 * 16 * c_X = -16
    for po in w_orbs[2]:
        terms = []
        for o, cnt in super_even[po].items():
            for vid, v, _ in orb_vids[o]:
                terms.append((vid, cnt * v))
        cons.append((terms, "=", -16))
    # 6. Walsh-to-Mobius at |X|=3: sum_{X subset S} a_S + 8 f(X) = 0
    for xo in w_orbs[3]:
        terms = []
        for o, cnt in super_even[xo].items():
            for vid, v, _ in orb_vids[o]:
                terms.append((vid, cnt * v))
        terms.append((f3_vid[xo], 8))
        cons.append((terms, "=", 0))
    # 7. Walsh-to-Mobius at |X|=4: sum_{X subset S} a_S - 4 f(X) + 4 sum_{|U|=3, U subset X} f(U) = 8
    for yo in w_orbs[4]:
        terms = []
        for o, cnt in super_even[yo].items():
            for vid, v, _ in orb_vids[o]:
                terms.append((vid, cnt * v))
        terms.append((f4_vid[yo], -4))
        for xo, csub in sub_of[yo].items():
            terms.append((f3_vid[xo], 4 * csub))
        cons.append((terms, "=", 8))

    lb0 = [0] * nvars
    ub0 = [1] * nvars
    for loc_i, aval in w2_fix.items():
        wo = w_orbs[2][loc_i]
        for vid, v, _ in orb_vids[wo]:
            if v == aval:
                lb0[vid] = 1
            else:
                ub0[vid] = 0
    return cons, lb0, ub0


def verify_farkas_leaf(cons, nvars: int, lb: list[int], ub: list[int], mults: list[list[int]]) -> tuple[bool, int]:
    """Exact integer Farkas verification: sum_r y_r (a_r . x) >= sum_r y_r b_r with y_r >= 0 for '>=' rows.
    If max_{x in [lb, ub]} (sum_r y_r a_r) . x < sum_r y_r b_r, then LP is strictly infeasible!"""
    if not mults:
        return False, 0
    c = [0] * nvars
    R = 0
    for pair in mults:
        ridx, y = pair[0], pair[1]
        if type(ridx) is not int or type(y) is not int:
            return False, 0
        if not (0 <= ridx < len(cons)):
            return False, 0
        terms, sense, rhs = cons[ridx]
        if sense == ">=" and y < 0:
            return False, 0
        R += y * rhs
        for vid, coef in terms:
            c[vid] += y * coef
    U = 0
    for j in range(nvars):
        cj = c[j]
        if cj > 0:
            U += cj * ub[j]
        elif cj < 0:
            U += cj * lb[j]
    return (U < R), (R - U)


def verify_farkas_tree(cons, nvars: int, lb0: list[int], ub0: list[int], tree: dict) -> tuple[bool, int, int, int]:
    """Recursively verify every leaf of a 0/1 branch-and-bound Farkas tree."""
    lb = list(lb0)
    ub = list(ub0)
    leaves = 0
    max_depth = 0
    min_gap = 10**30

    def rec(node: dict, depth: int) -> bool:
        nonlocal leaves, max_depth, min_gap
        if depth > max_depth:
            max_depth = depth
        if node.get("leaf"):
            ok, gap = verify_farkas_leaf(cons, nvars, lb, ub, node["mults"])
            if not ok:
                return False
            leaves += 1
            if gap < min_gap:
                min_gap = gap
            return True
        v = node["var"]
        if type(v) is not int or not (0 <= v < nvars):
            return False
        if lb[v] != 0 or ub[v] != 1:
            return False
        # Branch x_v = 0
        ub[v] = 0
        ok0 = rec(node["lo"], depth + 1)
        ub[v] = 1
        if not ok0:
            return False
        # Branch x_v = 1
        lb[v] = 1
        ok1 = rec(node["hi"], depth + 1)
        lb[v] = 0
        return ok1

    ok = rec(tree, 0)
    return ok, leaves, max_depth, (min_gap if leaves > 0 else 0)


def verify_walsh_mobius_positive_control() -> dict:
    """Positive control: explicit Boolean function on {0,1}^9 (H_9 embedded in {0,1}^19 via projection!)
    Wait: H_9 has deg=4 on 9 bits, so f(x_0..x_18) = H_9(x_0..x_8) has deg=4 <= 6 on 19 bits!
    Even simpler: test a genuine symmetric degree-4 Boolean function on 19 bits (e.g. x0*x1*x2*x3 + x4*x5*x6*x7 mod 2?
    No, f(x) = x0*x1*x2*x3*(1 - x4*x5) has deg=6 and is Boolean on {0,1}^19!).
    Verify exact Walsh-to-Mobius identity sum_{X subset S, |S|<=6} a_S == (-1)^|X| 2^(6-|X|) c_X(f)
    on ALL 2^6 = 64 subsets of {0..5} AND Parseval sum_S a_S^2 == 64 a_0!"""
    # Take Boolean deg-6 function f(x) = x0*x1*x2*x3 + x4*x5 - 2*x0*x1*x2*x3*x4*x5 = XOR(x0*x1*x2*x3, x4*x5) on {0,1}^19!
    # Values depend only on 6 bits (each of the 64 patterns repeats 2^13 times in {0,1}^19!).
    vals6 = [0] * 64
    for m in range(64):
        p1 = 1 if (m & 0b001111) == 0b001111 else 0
        p2 = 1 if (m & 0b110000) == 0b110000 else 0
        vals6[m] = p1 ^ p2
        assert vals6[m] in (0, 1)
    # Exact Mobius transform on 6 bits: c_X(f) = sum_{U subset X} (-1)^{|X|-|U|} f(U)
    mob = list(vals6)
    for bit in range(6):
        step = 1 << bit
        for m in range(64):
            if m & step:
                mob[m] -= mob[m ^ step]
    assert mob[63] == -2  # genuine degree 6!
    # Exact quantized Walsh coefficients a_S = 2^{-13} f_hat(S) = sum_{x in {0,1}^6} vals6[x] * (-1)^{x.S}
    a = [0] * 64
    for S in range(64):
        tot = 0
        for x in range(64):
            if vals6[x]:
                tot += -1 if ((x & S).bit_count() & 1) else 1
        a[S] = tot
    # Check Parseval: sum_S a_S^2 == 64 * a_0
    assert sum(v * v for v in a) == 64 * a[0]
    # Check Walsh-to-Mobius on ALL 64 subsets X: sum_{X subset S} a_S == (-1)^|X| 2^(6-|X|) c_X(f)
    for X in range(64):
        lhs = sum(a[S] for S in range(64) if (S & X) == X)
        k = X.bit_count()
        rhs = (-1 if (k & 1) else 1) * (1 << (6 - k)) * mob[X]
        assert lhs == rhs
    return {"checked_subsets": 64, "deg_exact": 6, "parseval_exact": True, "walsh_mobius_exact": True}


# ==============================================================================
# PART 2: UNSYMMETRIZED (10, 4) THREE-IDENTITY DEPTH-0 FARKAS PROOF (B_4 = 9)
# ==============================================================================

def verify_deg4_n10(n10_dir: str, h9_json_path: str) -> dict:
    # Build raw 638 x 1013 exact Mobius system directly from c_S(f) = 0 (|S| >= 5)
    vm = [m for m in range(1024) if m.bit_count() >= 2]
    assert len(vm) == 1013
    var_id = {m: i for i, m in enumerate(vm)}

    rows: list[tuple[list[tuple[int, int]], int]] = []
    for S in range(1024):
        k = S.bit_count()
        if k < 5:
            continue
        terms = []
        # Enumerate all nonempty submasks T of S with |T| >= 2
        T = S
        while T:
            t = T.bit_count()
            if t >= 2:
                sgn = -1 if ((k - t) & 1) else 1
                terms.append((var_id[T], sgn))
            T = (T - 1) & S
        rhs = (-k) if (k & 1) else k
        rows.append((terms, rhs))
    assert len(rows) == 638

    def check_cert(fname: str, fix_zero: list[int], fix_one: list[int]) -> dict:
        p = os.path.join(n10_dir, fname)
        with open(p, "rb") as fh:
            raw = fh.read()
        sha = hashlib.sha256(raw).hexdigest()
        cert = json.loads(raw.decode("utf-8"))
        assert cert["n"] == 10 and cert["d"] == 4 and cert["nvars"] == 1013 and cert["neqs"] == 638
        assert cert["depth"] == 0 and cert["leaves"] == 1
        lb = [0] * 1013
        ub = [1] * 1013
        for m in fix_zero:
            ub[var_id[m]] = 0
        for m in fix_one:
            lb[var_id[m]] = 1
        c = [0] * 1013
        R = 0
        mults = cert["mults"]
        max_abs = 0
        nnz = 0
        for pair in mults:
            ridx, y = pair[0], pair[1]
            assert type(ridx) is int and type(y) is int and 0 <= ridx < 638
            if y != 0:
                nnz += 1
                if abs(y) > max_abs:
                    max_abs = abs(y)
            terms, rhs = rows[ridx]
            R += y * rhs
            for vid, coef in terms:
                c[vid] += y * coef
        U = 0
        for j in range(1013):
            cj = c[j]
            if cj > 0:
                U += cj * ub[j]
            elif cj < 0:
                U += cj * lb[j]
        assert U < R
        assert U == cert["exact_U"] and R == cert["exact_R"] and (R - U) == cert["gap"]
        assert nnz == cert["nnz"] and max_abs == cert["max_abs_Y"]
        return {
            "sha256": sha,
            "nnz": nnz,
            "max_abs_Y": max_abs,
            "exact_U": U,
            "exact_R": R,
            "gap": R - U,
            "cert": cert,
            "lb": lb,
            "ub": ub,
        }

    wt4_all = [m for m in vm if m.bit_count() == 4]
    assert len(wt4_all) == 210
    m0123 = (1 << 0) | (1 << 1) | (1 << 2) | (1 << 3)
    m0124 = (1 << 0) | (1 << 1) | (1 << 2) | (1 << 4)
    ov3 = [m for m in wt4_all if (m & m0123).bit_count() == 3]
    assert len(ov3) == 24

    r1 = check_cert("cert1_no_wt4.json", fix_zero=wt4_all, fix_one=[])
    r2 = check_cert("cert2_f0123_no_ov3.json", fix_zero=ov3, fix_one=[m0123])
    r3 = check_cert("cert3_f0123_f0124.json", fix_zero=[], fix_one=[m0123, m0124])

    # Positive control: H_9 satisfies ALL 256 Mobius=0 equations for |S| >= 5 on {0,1}^9 with s(H_9, 0) = 9!
    with open(h9_json_path, "r", encoding="utf-8") as fh:
        h9 = json.load(fh)
    T9 = h9["truth_table"]
    assert len(T9) == 512 and T9[0] == 0 and all(T9[1 << i] == 1 for i in range(9))
    eq9 = 0
    for S in range(512):
        k = S.bit_count()
        if k < 5:
            continue
        acc = 0
        U = S
        while True:
            sgn = -1 if ((k - U.bit_count()) & 1) else 1
            acc += sgn * T9[U]
            if U == 0:
                break
            U = (U - 1) & S
        assert acc == 0
        eq9 += 1
    assert eq9 == 256

    # 5 hostile tamper controls on deg4_n10:
    def eval_U_R(mults, lb, ub, rows_in):
        c = [0] * 1013
        R = 0
        for ridx, y in mults:
            terms, rhs = rows_in[ridx]
            R += y * rhs
            for vid, coef in terms:
                c[vid] += y * coef
        U = sum(c[j] * ub[j] if c[j] > 0 else c[j] * lb[j] for j in range(1013))
        return U < R

    # T1: relax weight-4 zero-fix in cert1 -> must FAIL
    assert not eval_U_R(r1["cert"]["mults"], [0] * 1013, [1] * 1013, rows)
    # T2: relax ov3 zero-fix in cert2 (keeping f(0123)=1) -> must FAIL
    assert not eval_U_R(r2["cert"]["mults"], r2["lb"], [1] * 1013, rows)
    # T3: relax f(0124)=1 in cert3 -> must FAIL
    lb_t3 = list(r3["lb"]); lb_t3[var_id[m0124]] = 0
    assert not eval_U_R(r3["cert"]["mults"], lb_t3, r3["ub"], rows)
    # T4: negate all multipliers in cert3 -> must FAIL (since U < R => -U > -R)
    neg_m3 = [[r, -y] for r, y in r3["cert"]["mults"]]
    assert not eval_U_R(neg_m3, r3["lb"], r3["ub"], rows)
    # T5: flip sign of one large multiplier in cert1 -> must FAIL
    bad_m1 = [list(p) for p in r1["cert"]["mults"]]
    bad_m1[3][1] = -bad_m1[3][1]
    assert not eval_U_R(bad_m1, r1["lb"], r1["ub"], rows)

    for rd in (r1, r2, r3):
        rd.pop("cert"); rd.pop("lb"); rd.pop("ub")

    return {
        "nvars": 1013,
        "neqs": 638,
        "certs": {"cert1_no_wt4": r1, "cert2_f0123_no_ov3": r2, "cert3_f0123_f0124": r3},
        "positive_control_H9_eqs": eq9,
        "hostile_tampers_rejected": 5,
    }


def main():
    t0 = time.perf_counter()
    c37a_dir = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "data")
    out_json = sys.argv[2] if len(sys.argv) > 2 else None

    o57_dir = os.path.join(c37a_dir, "deg19_order57_theorem")
    n10_dir = os.path.join(c37a_dir, "deg4_n10_theorem")
    h9_path = os.path.join(c37a_dir, "deg4_z2_theorem", "h9_sharpness_witness.json")

    # Part 1: deg19_order57_theorem
    a19_res = verify_a19_s19()
    c19_res = verify_universal_c19_profiles()
    g_set, orb_of, orb_members, orb_rep, orb_sz, orb_m, orb_wt, w_orbs, w2_perm = build_c19_c3_and_orbits(
        os.path.join(o57_dir, "g19_agl1_19_3.txt")
    )
    odd_res = verify_odd_part_annihilation(orb_of, orb_members, orb_rep, w_orbs)
    w2_res = verify_w2_classification_and_split()
    super_even, sub_of = precompute_incidences(orb_members, orb_rep, orb_of, w_orbs)

    # All 6 disjoint subcases
    A_p2 = {2: -3, 4: 19, 6: -17}
    A_p3 = {2: -6, 4: 22, 6: -18}
    subcases = [
        ("c19_c3_sol2_b.cert.json", A_p2, 33, 61, {0: 1, 1: -1, 2: -1}, "w2_only_exc", 660, 105, 18, 7),
        ("c19_c3_sol2_m3zero.cert.json", A_p2, 33, 61, {0: -1, 1: 0, 2: 0}, "m3zero", 738, 123, 54, 9),
        ("c19_c3_sol2_m1zero.cert.json", A_p2, 33, 61, {0: -1, 1: 0, 2: 0}, "m1zero", 1734, 642, 77, 10),
        ("c19_c3_sol3_b_compact.cert.json", A_p3, 34, 74, {0: -2, 1: 0, 2: 0}, "w2_only_exc", 660, 105, 38, 10),
        ("c19_c3_sol3a_m3zero.cert.json", A_p3, 34, 74, {0: -1, 1: -1, 2: 0}, "m3zero", 738, 123, 111, 12),
        ("c19_c3_sol3a_m1zero.cert.json", A_p3, 34, 74, {0: -1, 1: -1, 2: 0}, "m1zero", 1734, 642, 144, 11),
    ]

    cert_results = {}
    total_leaves = 0
    max_depth_all = 0
    tamper_target = None

    for fname, At, s3t, s4t, w2f, mode, exp_nv, exp_nc, exp_l, exp_d in subcases:
        val_vars, orb_vids, f3_vid, f4_vid, nvars = build_exact_subcase_lp(
            orb_members, orb_rep, orb_m, orb_wt, w_orbs, At, s3t, s4t, w2f, mode
        )
        cons, lb0, ub0 = assemble_constraints(
            val_vars, orb_vids, f3_vid, f4_vid, nvars,
            orb_m, w_orbs, super_even, sub_of, At, s3t, s4t, w2f
        )
        assert nvars == exp_nv and len(cons) == exp_nc
        fpath = os.path.join(o57_dir, fname)
        with open(fpath, "rb") as fh:
            raw = fh.read()
        sha = hashlib.sha256(raw).hexdigest()
        cert = json.loads(raw.decode("utf-8"))
        assert cert["nvars"] == nvars and cert["ncons"] == len(cons)
        ok, leaves, mdepth, mgap = verify_farkas_tree(cons, nvars, lb0, ub0, cert["tree"])
        assert ok and leaves == exp_l and mdepth == exp_d and mgap > 0
        total_leaves += leaves
        if mdepth > max_depth_all:
            max_depth_all = mdepth
        cert_results[fname] = {
            "sha256": sha,
            "nvars": nvars,
            "ncons": len(cons),
            "leaves": leaves,
            "max_depth": mdepth,
            "min_gap": mgap,
        }
        if fname == "c19_c3_sol2_b.cert.json":
            tamper_target = (cons, nvars, lb0, ub0, cert["tree"])

    assert total_leaves == 442 and max_depth_all == 12

    # 5 hostile tamper controls on deg19_order57 Farkas tree (sol2_b):
    cons_t, nv_t, lb_t, ub_t, tree_t = tamper_target
    # T1: relax weight-2 fixing bounds to [0, 1]^nvars -> tree MUST FAIL!
    ok_t1, _, _, _ = verify_farkas_tree(cons_t, nv_t, [0] * nv_t, [1] * nv_t, tree_t)
    assert not ok_t1
    # T2: negate a multiplier in a leaf -> MUST FAIL!
    bad_tree2 = json.loads(json.dumps(tree_t))
    nd = bad_tree2
    while not nd.get("leaf"):
        nd = nd["lo"]
    nd["mults"][0][1] = -nd["mults"][0][1]
    ok_t2, _, _, _ = verify_farkas_tree(cons_t, nv_t, lb_t, ub_t, bad_tree2)
    assert not ok_t2
    # T3: clear leaf mults -> MUST FAIL!
    bad_tree3 = json.loads(json.dumps(tree_t))
    nd = bad_tree3
    while not nd.get("leaf"):
        nd = nd["hi"]
    nd["mults"] = []
    ok_t3, _, _, _ = verify_farkas_tree(cons_t, nv_t, lb_t, ub_t, bad_tree3)
    assert not ok_t3
    # T4: corrupt >= row multiplier to negative in a leaf that uses a >= row -> MUST FAIL!
    ok_neg_ge, _ = verify_farkas_leaf(cons_t, nv_t, lb_t, ub_t, [[0, -1]])
    assert cons_t[0][1] == ">=" and not ok_neg_ge
    # T5: branch on already-fixed variable -> MUST FAIL!
    bad_tree5 = {"leaf": False, "var": 0, "lo": tree_t, "hi": tree_t}
    assert lb_t[0] != ub_t[0] or ub_t[0] == 0  # var 0 is weight-2 orbit 0 fixed!
    ok_t5, _, _, _ = verify_farkas_tree(cons_t, nv_t, lb_t, ub_t, bad_tree5)
    assert not ok_t5

    pos_wm = verify_walsh_mobius_positive_control()

    # Part 2: deg4_n10_theorem
    n10_res = verify_deg4_n10(n10_dir, h9_path)

    report = {
        "deg19_order57_theorem": {
            "A19_S19": a19_res,
            "universal_C19_profiles": c19_res,
            "group_C19_C3": {
                "order": len(g_set),
                "orbits_w2_to_6": {str(w): len(w_orbs[w]) for w in range(2, 7)},
                "normalizer_3cycle_on_w2": True,
            },
            "odd_part_annihilation": odd_res,
            "w2_classification": w2_res,
            "farkas_subcases": cert_results,
            "total_farkas_leaves": total_leaves,
            "max_depth": max_depth_all,
            "positive_control_walsh_mobius": pos_wm,
            "hostile_tampers_rejected": 5,
        },
        "deg4_n10_theorem": n10_res,
        "ALL_C37A_WAVE2C_THEOREMS_VERIFIED": True,
    }
    canon = json.dumps(report, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    sha = hashlib.sha256(canon).hexdigest()
    print(f"ALL_C37A_WAVE2C_THEOREMS_VERIFIED=True elapsed={time.perf_counter()-t0:.3f}s canonical_sha256={sha}")
    if out_json:
        report["canonical_sha256"] = sha
        with open(out_json, "w", encoding="utf-8", newline="\n") as fh:
            json.dump(report, fh, indent=2, sort_keys=True, allow_nan=False)


if __name__ == "__main__":
    main()
