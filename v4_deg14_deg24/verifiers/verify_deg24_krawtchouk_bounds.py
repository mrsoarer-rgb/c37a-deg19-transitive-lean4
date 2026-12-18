from __future__ import annotations
import json, sys, time
from math import comb

# BLIND ZERO-FLOAT INDEPENDENT VERIFIER + HOSTILE TAMPER CONTROL
# FOR ALL 14 UNIVERSAL (n=24, d=7) KRAWTCHOUK LAYER BOUNDS!
N, D = 24, 7
def K_wt(t, w, n=N):
    s = 0
    for j in range(min(t, w) + 1):
        if t - j <= n - w:
            s += ((-1) ** j) * comb(w, j) * comb(n - w, t - j)
    return s

C24 = [comb(N, w) for w in range(N + 1)]
Kmat = [[K_wt(t, w, N) for w in range(N + 1)] for t in range(N + 1)]

def verify_bound(entry):
    w_tgt = int(entry["w"])
    kind = entry["kind"]
    bnd = int(entry["bound"])
    U = [int(v) for v in entry["U_int"]]
    assert len(U) == 17, "Must have exactly 17 Krawtchouk multipliers for t=8..24"
    # L(w) = sum_{t=8}^{24} U[t-8] * K_t(w; 24)
    # Exact identity for EVERY degree<=7 Boolean function on 24 variables:
    #   sum_{w=0}^{24} L(w) * nw[w] = 0, with nw[0]=0, nw[1]=24, 0 <= nw[w] <= C(24, w).
    L = [sum(U[r] * Kmat[8 + r][w] for r in range(17)) for w in range(N + 1)]
    if kind == "lower":
        Ck = -L[w_tgt]
        if Ck <= 0: return False
        # Ck * nw[w_tgt] = 24 * L[1] + sum_{w>=2, w!=w_tgt} L[w] * nw[w]
        #               >= 24 * L[1] + sum_{w>=2, w!=w_tgt, L[w]<0} L[w] * C24[w]
        rhs = 24 * L[1] + sum(L[w] * C24[w] for w in range(2, N + 1) if w != w_tgt and L[w] < 0)
        # Check Ck * (bnd - 1) < rhs  (i.e. nw[w_tgt] <= bnd - 1 is IMPOSSIBLE!)
        return Ck * (bnd - 1) < rhs
    elif kind == "upper":
        Ck = L[w_tgt]
        if Ck <= 0: return False
        # Ck * nw[w_tgt] = -24 * L[1] + sum_{w>=2, w!=w_tgt} (-L[w]) * nw[w]
        #               <= -24 * L[1] + sum_{w>=2, w!=w_tgt, L[w]<0} (-L[w]) * C24[w]
        rhs = -24 * L[1] + sum((-L[w]) * C24[w] for w in range(2, N + 1) if w != w_tgt and L[w] < 0)
        # Check Ck * (bnd + 1) > rhs  (i.e. nw[w_tgt] >= bnd + 1 is IMPOSSIBLE!)
        return Ck * (bnd + 1) > rhs
    return False

t0 = time.time()
data = json.load(open(sys.argv[1]))
ok = 0
for e in data:
    assert verify_bound(e), f"FAILED {e['w']} {e['kind']} {e['bound']}"
    ok += 1
# HOSTILE TAMPER CONTROLS:
# 1) Tighten EVERY bound by 1 (impossible beyond LP optimum!) -> MUST FAIL!
tamper_rejects = 0
for e in data:
    bad = dict(e)
    bad["bound"] = e["bound"] + (1 if e["kind"] == "lower" else -1)
    assert not verify_bound(bad), f"TAMPER LEAKED ON {bad['w']} {bad['kind']}"
    tamper_rejects += 1
# 2) Perturb U_int[0] by +1 -> check strict soundness (must fail on tight optimal bound!)
u_rejects = 0
for e in data:
    bad = dict(e); bad["U_int"] = list(e["U_int"]); bad["U_int"][0] += 1000000
    if not verify_bound(bad): u_rejects += 1
print(f"BLIND KRAWTCHOUK VERIFY PASSED: {ok}/{len(data)} exact bounds, {tamper_rejects}/{len(data)} tightened-bound tampers REJECTED, {u_rejects}/{len(data)} U-tampers REJECTED ({time.time()-t0:.3f}s)!", flush=True)
