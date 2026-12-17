#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <sstream>
#include <string>
#include <sys/wait.h>
#include <thread>
#include <unistd.h>
#include <utility>
#include <vector>
#include "cadical.hpp"

namespace fs = std::filesystem;

// ===================== Standalone SHA-256 (FIPS 180-4) =====================
struct Sha256 {
    uint32_t h[8];
    uint64_t total_len;
    uint8_t buf[64];
    size_t buf_len;

    static inline uint32_t rotr(uint32_t x, uint32_t n) { return (x >> n) | (x << (32 - n)); }

    void init() {
        h[0] = 0x6a09e667u; h[1] = 0xbb67ae85u; h[2] = 0x3c6ef372u; h[3] = 0xa54ff53au;
        h[4] = 0x510e527fu; h[5] = 0x9b05688cu; h[6] = 0x1f83d9abu; h[7] = 0x5be0cd19u;
        total_len = 0; buf_len = 0;
    }
    void compress(const uint8_t b[64]) {
        static const uint32_t K[64] = {
            0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
            0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
            0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
            0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
            0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
            0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
            0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
            0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
        };
        uint32_t w[64];
        for (int i = 0; i < 16; ++i)
            w[i] = ((uint32_t)b[4*i]<<24) | ((uint32_t)b[4*i+1]<<16) | ((uint32_t)b[4*i+2]<<8) | b[4*i+3];
        for (int i = 16; i < 64; ++i) {
            uint32_t s0 = rotr(w[i-15], 7) ^ rotr(w[i-15], 18) ^ (w[i-15] >> 3);
            uint32_t s1 = rotr(w[i-2], 17) ^ rotr(w[i-2], 19) ^ (w[i-2] >> 10);
            w[i] = w[i-16] + s0 + w[i-7] + s1;
        }
        uint32_t a=h[0],bb=h[1],c=h[2],d=h[3],e=h[4],f=h[5],g=h[6],hh=h[7];
        for (int i = 0; i < 64; ++i) {
            uint32_t S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
            uint32_t ch = (e & f) ^ ((~e) & g);
            uint32_t t1 = hh + S1 + ch + K[i] + w[i];
            uint32_t S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
            uint32_t maj = (a & bb) ^ (a & c) ^ (bb & c);
            uint32_t t2 = S0 + maj;
            hh = g; g = f; f = e; e = d + t1;
            d = c; c = bb; bb = a; a = t1 + t2;
        }
        h[0]+=a; h[1]+=bb; h[2]+=c; h[3]+=d; h[4]+=e; h[5]+=f; h[6]+=g; h[7]+=hh;
    }
    void update(const uint8_t* data, size_t len) {
        total_len += len;
        size_t off = 0;
        if (buf_len > 0) {
            size_t take = std::min(64 - buf_len, len);
            std::memcpy(buf + buf_len, data, take);
            buf_len += take; off += take;
            if (buf_len == 64) { compress(buf); buf_len = 0; }
        }
        while (off + 64 <= len) { compress(data + off); off += 64; }
        if (off < len) {
            buf_len = len - off;
            std::memcpy(buf, data + off, buf_len);
        }
    }
    std::string final_hex() {
        uint64_t bit_len = total_len * 8;
        uint8_t pad = 0x80;
        update(&pad, 1);
        uint8_t zero = 0;
        while (buf_len != 56) update(&zero, 1);
        uint8_t len_be[8];
        for (int i = 7; i >= 0; --i) { len_be[i] = (uint8_t)(bit_len & 0xFF); bit_len >>= 8; }
        update(len_be, 8);
        char out[65];
        for (int i = 0; i < 8; ++i) std::snprintf(out + 8*i, 9, "%08x", h[i]);
        out[64] = '\0';
        return std::string(out);
    }
};

static bool hash_file(const std::string& path, std::string& hex_out, uint64_t& bytes_out) {
    FILE* fp = std::fopen(path.c_str(), "rb");
    if (!fp) return false;
    Sha256 sh; sh.init();
    uint8_t buf[65536];
    bytes_out = 0;
    size_t n;
    while ((n = std::fread(buf, 1, sizeof(buf), fp)) > 0) {
        sh.update(buf, n);
        bytes_out += n;
    }
    std::fclose(fp);
    hex_out = sh.final_hex();
    return true;
}

// ===================== C_19 Combinatorial Geometry =====================
static constexpr int N = 19;
static constexpr uint32_t FULL = (1u << N) - 1u;
static inline uint32_t rot1(uint32_t m) { return ((m << 1) & FULL) | (m >> (N - 1)); }
static inline uint32_t scale_mask(uint32_t m, int g) {
    uint32_t out = 0;
    for (int i = 0; i < N; ++i)
        if ((m >> i) & 1u) out |= (1u << ((i * g) % N));
    return out;
}

struct Pair { uint16_t i, j; };
struct W4Nbr { uint16_t j; uint8_t m4; };
struct ClsInfo { int cid; int sd; int rep; int sz; };

static int M = 0, M5 = 0, M4 = 0;
static std::vector<uint32_t> w6_reps;
static std::vector<int> orb_class;
static std::vector<ClsInfo> classes;
static std::vector<std::vector<Pair>> w12_pairs;
static std::vector<std::vector<uint16_t>> w5_odd_nbrs;
static std::vector<std::vector<W4Nbr>> w4_nbrs;

static void build_geometry() {
    std::vector<int> orb_of6(1u << N, -1), orb_of5(1u << N, -1), orb_of4(1u << N, -1);
    std::vector<uint32_t> raw_w6, raw_w5, raw_w4;
    for (uint32_t m = 0; m < (1u << N); ++m) {
        int pc = __builtin_popcount(m);
        if (pc == 6 && orb_of6[m] == -1) {
            int id = (int)raw_w6.size(); raw_w6.push_back(m);
            uint32_t cur = m;
            for (int r = 0; r < N; ++r) { orb_of6[cur] = id; cur = rot1(cur); }
        } else if (pc == 5 && orb_of5[m] == -1) {
            int id = (int)raw_w5.size(); raw_w5.push_back(m);
            uint32_t cur = m;
            for (int r = 0; r < N; ++r) { orb_of5[cur] = id; cur = rot1(cur); }
        } else if (pc == 4 && orb_of4[m] == -1) {
            int id = (int)raw_w4.size(); raw_w4.push_back(m);
            uint32_t cur = m;
            for (int r = 0; r < N; ++r) { orb_of4[cur] = id; cur = rot1(cur); }
        }
    }
    M = (int)raw_w6.size(); M5 = (int)raw_w5.size(); M4 = (int)raw_w4.size();
    w6_reps = raw_w6;

    w5_odd_nbrs.assign(M5, {});
    w4_nbrs.assign(M4, {});
    for (int j = 0; j < M; ++j) {
        uint32_t m = w6_reps[j];
        uint32_t bits[6]; int k = 0;
        for (int i = 0; i < N; ++i) if ((m >> i) & 1u) bits[k++] = (1u << i);
        int cnt5[6], id5[6], u5 = 0;
        for (int a = 0; a < 6; ++a) {
            int o5 = orb_of5[m ^ bits[a]];
            int pos = -1;
            for (int p = 0; p < u5; ++p) if (id5[p] == o5) { pos = p; break; }
            if (pos < 0) { id5[u5] = o5; cnt5[u5] = 1; ++u5; } else cnt5[pos]++;
        }
        for (int p = 0; p < u5; ++p)
            if (cnt5[p] & 1) w5_odd_nbrs[id5[p]].push_back((uint16_t)j);

        int cnt4[15], id4[15], u4 = 0;
        for (int a = 0; a < 6; ++a)
        for (int b = a + 1; b < 6; ++b) {
            int o4 = orb_of4[m ^ bits[a] ^ bits[b]];
            int pos = -1;
            for (int p = 0; p < u4; ++p) if (id4[p] == o4) { pos = p; break; }
            if (pos < 0) { id4[u4] = o4; cnt4[u4] = 1; ++u4; } else cnt4[pos]++;
        }
        for (int p = 0; p < u4; ++p) {
            uint8_t m4 = (uint8_t)(cnt4[p] & 3);
            if (m4 != 0) w4_nbrs[id4[p]].push_back({(uint16_t)j, m4});
        }
    }

    auto self_disj = [&](int idx) -> int {
        uint32_t m = w6_reps[idx];
        int elems[6], k = 0;
        for (int i = 0; i < N; ++i) if ((m >> i) & 1u) elems[k++] = i;
        uint32_t diffs = 0;
        for (int a = 0; a < 6; ++a)
            for (int b = 0; b < 6; ++b)
                diffs |= (1u << ((elems[a] - elems[b] + N) % N));
        return N - __builtin_popcount(diffs);
    };

    struct RawCls { int sd; int rep; std::vector<int> mems; };
    std::vector<RawCls> raw_cls;
    std::vector<char> seen(M, 0);
    for (int i = 0; i < M; ++i) {
        if (seen[i]) continue;
        std::vector<int> mems;
        for (int g = 1; g < N; ++g) {
            int j = orb_of6[scale_mask(w6_reps[i], g)];
            if (!seen[j]) { seen[j] = 1; mems.push_back(j); }
        }
        std::sort(mems.begin(), mems.end());
        raw_cls.push_back({self_disj(i), i, std::move(mems)});
    }
    std::sort(raw_cls.begin(), raw_cls.end(), [](const RawCls& a, const RawCls& b) {
        int ka = a.sd > 0 ? 0 : 1, kb = b.sd > 0 ? 0 : 1;
        if (ka != kb) return ka < kb;
        return a.rep < b.rep;
    });
    orb_class.assign(M, -1);
    classes.clear();
    for (int cid = 0; cid < (int)raw_cls.size(); ++cid) {
        classes.push_back({cid, raw_cls[cid].sd, raw_cls[cid].rep, (int)raw_cls[cid].mems.size()});
        for (int j : raw_cls[cid].mems) orb_class[j] = cid;
    }

    std::vector<char> seen12(1u << N, 0);
    std::vector<uint32_t> w12_reps;
    for (uint32_t m = 0; m < (1u << N); ++m) {
        if (__builtin_popcount(m) != 12 || seen12[m]) continue;
        w12_reps.push_back(m);
        uint32_t cur = m;
        for (int r = 0; r < N; ++r) { seen12[cur] = 1; cur = rot1(cur); }
    }
    int NS = (int)w12_reps.size();
    w12_pairs.resize(NS);
    for (int si = 0; si < NS; ++si) {
        uint32_t S = w12_reps[si];
        uint32_t bits[12]; int k = 0;
        for (int i = 0; i < N; ++i) if ((S >> i) & 1u) bits[k++] = (1u << i);
        uint32_t b0 = bits[0];
        std::vector<uint32_t> keys; keys.reserve(462);
        for (int a = 1; a < 12; ++a)
        for (int b = a+1; b < 12; ++b)
        for (int c = b+1; c < 12; ++c)
        for (int d = c+1; d < 12; ++d)
        for (int e = d+1; e < 12; ++e) {
            uint32_t t1 = b0 | bits[a] | bits[b] | bits[c] | bits[d] | bits[e];
            uint32_t t2 = S ^ t1;
            uint16_t u = (uint16_t)orb_of6[t1], v = (uint16_t)orb_of6[t2];
            if (u > v) std::swap(u, v);
            keys.push_back(((uint32_t)u << 16) | v);
        }
        std::sort(keys.begin(), keys.end());
        keys.erase(std::unique(keys.begin(), keys.end()), keys.end());
        auto& vec = w12_pairs[si]; vec.reserve(keys.size());
        for (uint32_t kv : keys) vec.push_back({(uint16_t)(kv >> 16), (uint16_t)(kv & 0xFFFF)});
    }
}

// ===================== Exact DIMACS CNF Builder (1:1 with CaDiCaL LRAT IDs) =====================
struct Cnf {
    int max_var = 0;
    std::vector<std::vector<int>> clauses;

    void add(std::vector<int> cl) {
        if (cl.size() > 1) {
            std::sort(cl.begin(), cl.end(), [](int a, int b) {
                int aa = std::abs(a), bb = std::abs(b);
                return aa != bb ? aa < bb : a < b;
            });
            cl.erase(std::unique(cl.begin(), cl.end()), cl.end());
            for (size_t i = 1; i < cl.size(); ++i) {
                if (cl[i] == -cl[i-1]) return; // tautology: skip BOTH CNF & solver
            }
        }
        for (int l : cl) max_var = std::max(max_var, std::abs(l));
        clauses.push_back(std::move(cl));
    }
    void add1(int a) { add({a}); }
    void add2(int a, int b) { add({a, b}); }
    void add3(int a, int b, int c) { add({a, b, c}); }

    bool write_dimacs(const std::string& path) const {
        FILE* fp = std::fopen(path.c_str(), "wb");
        if (!fp) return false;
        static thread_local std::string buf;
        buf.clear();
        buf.reserve(clauses.size() * 24 + 64);
        char hdr[96];
        std::snprintf(hdr, sizeof(hdr), "p cnf %d %zu\n", max_var, clauses.size());
        buf.append(hdr);
        char tmp[24];
        for (const auto& cl : clauses) {
            for (int l : cl) {
                int n = std::snprintf(tmp, sizeof(tmp), "%d ", l);
                buf.append(tmp, n);
            }
            buf.append("0\n");
        }
        bool ok = (std::fwrite(buf.data(), 1, buf.size(), fp) == buf.size());
        std::fclose(fp);
        return ok;
    }
};

static std::vector<int> build_totalizer(Cnf& cnf, const std::vector<int>& lits, int bound, int& top) {
    int n = (int)lits.size();
    if (n == 0) return {};
    if (n == 1) return {lits[0]};
    int mid = n / 2;
    std::vector<int> L(lits.begin(), lits.begin() + mid);
    std::vector<int> R(lits.begin() + mid, lits.end());
    auto outL = build_totalizer(cnf, L, bound, top);
    auto outR = build_totalizer(cnf, R, bound, top);
    int out_sz = std::min(bound, (int)outL.size() + (int)outR.size());
    std::vector<int> out(out_sz);
    for (int i = 0; i < out_sz; ++i) out[i] = ++top;
    for (int a = 0; a <= (int)outL.size(); ++a) {
        for (int b = 0; b <= (int)outR.size(); ++b) {
            int k = a + b;
            if (k >= 1 && k <= out_sz) {
                std::vector<int> cl;
                if (a > 0) cl.push_back(-outL[a-1]);
                if (b > 0) cl.push_back(-outR[b-1]);
                cl.push_back(out[k-1]);
                cnf.add(std::move(cl));
            }
            if (k < out_sz) {
                std::vector<int> cl;
                if (a < (int)outL.size()) cl.push_back(outL[a]);
                if (b < (int)outR.size()) cl.push_back(outR[b]);
                cl.push_back(-out[k]);
                cnf.add(std::move(cl));
            }
        }
    }
    return out;
}

static void add_bitwise_amo(Cnf& cnf, const std::vector<int>& lits, int& top) {
    int n = (int)lits.size();
    if (n <= 1) return;
    int bits = 0;
    while ((1 << bits) < n) ++bits;
    int base = top; top += bits;
    for (int i = 0; i < n; ++i) {
        for (int b = 0; b < bits; ++b) {
            int bv = base + b + 1;
            cnf.add2(-lits[i], ((i >> b) & 1) ? bv : -bv);
        }
    }
}

// ===================== CNF Builders for ALL Stages =====================

// Stage P1: |P| = 1, fixed p1, n_lo <= |N| <= n_hi, two-way sign balance, optional blocked N models
static Cnf build_cnf_p1(int p1, int n_lo, int n_hi, bool two_way,
                        const std::vector<std::vector<int>>& blocked_models = {}) {
    Cnf cnf;
    cnf.add1(-(p1 + 1));
    std::vector<int> n_lits; n_lits.reserve(M - 1);
    for (int i = 0; i < M; ++i) if (i != p1) n_lits.push_back(i + 1);
    int top = M;
    auto totN = build_totalizer(cnf, n_lits, n_hi + 1, top);
    cnf.add1(totN[n_lo - 1]);
    cnf.add1(-totN[n_hi]);

    for (const auto& pairs : w12_pairs) {
        std::vector<int> cover;
        bool has_pp = false;
        std::vector<Pair> neg_pairs;
        for (const auto& pr : pairs) {
            if (pr.i == p1 && pr.j == p1) has_pp = true;
            else if (pr.i == p1) cover.push_back(pr.j + 1);
            else if (pr.j == p1) cover.push_back(pr.i + 1);
            else neg_pairs.push_back(pr);
        }
        std::sort(cover.begin(), cover.end());
        cover.erase(std::unique(cover.begin(), cover.end()), cover.end());
        if (has_pp) {
            std::vector<int> cl = cover;
            cl.push_back(p1 + 1); // equivalent to cover since -(p1+1) is unit clause #1; avoids empty input clause in DIMACS!
            cnf.add(std::move(cl));
        }
        for (const auto& pr : neg_pairs) {
            std::vector<int> cl;
            cl.reserve(cover.size() + 2);
            cl.push_back(-(pr.i + 1));
            if (pr.j != pr.i) cl.push_back(-(pr.j + 1));
            cl.insert(cl.end(), cover.begin(), cover.end());
            cnf.add(std::move(cl));
        }
        if (two_way && !has_pp && !cover.empty()) {
            int hn = ++top;
            for (int ql : cover) cnf.add2(-ql, hn);
            std::vector<int> conv_cl;
            conv_cl.reserve(neg_pairs.size() + 1);
            conv_cl.push_back(-hn);
            for (const auto& pr : neg_pairs) {
                if (pr.i == pr.j) {
                    conv_cl.push_back(pr.i + 1);
                } else {
                    int pv = ++top;
                    cnf.add2(-pv, pr.i + 1);
                    cnf.add2(-pv, pr.j + 1);
                    conv_cl.push_back(pv);
                }
            }
            cnf.add(std::move(conv_cl));
        }
    }
    for (const auto& mod : blocked_models) {
        std::vector<int> blk;
        blk.reserve(mod.size());
        for (int idx : mod) blk.push_back(-(idx + 1));
        cnf.add(std::move(blk));
    }
    return cnf;
}

// Stage P2-nonSI: |P| = 2, fixed p1 (cid 0..51), p2 free with orb_class[p2] >= cid, 18 <= |N| <= 20
static Cnf build_cnf_p2_non_si(int cid, int p1) {
    Cnf cnf;
    const int BASE_P2 = M, BASE_HV = 2 * M;
    int NS = (int)w12_pairs.size();
    std::vector<char> allow_p2(M, 0);
    std::vector<int> p2_lits, n_lits;
    for (int i = 0; i < M; ++i) {
        if (i == p1) {
            cnf.add1(-(i + 1));
            cnf.add1(-(BASE_P2 + i + 1)); // p1 is fixed separately, p2 != p1
        } else {
            n_lits.push_back(i + 1);
            if (orb_class[i] >= cid) {
                allow_p2[i] = 1;
                p2_lits.push_back(BASE_P2 + i + 1);
                cnf.add2(-(i + 1), -(BASE_P2 + i + 1));
            } else {
                cnf.add1(-(BASE_P2 + i + 1));
            }
        }
    }
    cnf.add(p2_lits);
    int top = 2 * M + NS;
    add_bitwise_amo(cnf, p2_lits, top);
    auto totN = build_totalizer(cnf, n_lits, 21, top);
    cnf.add1(totN[17]);
    cnf.add1(-totN[20]);

    std::vector<std::vector<int>> part(M);
    std::vector<int> touched, p1_part, comb;
    for (int si = 0; si < NS; ++si) {
        int hv = BASE_HV + si + 1;
        touched.clear(); p1_part.clear();
        for (const auto& pr : w12_pairs[si]) {
            int i = pr.i, j = pr.j;
            if (i == j) {
                if (i == p1) cnf.add1(hv);
                else {
                    cnf.add2(-(i + 1), hv);
                    if (allow_p2[i]) cnf.add2(-(BASE_P2 + i + 1), hv);
                }
            } else {
                cnf.add3(-(i + 1), -(j + 1), hv);
                if (i == p1) {
                    if (allow_p2[j]) cnf.add2(-(BASE_P2 + j + 1), hv);
                    p1_part.push_back(j + 1);
                } else if (j == p1) {
                    if (allow_p2[i]) cnf.add2(-(BASE_P2 + i + 1), hv);
                    p1_part.push_back(i + 1);
                } else {
                    if (allow_p2[i]) { if (part[i].empty()) touched.push_back(i); part[i].push_back(j + 1); }
                    if (allow_p2[j]) { if (part[j].empty()) touched.push_back(j); part[j].push_back(i + 1); }
                }
            }
        }
        std::sort(p1_part.begin(), p1_part.end());
        p1_part.erase(std::unique(p1_part.begin(), p1_part.end()), p1_part.end());
        std::vector<int> cl;
        cl.push_back(-hv);
        cl.insert(cl.end(), p1_part.begin(), p1_part.end());
        for (int u : touched) cl.push_back(BASE_P2 + u + 1);
        cnf.add(std::move(cl));
        for (int u : touched) {
            comb.clear();
            comb.insert(comb.end(), p1_part.begin(), p1_part.end());
            comb.insert(comb.end(), part[u].begin(), part[u].end());
            std::sort(comb.begin(), comb.end());
            comb.erase(std::unique(comb.begin(), comb.end()), comb.end());
            std::vector<int> cl2;
            cl2.reserve(comb.size() + 2);
            cl2.push_back(-hv);
            cl2.push_back(-(BASE_P2 + u + 1));
            cl2.insert(cl2.end(), comb.begin(), comb.end());
            cnf.add(std::move(cl2));
            part[u].clear();
        }
    }
    return cnf;
}

// Stage P2-SI: |P| = 2, fixed (p1, p2) pair, 18 <= |N| <= 20, forward (or two_way) sign balance
static Cnf build_cnf_p2_pair(int p1, int p2, bool two_way) {
    Cnf cnf;
    cnf.add1(-(p1 + 1));
    cnf.add1(-(p2 + 1));
    std::vector<int> n_lits; n_lits.reserve(M - 2);
    for (int i = 0; i < M; ++i) if (i != p1 && i != p2) n_lits.push_back(i + 1);
    int top = M;
    auto totN = build_totalizer(cnf, n_lits, 21, top);
    cnf.add1(totN[17]);
    cnf.add1(-totN[20]);

    for (const auto& pairs : w12_pairs) {
        std::vector<int> cover;
        bool has_pos_p = false;
        std::vector<Pair> neg_pairs;
        for (const auto& pr : pairs) {
            bool ip = (pr.i == p1 || pr.i == p2);
            bool jp = (pr.j == p1 || pr.j == p2);
            if (ip && jp) has_pos_p = true;
            else if (ip) cover.push_back(pr.j + 1);
            else if (jp) cover.push_back(pr.i + 1);
            else neg_pairs.push_back(pr);
        }
        std::sort(cover.begin(), cover.end());
        cover.erase(std::unique(cover.begin(), cover.end()), cover.end());
        if (has_pos_p) {
            std::vector<int> cl = cover;
            cl.push_back(p1 + 1); // equivalent since -(p1+1) is unit clause #1; avoids empty input clause in DIMACS!
            cnf.add(std::move(cl));
        }
        for (const auto& pr : neg_pairs) {
            std::vector<int> cl;
            cl.reserve(cover.size() + 2);
            cl.push_back(-(pr.i + 1));
            if (pr.j != pr.i) cl.push_back(-(pr.j + 1));
            cl.insert(cl.end(), cover.begin(), cover.end());
            cnf.add(std::move(cl));
        }
        if (two_way && !has_pos_p && !cover.empty()) {
            int hn = ++top;
            for (int ql : cover) cnf.add2(-ql, hn);
            std::vector<int> conv_cl;
            conv_cl.reserve(neg_pairs.size() + 1);
            conv_cl.push_back(-hn);
            for (const auto& pr : neg_pairs) {
                if (pr.i == pr.j) {
                    conv_cl.push_back(pr.i + 1);
                } else {
                    int pv = ++top;
                    cnf.add2(-pv, pr.i + 1);
                    cnf.add2(-pv, pr.j + 1);
                    conv_cl.push_back(pv);
                }
            }
            cnf.add(std::move(conv_cl));
        }
    }
    return cnf;
}

// Stage P3: |P| = 3, fixed (p1, p2), p3 free with orb_class[p3] >= orb_class[p2], 20 <= |N| <= 21, +w5 +w4
static Cnf build_cnf_p3_super(int p1, int p2) {
    Cnf cnf;
    int cid2 = orb_class[p2];
    int NS = (int)w12_pairs.size();
    const int BASE_P3 = M, BASE_U = 2 * M, BASE_HV = 3 * M;
    std::vector<char> allow_p3(M, 0);
    std::vector<int> p3_lits, n_lits;
    p3_lits.reserve(M); n_lits.reserve(M);
    for (int i = 0; i < M; ++i) {
        int ni = i + 1, pi = BASE_P3 + i + 1, ui = BASE_U + i + 1;
        if (i == p1 || i == p2) {
            cnf.add1(-ni);
            cnf.add1(-pi);
            cnf.add1(ui);
        } else {
            n_lits.push_back(ni);
            if (orb_class[i] >= cid2) {
                allow_p3[i] = 1;
                p3_lits.push_back(pi);
                cnf.add2(-ni, -pi);
                cnf.add2(-ni, ui);
                cnf.add2(-pi, ui);
                cnf.add3(-ui, ni, pi);
            } else {
                cnf.add1(-pi);
                cnf.add2(-ni, ui);
                cnf.add2(-ui, ni);
            }
        }
    }
    if (p3_lits.empty()) cnf.add1(p1 + 1); // contradicts -(p1+1); avoids empty input clause
    else cnf.add(p3_lits);
    int top = 3 * M + NS;
    add_bitwise_amo(cnf, p3_lits, top);

    auto totN = build_totalizer(cnf, n_lits, 22, top);
    cnf.add1(totN[19]);
    cnf.add1(-totN[21]);

    // w=5 zero-singleton clauses (B_(5,6) u == 0 mod 2; every a_O in P U N is odd +-1)
    for (const auto& nbrs : w5_odd_nbrs) {
        for (uint16_t j : nbrs) {
            std::vector<int> cl;
            cl.reserve(nbrs.size());
            cl.push_back(-(BASE_U + j + 1));
            for (uint16_t k : nbrs) if (k != j) cl.push_back(BASE_U + k + 1);
            cnf.add(std::move(cl));
        }
    }

    // w=4 mod-4 no-singleton clauses (zero slack in w4 => a_4 in {0, 1} => sum a_6 in {0, 3} mod 4)
    // j in P (a_j = +1): m4 in {1, 2} cannot be sole nonzero mod-4 contributor
    // j in N (a_j = -1): m4 in {2, 3} cannot be sole nonzero mod-4 contributor (-2==2, -3==1 mod 4)
    for (const auto& nbrs : w4_nbrs) {
        for (const auto& nb : nbrs) {
            uint16_t j = nb.j; uint8_t m4 = nb.m4;
            if (m4 == 1 || m4 == 2) {
                if (j == p1 || j == p2) {
                    std::vector<int> cl;
                    for (const auto& nb2 : nbrs) if (nb2.j != j) cl.push_back(BASE_U + nb2.j + 1);
                    cnf.add(std::move(cl));
                } else if (allow_p3[j]) {
                    std::vector<int> cl;
                    cl.push_back(-(BASE_P3 + j + 1));
                    for (const auto& nb2 : nbrs) if (nb2.j != j) cl.push_back(BASE_U + nb2.j + 1);
                    cnf.add(std::move(cl));
                }
            }
            if ((m4 == 2 || m4 == 3) && j != p1 && j != p2) {
                std::vector<int> cl;
                cl.push_back(-(j + 1));
                for (const auto& nb2 : nbrs) if (nb2.j != j) cl.push_back(BASE_U + nb2.j + 1);
                cnf.add(std::move(cl));
            }
        }
    }

    // Weight-12 exact-forward Clause B
    std::vector<std::vector<int>> part(M);
    std::vector<int> touched, pfix_part, comb;
    touched.reserve(512); pfix_part.reserve(64); comb.reserve(64);
    for (int si = 0; si < NS; ++si) {
        int hv = BASE_HV + si + 1;
        touched.clear(); pfix_part.clear();
        for (const auto& pr : w12_pairs[si]) {
            int i = pr.i, j = pr.j;
            if (i == j) {
                if (i == p1 || i == p2) cnf.add1(hv);
                else {
                    cnf.add2(-(i + 1), hv);
                    if (allow_p3[i]) cnf.add2(-(BASE_P3 + i + 1), hv);
                }
            } else {
                cnf.add3(-(i + 1), -(j + 1), hv);
                bool ip = (i == p1 || i == p2), jp = (j == p1 || j == p2);
                if (ip && jp) {
                    cnf.add1(hv);
                } else if (ip) {
                    if (allow_p3[j]) cnf.add2(-(BASE_P3 + j + 1), hv);
                    pfix_part.push_back(j + 1);
                } else if (jp) {
                    if (allow_p3[i]) cnf.add2(-(BASE_P3 + i + 1), hv);
                    pfix_part.push_back(i + 1);
                } else {
                    if (allow_p3[i]) { if (part[i].empty()) touched.push_back(i); part[i].push_back(j + 1); }
                    if (allow_p3[j]) { if (part[j].empty()) touched.push_back(j); part[j].push_back(i + 1); }
                }
            }
        }
        std::sort(pfix_part.begin(), pfix_part.end());
        pfix_part.erase(std::unique(pfix_part.begin(), pfix_part.end()), pfix_part.end());
        std::vector<int> cl;
        cl.push_back(-hv);
        cl.insert(cl.end(), pfix_part.begin(), pfix_part.end());
        for (int u : touched) cl.push_back(BASE_P3 + u + 1);
        cnf.add(std::move(cl));
        for (int u : touched) {
            comb.clear();
            comb.insert(comb.end(), pfix_part.begin(), pfix_part.end());
            comb.insert(comb.end(), part[u].begin(), part[u].end());
            std::sort(comb.begin(), comb.end());
            comb.erase(std::unique(comb.begin(), comb.end()), comb.end());
            std::vector<int> cl2;
            cl2.reserve(comb.size() + 2);
            cl2.push_back(-hv);
            cl2.push_back(-(BASE_P3 + u + 1));
            cl2.insert(cl2.end(), comb.begin(), comb.end());
            cnf.add(std::move(cl2));
            part[u].clear();
        }
    }
    return cnf;
}

// Stage P3_CLS: |P| = 3 grouped by C_18 class pair (cid1, cid2) with cid1 <= cid2!
// p1 = rep(cid1), p2 in class(cid2) \ {p1} (<= 18 orbits), p3 free with orb_class[p3] >= cid2, 20 <= |N| <= 21, +w5 +w4
static Cnf build_cnf_p3_cls(int cid1, int p1, int cid2) {
    Cnf cnf;
    int NS = (int)w12_pairs.size();
    const int BASE_P3 = M, BASE_U = 2 * M, BASE_HV = 3 * M;
    int top = 3 * M + NS;

    std::vector<int> c2_list;
    std::vector<int> p2_var(M, 0);
    for (int i = 0; i < M; ++i) {
        if (i != p1 && orb_class[i] == cid2) {
            c2_list.push_back(i);
            p2_var[i] = ++top;
        }
    }
    std::vector<char> allow_p3(M, 0);
    std::vector<int> p3_lits, n_lits, p2_lits;
    p3_lits.reserve(M); n_lits.reserve(M); p2_lits.reserve(c2_list.size());
    for (int j : c2_list) p2_lits.push_back(p2_var[j]);

    for (int i = 0; i < M; ++i) {
        int ni = i + 1, pi = BASE_P3 + i + 1, ui = BASE_U + i + 1;
        if (i == p1) {
            cnf.add1(-ni);
            cnf.add1(-pi);
            cnf.add1(ui);
        } else {
            n_lits.push_back(ni);
            int p2v = p2_var[i];
            if (p2v > 0) {
                allow_p3[i] = 1;
                p3_lits.push_back(pi);
                cnf.add2(-ni, -p2v);
                cnf.add2(-ni, -pi);
                cnf.add2(-p2v, -pi);
                cnf.add2(-ni, ui);
                cnf.add2(-p2v, ui);
                cnf.add2(-pi, ui);
                cnf.add({-ui, ni, p2v, pi});
            } else if (orb_class[i] >= cid2) {
                allow_p3[i] = 1;
                p3_lits.push_back(pi);
                cnf.add2(-ni, -pi);
                cnf.add2(-ni, ui);
                cnf.add2(-pi, ui);
                cnf.add3(-ui, ni, pi);
            } else {
                cnf.add1(-pi);
                cnf.add2(-ni, ui);
                cnf.add2(-ui, ni);
            }
        }
    }
    if (p2_lits.empty()) cnf.add1(p1 + 1);
    else cnf.add(p2_lits);
    for (size_t a = 0; a < p2_lits.size(); ++a)
        for (size_t b = a + 1; b < p2_lits.size(); ++b)
            cnf.add2(-p2_lits[a], -p2_lits[b]);

    if (p3_lits.empty()) cnf.add1(p1 + 1);
    else cnf.add(p3_lits);
    add_bitwise_amo(cnf, p3_lits, top);

    auto totN = build_totalizer(cnf, n_lits, 22, top);
    cnf.add1(totN[19]);
    cnf.add1(-totN[21]);

    // w=5 zero-singleton clauses
    for (const auto& nbrs : w5_odd_nbrs) {
        for (uint16_t j : nbrs) {
            std::vector<int> cl;
            cl.reserve(nbrs.size());
            cl.push_back(-(BASE_U + j + 1));
            for (uint16_t k : nbrs) if (k != j) cl.push_back(BASE_U + k + 1);
            cnf.add(std::move(cl));
        }
    }

    // w=4 mod-4 no-singleton clauses
    for (const auto& nbrs : w4_nbrs) {
        for (const auto& nb : nbrs) {
            uint16_t j = nb.j; uint8_t m4 = nb.m4;
            if (m4 == 1 || m4 == 2) {
                if (j == p1) {
                    std::vector<int> cl;
                    for (const auto& nb2 : nbrs) if (nb2.j != j) cl.push_back(BASE_U + nb2.j + 1);
                    cnf.add(std::move(cl));
                } else {
                    if (p2_var[j] > 0) {
                        std::vector<int> cl;
                        cl.push_back(-p2_var[j]);
                        for (const auto& nb2 : nbrs) if (nb2.j != j) cl.push_back(BASE_U + nb2.j + 1);
                        cnf.add(std::move(cl));
                    }
                    if (allow_p3[j]) {
                        std::vector<int> cl;
                        cl.push_back(-(BASE_P3 + j + 1));
                        for (const auto& nb2 : nbrs) if (nb2.j != j) cl.push_back(BASE_U + nb2.j + 1);
                        cnf.add(std::move(cl));
                    }
                }
            }
            if ((m4 == 2 || m4 == 3) && j != p1) {
                std::vector<int> cl;
                cl.push_back(-(j + 1));
                for (const auto& nb2 : nbrs) if (nb2.j != j) cl.push_back(BASE_U + nb2.j + 1);
                cnf.add(std::move(cl));
            }
        }
    }

    // Weight-12 exact-forward Clause B with cov2/cov3 auxiliary cover selectors
    std::vector<std::vector<int>> part2(M), part3(M);
    std::vector<int> touched2, touched3, p1_part;
    touched2.reserve(32); touched3.reserve(512); p1_part.reserve(64);
    for (int si = 0; si < NS; ++si) {
        int hv = BASE_HV + si + 1;
        touched2.clear(); touched3.clear(); p1_part.clear();
        for (const auto& pr : w12_pairs[si]) {
            int i = pr.i, j = pr.j;
            if (i == j) {
                if (i == p1) cnf.add1(hv);
                else {
                    cnf.add2(-(i + 1), hv);
                    if (p2_var[i] > 0) cnf.add2(-p2_var[i], hv);
                    if (allow_p3[i]) cnf.add2(-(BASE_P3 + i + 1), hv);
                }
            } else {
                cnf.add3(-(i + 1), -(j + 1), hv);
                if (i == p1) {
                    if (p2_var[j] > 0) cnf.add2(-p2_var[j], hv);
                    if (allow_p3[j]) cnf.add2(-(BASE_P3 + j + 1), hv);
                    p1_part.push_back(j + 1);
                } else if (j == p1) {
                    if (p2_var[i] > 0) cnf.add2(-p2_var[i], hv);
                    if (allow_p3[i]) cnf.add2(-(BASE_P3 + i + 1), hv);
                    p1_part.push_back(i + 1);
                } else {
                    if (p2_var[i] > 0 && allow_p3[j]) cnf.add3(-p2_var[i], -(BASE_P3 + j + 1), hv);
                    if (p2_var[j] > 0 && allow_p3[i]) cnf.add3(-p2_var[j], -(BASE_P3 + i + 1), hv);
                    if (p2_var[i] > 0) { if (part2[i].empty()) touched2.push_back(i); part2[i].push_back(j + 1); }
                    if (p2_var[j] > 0) { if (part2[j].empty()) touched2.push_back(j); part2[j].push_back(i + 1); }
                    if (allow_p3[i]) { if (part3[i].empty()) touched3.push_back(i); part3[i].push_back(j + 1); }
                    if (allow_p3[j]) { if (part3[j].empty()) touched3.push_back(j); part3[j].push_back(i + 1); }
                }
            }
        }
        std::sort(p1_part.begin(), p1_part.end());
        p1_part.erase(std::unique(p1_part.begin(), p1_part.end()), p1_part.end());
        int cov2 = touched2.empty() ? 0 : ++top;
        int cov3 = touched3.empty() ? 0 : ++top;

        std::vector<int> cl;
        cl.push_back(-hv);
        cl.insert(cl.end(), p1_part.begin(), p1_part.end());
        if (cov2) cl.push_back(cov2);
        if (cov3) cl.push_back(cov3);
        cnf.add(std::move(cl));

        if (cov2) {
            std::vector<int> sel2;
            sel2.reserve(touched2.size() + 1);
            sel2.push_back(-cov2);
            for (int u : touched2) sel2.push_back(p2_var[u]);
            cnf.add(std::move(sel2));
            for (int u : touched2) {
                auto& vec = part2[u];
                std::sort(vec.begin(), vec.end());
                vec.erase(std::unique(vec.begin(), vec.end()), vec.end());
                std::vector<int> cl2;
                cl2.reserve(vec.size() + 2);
                cl2.push_back(-cov2);
                cl2.push_back(-p2_var[u]);
                cl2.insert(cl2.end(), vec.begin(), vec.end());
                cnf.add(std::move(cl2));
                vec.clear();
            }
        }
        if (cov3) {
            std::vector<int> sel3;
            sel3.reserve(touched3.size() + 1);
            sel3.push_back(-cov3);
            for (int u : touched3) sel3.push_back(BASE_P3 + u + 1);
            cnf.add(std::move(sel3));
            for (int u : touched3) {
                auto& vec = part3[u];
                std::sort(vec.begin(), vec.end());
                vec.erase(std::unique(vec.begin(), vec.end()), vec.end());
                std::vector<int> cl3;
                cl3.reserve(vec.size() + 2);
                cl3.push_back(-cov3);
                cl3.push_back(-(BASE_P3 + u + 1));
                cl3.insert(cl3.end(), vec.begin(), vec.end());
                cnf.add(std::move(cl3));
                vec.clear();
            }
        }
    }
    return cnf;
}

// ===================== External lrat-check Runner =====================
static bool run_lrat_check(const std::string& checker_bin, const std::string& cnf_path, const std::string& lrat_path) {
    std::string cmd = "\"" + checker_bin + "\" \"" + cnf_path + "\" \"" + lrat_path + "\" 2>&1";
    FILE* pp = popen(cmd.c_str(), "r");
    if (!pp) return false;
    char buf[512];
    bool saw_verified = false;
    while (std::fgets(buf, sizeof(buf), pp)) {
        if (std::strstr(buf, "VERIFIED") != nullptr) saw_verified = true;
    }
    int st = pclose(pp);
    return saw_verified && WIFEXITED(st) && WEXITSTATUS(st) == 0;
}

struct ProofReceipt {
    int sat_res = 0; // 20 = UNSAT, 10 = SAT
    bool lrat_ok = false;
    int nvars = 0;
    size_t nclauses = 0;
    uint64_t cnf_bytes = 0;
    uint64_t lrat_bytes = 0;
    std::string cnf_sha;
    std::string lrat_sha;
    std::vector<int> model_N; // populated only if sat_res == 10
};

static ProofReceipt solve_and_verify_lrat(const Cnf& cnf, const std::string& checker_bin,
                                          const std::string& scratch_dir, const std::string& tag,
                                          const std::string& save_dir, bool keep_files) {
    ProofReceipt rc;
    rc.nvars = cnf.max_var;
    rc.nclauses = cnf.clauses.size();

    std::string cnf_path = scratch_dir + "/" + tag + ".cnf";
    std::string lrat_path = scratch_dir + "/" + tag + ".lrat";

    if (!cnf.write_dimacs(cnf_path)) {
        rc.sat_res = -1;
        return rc;
    }

    CaDiCaL::Solver s;
    s.set("quiet", 1);
    s.set("lrat", 1);
    s.set("binary", 0);
    if (!s.trace_proof(lrat_path.c_str())) {
        rc.sat_res = -2;
        std::remove(cnf_path.c_str());
        return rc;
    }
    int vars_read = 0;
    const char* derr = s.read_dimacs(cnf_path.c_str(), vars_read, 1);
    if (derr != nullptr) {
        fprintf(stderr, "read_dimacs error on %s: %s\n", cnf_path.c_str(), derr);
        s.close_proof_trace();
        rc.sat_res = -3;
        std::remove(cnf_path.c_str());
        std::remove(lrat_path.c_str());
        return rc;
    }
    int res = s.solve();
    rc.sat_res = res;
    if (res == 10) {
        for (int i = 0; i < M; ++i)
            if (s.val(i + 1) > 0) rc.model_N.push_back(i);
    }
    s.flush_proof_trace();
    s.close_proof_trace();

    if (res == 20) {
        hash_file(cnf_path, rc.cnf_sha, rc.cnf_bytes);
        hash_file(lrat_path, rc.lrat_sha, rc.lrat_bytes);
        rc.lrat_ok = run_lrat_check(checker_bin, cnf_path, lrat_path);
        if (keep_files && !save_dir.empty() && rc.lrat_ok) {
            std::string dst_cnf = save_dir + "/" + tag + ".cnf";
            std::string dst_lrat = save_dir + "/" + tag + ".lrat";
            std::error_code ec;
            fs::copy_file(cnf_path, dst_cnf, fs::copy_options::overwrite_existing, ec);
            fs::copy_file(lrat_path, dst_lrat, fs::copy_options::overwrite_existing, ec);
        }
    }
    std::remove(cnf_path.c_str());
    std::remove(lrat_path.c_str());
    return rc;
}

// Verify mod-2 B_(5,6) refutation of a |P|=1, |N|=16 model allowing up to 2 orbits in N to be even (-2)
static bool check_p1_n16_model_refuted_mod2(int p1, const std::vector<int>& model_N) {
    // Check all 0, 1, or 2 removals from model_N
    std::vector<uint8_t> in_odd(M, 0);
    auto passes_w5 = [&]() -> bool {
        for (const auto& nbrs : w5_odd_nbrs) {
            int par = 0;
            for (uint16_t j : nbrs) par ^= in_odd[j];
            if (par != 0) return false;
        }
        return true;
    };
    in_odd[p1] = 1;
    for (int idx : model_N) in_odd[idx] = 1;
    if (passes_w5()) return false;
    for (size_t a = 0; a < model_N.size(); ++a) {
        in_odd[model_N[a]] = 0;
        if (passes_w5()) return false;
        for (size_t b = a + 1; b < model_N.size(); ++b) {
            in_odd[model_N[b]] = 0;
            if (passes_w5()) return false;
            in_odd[model_N[b]] = 1;
        }
        in_odd[model_N[a]] = 1;
    }
    return true;
}

struct Job {
    std::string stage; // "P1_17_20", "P1_16", "P2_NONSI", "P2_SI", "P3"
    int cid1;
    int p1;
    int p2;
    bool keep;
};

int main(int argc, char** argv) {
    // Usage: ./c37a_c19_lrat_replay <mode> <cid_lo> <cid_hi> <nthreads> <checker_bin> <scratch_dir> <out_jsonl> [save_dir]
    // mode: P1 | P2_NONSI | P2_SI | P3 | SMOKE
    if (argc < 8) {
        fprintf(stderr, "Usage: %s <P1|P2_NONSI|P2_SI|P3|SMOKE> <cid_lo> <cid_hi> <threads> <lrat_check> <scratch_dir> <out_jsonl> [save_dir]\n", argv[0]);
        return 2;
    }
    std::string mode = argv[1];
    int cid_lo = atoi(argv[2]);
    int cid_hi = atoi(argv[3]);
    int nthreads = atoi(argv[4]);
    std::string checker_bin = argv[5];
    std::string scratch_dir = argv[6];
    std::string out_jsonl = argv[7];
    std::string save_dir = argc > 8 ? argv[8] : "";

    fs::create_directories(scratch_dir);
    if (!save_dir.empty()) fs::create_directories(save_dir);

    auto t0 = std::chrono::steady_clock::now();
    build_geometry();
    auto t1 = std::chrono::steady_clock::now();
    printf("Built C19 geometry: M=%d M5=%d M4=%d classes=%zu w12=%zu in %.3fs\n",
           M, M5, M4, classes.size(), w12_pairs.size(),
           std::chrono::duration<double>(t1 - t0).count());
    fflush(stdout);

    std::vector<Job> jobs;
    auto is_hard_p3 = [](int p1, int p2) {
        return (p1==21 && p2==496) || (p1==83 && (p2==330 || p2==353 || p2==1168 || p2==1177))
            || (p1==148 && (p2==337 || p2==613));
    };

    if (mode == "P1") {
        for (const auto& c : classes) {
            if (c.cid < cid_lo || c.cid > cid_hi) continue;
            jobs.push_back({"P1_17_20", c.cid, c.rep, -1, true});
            jobs.push_back({"P1_16",    c.cid, c.rep, -1, true});
        }
    } else if (mode == "P2_NONSI") {
        for (const auto& c : classes) {
            if (c.cid < cid_lo || c.cid > cid_hi || c.sd == 0) continue;
            jobs.push_back({"P2_NONSI", c.cid, c.rep, -1, true});
        }
    } else if (mode == "P2_SI") {
        for (const auto& c : classes) {
            if (c.cid < cid_lo || c.cid > cid_hi || c.sd > 0) continue;
            bool first_in_cls = true;
            for (int j = 0; j < M; ++j) {
                if (j != c.rep && orb_class[j] >= c.cid) {
                    jobs.push_back({"P2_SI", c.cid, c.rep, j, first_in_cls});
                    first_in_cls = false;
                }
            }
        }
    } else if (mode == "P3") {
        for (const auto& c : classes) {
            if (c.cid < cid_lo || c.cid > cid_hi) continue;
            bool first_in_cls = true;
            for (int j = 0; j < M; ++j) {
                if (j != c.rep && orb_class[j] >= c.cid) {
                    bool keep = first_in_cls || is_hard_p3(c.rep, j);
                    jobs.push_back({"P3", c.cid, c.rep, j, keep});
                    first_in_cls = false;
                }
            }
        }
    } else if (mode == "P3_CLS") {
        for (const auto& c : classes) {
            if (c.cid < cid_lo || c.cid > cid_hi) continue;
            for (int cid2 = c.cid; cid2 < (int)classes.size(); ++cid2) {
                bool keep = (cid2 == c.cid && (c.cid == 0 || c.cid == 13 || c.cid == 40 || c.cid == 52 || c.cid == 85));
                jobs.push_back({"P3_CLS", c.cid, c.rep, cid2, keep});
            }
        }
    } else if (mode == "SMOKE") {
        // Quick smoke test covering every stage + 2-way P2 + hard P3
        jobs.push_back({"P1_17_20", orb_class[78], 78, -1, true});
        jobs.push_back({"P1_16",    orb_class[78], 78, -1, true});
        jobs.push_back({"P2_NONSI", 0, classes[0].rep, -1, true});
        jobs.push_back({"P2_SI",    orb_class[62], 62, 1226, true});
        jobs.push_back({"P3",       orb_class[21], 21, 496, true});
        jobs.push_back({"P3",       orb_class[83], 83, 330, true});
    } else {
        fprintf(stderr, "Unknown mode: %s\n", mode.c_str());
        return 2;
    }

    printf("Launching LRAT replay mode=%s cids=%d..%d: %zu jobs on %d threads...\n",
           mode.c_str(), cid_lo, cid_hi, jobs.size(), nthreads);
    fflush(stdout);

    std::ofstream fout(out_jsonl, std::ios::out | std::ios::trunc);
    if (!fout) { fprintf(stderr, "Failed to open %s\n", out_jsonl.c_str()); return 3; }

    std::atomic<size_t> next_idx{0}, done{0}, n_verified{0}, n_fail{0};
    std::atomic<uint64_t> total_lrat_bytes{0}, total_cnf_bytes{0};
    std::mutex io_mtx;

    auto worker = [&](int tid) {
        (void)tid;
        while (true) {
            size_t idx = next_idx.fetch_add(1);
            if (idx >= jobs.size()) break;
            const auto& jb = jobs[idx];
            std::string tag = jb.stage + "_c" + std::to_string(jb.cid1) + "_p" + std::to_string(jb.p1)
                            + (jb.p2 >= 0 ? ("_q" + std::to_string(jb.p2)) : "");
            std::string submode = jb.stage;
            ProofReceipt rc;
            int n_models_blocked = 0;
            bool models_w5_ok = true;

            if (jb.stage == "P1_17_20") {
                Cnf cnf = build_cnf_p1(jb.p1, 17, 20, true);
                rc = solve_and_verify_lrat(cnf, checker_bin, scratch_dir, tag, save_dir, jb.keep);
            } else if (jb.stage == "P1_16") {
                std::vector<std::vector<int>> blocked;
                while (true) {
                    Cnf cnf = build_cnf_p1(jb.p1, 16, 16, true, blocked);
                    rc = solve_and_verify_lrat(cnf, checker_bin, scratch_dir, tag, save_dir, jb.keep);
                    if (rc.sat_res == 10) {
                        if (!check_p1_n16_model_refuted_mod2(jb.p1, rc.model_N)) {
                            models_w5_ok = false;
                            break;
                        }
                        blocked.push_back(rc.model_N);
                        n_models_blocked++;
                        if (n_models_blocked > 32) { models_w5_ok = false; break; }
                    } else {
                        break;
                    }
                }
                if (n_models_blocked > 0) submode = "P1_16_BLOCKED_EXHAUSTIVE";
            } else if (jb.stage == "P2_NONSI") {
                Cnf cnf = build_cnf_p2_non_si(jb.cid1, jb.p1);
                rc = solve_and_verify_lrat(cnf, checker_bin, scratch_dir, tag, save_dir, jb.keep);
            } else if (jb.stage == "P2_SI") {
                Cnf cnf = build_cnf_p2_pair(jb.p1, jb.p2, false);
                rc = solve_and_verify_lrat(cnf, checker_bin, scratch_dir, tag, save_dir, jb.keep);
                if (rc.sat_res == 10) {
                    // Forward-SAT survivor -> escalate to exact two-way sign balance & ALWAYS keep!
                    submode = "P2_SI_TWOWAY";
                    Cnf cnf2 = build_cnf_p2_pair(jb.p1, jb.p2, true);
                    rc = solve_and_verify_lrat(cnf2, checker_bin, scratch_dir, tag + "_2way", save_dir, true);
                }
            } else if (jb.stage == "P3") {
                Cnf cnf = build_cnf_p3_super(jb.p1, jb.p2);
                rc = solve_and_verify_lrat(cnf, checker_bin, scratch_dir, tag, save_dir, jb.keep);
            } else if (jb.stage == "P3_CLS") {
                Cnf cnf = build_cnf_p3_cls(jb.cid1, jb.p1, jb.p2); // jb.p2 holds cid2!
                rc = solve_and_verify_lrat(cnf, checker_bin, scratch_dir, tag, save_dir, jb.keep);
            }

            bool ok = (rc.sat_res == 20 && rc.lrat_ok && models_w5_ok);
            if (ok) n_verified.fetch_add(1);
            else n_fail.fetch_add(1);
            total_cnf_bytes.fetch_add(rc.cnf_bytes);
            total_lrat_bytes.fetch_add(rc.lrat_bytes);

            std::ostringstream js;
            js << "{\"stage\":\"" << submode
               << "\",\"cid1\":" << jb.cid1
               << ",\"p1\":" << jb.p1
               << ",\"p2\":" << jb.p2
               << ",\"res\":" << rc.sat_res
               << ",\"lrat_verified\":" << (rc.lrat_ok ? "true" : "false")
               << ",\"models_blocked\":" << n_models_blocked
               << ",\"models_w5_refuted\":" << (models_w5_ok ? "true" : "false")
               << ",\"nvars\":" << rc.nvars
               << ",\"nclauses\":" << rc.nclauses
               << ",\"cnf_bytes\":" << rc.cnf_bytes
               << ",\"lrat_bytes\":" << rc.lrat_bytes
               << ",\"cnf_sha256\":\"" << rc.cnf_sha
               << "\",\"lrat_sha256\":\"" << rc.lrat_sha
               << "\"}\n";

            size_t d = done.fetch_add(1) + 1;
            {
                std::lock_guard<std::mutex> lk(io_mtx);
                fout << js.str();
                if (!ok || d <= 10 || d % 100 == 0 || d == jobs.size()) {
                    fout.flush();
                    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t1).count();
                    double rate = d / std::max(1e-6, el);
                    double eta = (jobs.size() - d) / std::max(1e-6, rate);
                    printf("[%6.1fs] %zu/%zu (%.1f/s ETA %.0fs) %s c%d (%d,%d) res=%d lrat=%d blk=%d lratB=%llu | VER=%zu FAIL=%zu\n",
                           el, d, jobs.size(), rate, eta, submode.c_str(), jb.cid1, jb.p1, jb.p2,
                           rc.sat_res, rc.lrat_ok ? 1 : 0, n_models_blocked,
                           (unsigned long long)rc.lrat_bytes, n_verified.load(), n_fail.load());
                    fflush(stdout);
                }
            }
        }
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < nthreads; ++t) ths.emplace_back(worker, t);
    for (auto& th : ths) th.join();
    fout.flush();
    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t1).count();
    printf("DONE mode=%s cids=%d..%d in %.2fs | VERIFIED=%zu/%zu FAIL=%zu | CNF=%.2f MiB LRAT=%.2f MiB\n",
           mode.c_str(), cid_lo, cid_hi, el, n_verified.load(), jobs.size(), n_fail.load(),
           total_cnf_bytes.load() / 1048576.0, total_lrat_bytes.load() / 1048576.0);
    return n_fail.load() == 0 ? 0 : 1;
}
