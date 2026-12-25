#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <mutex>
#include <string>
#include <thread>
#include <vector>
using namespace std;

static const int OGR[17] = {0, 0, 1, 3, 6, 11, 17, 25, 34, 44, 55, 72, 85, 106, 127, 151, 177};

struct Bits {
    uint64_t w0 = 0, w1 = 0, w2 = 0;
    inline void set(int i) {
        if (i < 64) w0 |= (1ULL << i);
        else if (i < 128) w1 |= (1ULL << (i - 64));
        else w2 |= (1ULL << (i - 128));
    }
    inline void clr(int i) {
        if (i < 64) w0 &= ~(1ULL << i);
        else if (i < 128) w1 &= ~(1ULL << (i - 64));
        else w2 &= ~(1ULL << (i - 128));
    }
    inline bool intersects(const Bits& o) const {
        return (w0 & o.w0) | (w1 & o.w1) | (w2 & o.w2);
    }
    inline Bits operator|(const Bits& o) const {
        return {w0 | o.w0, w1 | o.w1, w2 | o.w2};
    }
    inline Bits shr(int s) const {
        if (s < 64) {
            if (s == 0) return *this;
            int inv = 64 - s;
            return {(w0 >> s) | (w1 << inv), (w1 >> s) | (w2 << inv), w2 >> s};
        } else if (s < 128) {
            int bs = s - 64;
            if (bs == 0) return {w1, w2, 0};
            return {(w1 >> bs) | (w2 << (64 - bs)), w2 >> bs, 0};
        } else {
            return {w2 >> (s - 128), 0, 0};
        }
    }
};

static inline int L_bound(int m, int S) {
    if (m <= 0) return (S == 0) ? 0 : 1000000000;
    if (S < m) return 1000000000;
    int q = S / m;
    int r = S % m;
    return r * (q + 1) * (q + 1) + (m - r) * q * q;
}

static inline int L_bound_ends(int m, int S, int a, int b) {
    if (m <= 0) return (S == 0) ? 0 : 1000000000;
    if (m == 1) return (S >= a && S >= b) ? S * S : 1000000000;
    if (a + b > S) return 1000000000;
    if (a < b) swap(a, b);
    int extra = 0;
    if (a * m > S) {
        extra += a * a; S -= a; m--;
        if (m == 1) return (S >= b) ? (extra + S * S) : 1000000000;
        if (b * m > S) { extra += b * b; S -= b; m--; }
    }
    return extra + L_bound(m, S);
}

atomic<int> g_best_S;
mutex g_mtx;
vector<int> g_best_A;
int g_best_D = -1;

struct Solver {
    int N, D, T_sums;
    int local_best_S;
    uint64_t nodes = 0;

    int lo[18], hi[18];
    int nlo, nhi;
    Bits used_diff, lo_bits, hi_bits, lo_rev_bits;
    uint64_t sum_w[6] = {0};

    inline void set_sum(int s) { sum_w[s >> 6] |= (1ULL << (s & 63)); }
    inline void clr_sum(int s) { sum_w[s >> 6] &= ~(1ULL << (s & 63)); }

    inline int get_dmin() const {
        uint64_t a0 = (~used_diff.w0) & ~1ULL;
        if (a0) return __builtin_ctzll(a0);
        uint64_t a1 = ~used_diff.w1;
        if (a1) return 64 + __builtin_ctzll(a1);
        uint64_t a2 = ~used_diff.w2;
        if (a2) return 128 + __builtin_ctzll(a2);
        return D;
    }

    inline int min_unused_sum(int k) const {
        int sum = 0, got = 0;
        uint64_t ws[3] = {(~used_diff.w0) & ~1ULL, ~used_diff.w1, ~used_diff.w2};
        for (int word = 0; word < 3 && got < k; word++) {
            uint64_t av = ws[word];
            while (av && got < k) {
                sum += (word << 6) + __builtin_ctzll(av);
                got++; av &= av - 1;
            }
        }
        return sum;
    }

    inline int next_sum_after(int pos) const {
        int s = pos + 1, w = s >> 6;
        uint64_t m = sum_w[w] & (~0ULL << (s & 63));
        if (m) return (w << 6) + __builtin_ctzll(m);
        int end_w = (2 * D) >> 6;
        for (w++; w <= end_w; w++) if (sum_w[w]) return (w << 6) + __builtin_ctzll(sum_w[w]);
        return 2 * D;
    }

    inline int prev_sum_before(int pos) const {
        int s = pos - 1, w = s >> 6, bit = s & 63;
        uint64_t m = sum_w[w];
        if (bit < 63) m &= (1ULL << (bit + 1)) - 1ULL;
        if (m) return (w << 6) + (63 - __builtin_clzll(m));
        for (w--; w >= 0; w--) if (sum_w[w]) return (w << 6) + (63 - __builtin_clzll(sum_w[w]));
        return 0;
    }

    struct LockState {
        int lo_cut, lo_S, lo_cnt, lo_last;
        int hi_cut, hi_S, hi_cnt, hi_first;
    };

    inline LockState advance_lo(const LockState& st, int new_lo_cut) const {
        LockState ns = st;
        if (new_lo_cut <= st.lo_cut) return ns;
        int start = st.lo_cut + 1, cur_w = start >> 6, lim_w = new_lo_cut >> 6, prev = st.lo_last;
        for (int w = cur_w; w <= lim_w; w++) {
            uint64_t m = sum_w[w];
            if (w == cur_w) m &= (~0ULL << (start & 63));
            if (w == lim_w) { int rem = new_lo_cut & 63; if (rem < 63) m &= (1ULL << (rem + 1)) - 1ULL; }
            while (m) {
                int s = (w << 6) + __builtin_ctzll(m);
                int g = s - prev; ns.lo_S += g * g; prev = s; ns.lo_cnt++;
                m &= m - 1;
            }
        }
        ns.lo_last = prev; ns.lo_cut = new_lo_cut;
        return ns;
    }

    inline LockState advance_hi(const LockState& st, int new_hi_cut) const {
        LockState ns = st;
        if (new_hi_cut >= st.hi_cut) return ns;
        int hi_end = st.hi_cut - 1, end_w = hi_end >> 6, start_w = new_hi_cut >> 6, next_s = st.hi_first;
        for (int w = end_w; w >= start_w; w--) {
            uint64_t m = sum_w[w];
            if (w == end_w) { int rem = hi_end & 63; if (rem < 63) m &= (1ULL << (rem + 1)) - 1ULL; }
            if (w == start_w) m &= (~0ULL << (new_hi_cut & 63));
            while (m) {
                int b = 63 - __builtin_clzll(m);
                int s = (w << 6) + b;
                int g = next_s - s; ns.hi_S += g * g; next_s = s; ns.hi_cnt++;
                m ^= (1ULL << b);
            }
        }
        ns.hi_first = next_s; ns.hi_cut = new_hi_cut;
        return ns;
    }

    inline int exact_mid_S(const LockState& st) const {
        int S = st.lo_S + st.hi_S, prev = st.lo_last;
        int start = st.lo_last + 1, end = st.hi_first;
        int cur_w = start >> 6, end_w = end >> 6;
        for (int w = cur_w; w <= end_w; w++) {
            uint64_t m = sum_w[w];
            if (w == cur_w) m &= (~0ULL << (start & 63));
            if (w == end_w) { int rem = end & 63; if (rem < 63) m &= (1ULL << (rem + 1)) - 1ULL; }
            while (m) {
                int s = (w << 6) + __builtin_ctzll(m);
                int g = s - prev; S += g * g; prev = s;
                m &= m - 1;
            }
        }
        return S;
    }

    void report_hit(int S, int last_x) {
        lock_guard<mutex> lk(g_mtx);
        if (S < g_best_S.load(memory_order_relaxed)) {
            g_best_S.store(S, memory_order_relaxed);
            g_best_D = D;
            g_best_A.clear();
            for (int i = 0; i < nlo; i++) g_best_A.push_back(lo[i]);
            g_best_A.push_back(last_x);
            for (int i = nhi - 1; i >= 0; i--) g_best_A.push_back(hi[i]);
            printf("  *** NEW GLOBAL BEST n=%d D=%d S=%d A=[", N, D, S);
            for (int i = 0; i < N; i++) printf("%d%s", g_best_A[i], i + 1 < N ? "," : "");
            printf("] ***\n");
            fflush(stdout);
        }
        local_best_S = g_best_S.load(memory_order_relaxed);
    }

    void dfs(int placed, const LockState& st) {
        nodes++;
        if ((nodes & 65535) == 0) local_best_S = g_best_S.load(memory_order_relaxed);
        int rem = N - placed;
        int p = lo[nlo - 1], q = hi[nhi - 1];
        int d_min = get_dmin();

        if (rem == 1) {
            int x_lo = p + d_min, x_hi = q - d_min;
            if (x_lo > x_hi) return;
            int new_lo_cut = min(p + d_min - 1, D);
            int new_hi_cut = max(D + q - d_min + 1, D + 1);
            LockState nst = advance_hi(advance_lo(st, new_lo_cut), new_hi_cut);
            if (nst.lo_S + nst.hi_S >= local_best_S) return;
            for (int x = x_lo; x <= x_hi; x++) {
                Bits d_lo = lo_rev_bits.shr(D - x);
                if (d_lo.intersects(used_diff)) continue;
                Bits d_hi = hi_bits.shr(x);
                if (d_hi.intersects(used_diff)) continue;
                if (d_lo.intersects(d_hi)) continue;
                set_sum(2 * x);
                for (int i = 0; i < nlo; i++) set_sum(x + lo[i]);
                for (int i = 0; i < nhi; i++) set_sum(x + hi[i]);
                int S = exact_mid_S(nst);
                if (S < local_best_S) report_hit(S, x);
                clr_sum(2 * x);
                for (int i = 0; i < nlo; i++) clr_sum(x + lo[i]);
                for (int i = 0; i < nhi; i++) clr_sum(x + hi[i]);
            }
            return;
        }

        int span_pq = q - p;
        if (span_pq < OGR[rem + 2]) return;
        if (span_pq < min_unused_sum(rem + 1)) return;

        int new_lo_cut = min(p + d_min - 1, D);
        int new_hi_cut = max(D + q - d_min + 1, D + 1);
        LockState nst = advance_hi(advance_lo(st, new_lo_cut), new_hi_cut);

        if (placed >= 4) {
            int locked_S = nst.lo_S + nst.hi_S;
            if (locked_S >= local_best_S) return;
            int rem_sums = T_sums - (nst.lo_cnt + nst.hi_cnt);
            int rem_gaps = rem_sums + 1;
            int span = nst.hi_first - nst.lo_last;
            int nxt_lo = min(next_sum_after(nst.lo_last), p + d_min);
            int prv_hi = max(prev_sum_before(nst.hi_first), D + q - d_min);
            int g_lo = max(1, nxt_lo - nst.lo_last);
            int g_hi = max(1, nst.hi_first - prv_hi);
            if (locked_S + L_bound_ends(rem_gaps, span, g_lo, g_hi) >= local_best_S) return;
        }

        bool place_lo = (nlo <= nhi);
        if (place_lo) {
            int x_lo = p + d_min, x_hi = q - OGR[rem + 1];
            for (int x = x_lo; x <= x_hi; x++) {
                Bits d_lo = lo_rev_bits.shr(D - x);
                if (d_lo.intersects(used_diff)) continue;
                Bits d_hi = hi_bits.shr(x);
                if (d_hi.intersects(used_diff)) continue;
                if (d_lo.intersects(d_hi)) continue;
                Bits old_diff = used_diff;
                used_diff = used_diff | d_lo | d_hi;
                lo[nlo++] = x; lo_bits.set(x); lo_rev_bits.set(D - x);
                set_sum(2 * x);
                for (int i = 0; i < nlo - 1; i++) set_sum(x + lo[i]);
                for (int i = 0; i < nhi; i++) set_sum(x + hi[i]);
                dfs(placed + 1, nst);
                clr_sum(2 * x);
                for (int i = 0; i < nlo - 1; i++) clr_sum(x + lo[i]);
                for (int i = 0; i < nhi; i++) clr_sum(x + hi[i]);
                nlo--; lo_bits.clr(x); lo_rev_bits.clr(D - x);
                used_diff = old_diff;
            }
        } else {
            int y_lo = p + OGR[rem + 1], y_hi = q - d_min;
            if (placed == 3) y_hi = min(y_hi, D - lo[1]);
            for (int y = y_hi; y >= y_lo; y--) {
                Bits d_lo = lo_rev_bits.shr(D - y);
                if (d_lo.intersects(used_diff)) continue;
                Bits d_hi = hi_bits.shr(y);
                if (d_hi.intersects(used_diff)) continue;
                if (d_lo.intersects(d_hi)) continue;
                Bits old_diff = used_diff;
                used_diff = used_diff | d_lo | d_hi;
                hi[nhi++] = y; hi_bits.set(y);
                set_sum(2 * y);
                for (int i = 0; i < nlo; i++) set_sum(y + lo[i]);
                for (int i = 0; i < nhi - 1; i++) set_sum(y + hi[i]);
                dfs(placed + 1, nst);
                clr_sum(2 * y);
                for (int i = 0; i < nlo; i++) clr_sum(y + lo[i]);
                for (int i = 0; i < nhi - 1; i++) clr_sum(y + hi[i]);
                nhi--; hi_bits.clr(y);
                used_diff = old_diff;
            }
        }
    }

    uint64_t solve_D(int n, int d) {
        N = n; D = d; T_sums = n * (n + 1) / 2;
        local_best_S = g_best_S.load(memory_order_relaxed);
        nodes = 0;
        memset(sum_w, 0, sizeof(sum_w));
        used_diff = Bits(); lo_bits = Bits(); hi_bits = Bits(); lo_rev_bits = Bits();
        lo[0] = 0; nlo = 1; lo_bits.set(0); lo_rev_bits.set(D);
        hi[0] = D; nhi = 1; hi_bits.set(D);
        used_diff.set(D);
        set_sum(0); set_sum(D); set_sum(2 * D);
        LockState init{0, 0, 1, 0, 2 * D, 0, 1, 2 * D};
        dfs(2, init);
        return nodes;
    }
};

int main(int argc, char** argv) {
    int n = stoi(argv[1]), d_lo = stoi(argv[2]), d_hi = stoi(argv[3]), inc = stoi(argv[4]);
    int nthreads = (argc > 5) ? stoi(argv[5]) : 2;
    g_best_S.store(inc);

    // Build diameter work queue ordered from likely minimizer region outward!
    // Wait: for n=14, try D = 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 128, 127, 139..d_hi!
    vector<int> Ds;
    if (n == 14 && d_lo == 127) {
        for (int d = 129; d <= min(d_hi, 138); d++) Ds.push_back(d);
        if (128 >= d_lo && 128 <= d_hi) Ds.push_back(128);
        if (127 >= d_lo && 127 <= d_hi) Ds.push_back(127);
        for (int d = 139; d <= d_hi; d++) Ds.push_back(d);
    } else {
        for (int d = d_lo; d <= d_hi; d++) Ds.push_back(d);
    }

    atomic<size_t> next_idx{0};
    atomic<uint64_t> tot_nodes{0};
    auto t0 = chrono::steady_clock::now();
    int m = n * (n + 1) / 2 - 1;

    auto worker = [&]() {
        while (true) {
            size_t idx = next_idx.fetch_add(1);
            if (idx >= Ds.size()) break;
            int d = Ds[idx];
            int cur_inc = g_best_S.load(memory_order_relaxed);
            if (L_bound(m, 2 * d) >= cur_inc) {
                lock_guard<mutex> lk(g_mtx);
                printf("PROVER_A n=%2d D=%3d | CUTOFF (L=%d >= inc=%d) | nodes=0 (0.00s)\n", n, d, L_bound(m, 2 * d), cur_inc);
                fflush(stdout);
                continue;
            }
            auto td = chrono::steady_clock::now();
            Solver s;
            uint64_t nd = s.solve_D(n, d);
            tot_nodes.fetch_add(nd);
            double dt = chrono::duration<double>(chrono::steady_clock::now() - td).count();
            int end_inc = g_best_S.load(memory_order_relaxed);
            lock_guard<mutex> lk(g_mtx);
            printf("PROVER_A n=%2d D=%3d | done (inc=%4d) | nodes=%11llu (%.2fs)\n",
                   n, d, end_inc, (unsigned long long)nd, dt);
            fflush(stdout);
        }
    };

    vector<thread> ts;
    for (int t = 0; t < nthreads; t++) ts.emplace_back(worker);
    for (auto& t : ts) t.join();

    double tot_t = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("PROVER_A_DONE n=%d D=[%d..%d] final_inc=%d tot_nodes=%llu wall=%.2fs (%.2f Mnodes/s)\n",
           n, d_lo, d_hi, g_best_S.load(), (unsigned long long)tot_nodes.load(), tot_t,
           tot_nodes.load() / (tot_t * 1e6 + 1e-9));
    return 0;
}
