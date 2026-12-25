// Completely independent Prover B for Erdos Problem #153:
// - Uses plain byte arrays (used_diff[], sum_present[]) instead of 192-bit shift bitsets.
// - Uses opposite branching order (hi-first, ascending hi, descending lo, mirror symmetry lo[1] <= D - hi[1]).
// - Uses conservative locked sums ([0..p] and [D+q..2D]) + plain balanced L(m, span) (no incremental LockState, no L_bound_ends, no min_unused_sum).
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

static inline int balanced_L(int m, int S) {
    if (m <= 0) return (S == 0) ? 0 : 1000000000;
    if (S < m) return 1000000000;
    int q = S / m, r = S % m;
    return r * (q + 1) * (q + 1) + (m - r) * q * q;
}

atomic<int> g_inc;
mutex g_mtx;
vector<int> g_best_A;
int g_best_D = -1;

struct IndSolver {
    int N, D, T_sums, loc_inc;
    uint64_t nodes = 0;
    int lo[18], hi[18], nlo, nhi;
    alignas(8) uint8_t used_diff[256];
    alignas(8) uint8_t sum_present[512];

    inline int check_and_bound() const {
        int p = lo[nlo - 1], q = hi[nhi - 1];
        int S = 0, cnt = 1, prev = 0;
        int s = 1;
        while (s <= p) {
            if ((s & 7) == 0 && s + 7 <= p) {
                uint64_t blk;
                memcpy(&blk, sum_present + s, 8);
                if (blk == 0) { s += 8; continue; }
            }
            if (sum_present[s]) {
                int g = s - prev; S += g * g; prev = s; cnt++;
            }
            s++;
        }
        int last_lo = prev;
        if (S >= loc_inc) return S;

        int first_hi = 2 * D, prev_hi = -1;
        s = max(D + q, last_lo + 1);
        int end = 2 * D;
        while (s <= end) {
            if ((s & 7) == 0 && s + 7 <= end) {
                uint64_t blk;
                memcpy(&blk, sum_present + s, 8);
                if (blk == 0) { s += 8; continue; }
            }
            if (sum_present[s]) {
                if (prev_hi < 0) first_hi = s;
                else { int g = s - prev_hi; S += g * g; }
                prev_hi = s; cnt++;
            }
            s++;
        }
        if (S >= loc_inc) return S;
        int rem_gaps = (T_sums - cnt) + 1;
        return S + balanced_L(rem_gaps, first_hi - last_lo);
    }

    inline int full_S() const {
        int S = 0, prev = 0, end = 2 * D;
        int s = 1;
        while (s <= end) {
            if ((s & 7) == 0 && s + 7 <= end) {
                uint64_t blk;
                memcpy(&blk, sum_present + s, 8);
                if (blk == 0) { s += 8; continue; }
            }
            if (sum_present[s]) {
                int g = s - prev; S += g * g; prev = s;
            }
            s++;
        }
        return S;
    }

    inline bool try_place_diffs(int x, int* added, int& nadd) {
        nadd = 0;
        for (int i = 0; i < nlo; i++) {
            int d = x - lo[i];
            if (used_diff[d]) {
                for (int k = 0; k < nadd; k++) used_diff[added[k]] = 0;
                return false;
            }
            used_diff[d] = 1; added[nadd++] = d;
        }
        for (int i = 0; i < nhi; i++) {
            int d = hi[i] - x;
            if (used_diff[d]) {
                for (int k = 0; k < nadd; k++) used_diff[added[k]] = 0;
                return false;
            }
            used_diff[d] = 1; added[nadd++] = d;
        }
        return true;
    }

    void record_best(int S, int last_x) {
        lock_guard<mutex> lk(g_mtx);
        if (S < g_inc.load(memory_order_relaxed)) {
            g_inc.store(S, memory_order_relaxed);
            g_best_D = D;
            g_best_A.clear();
            for (int i = 0; i < nlo; i++) g_best_A.push_back(lo[i]);
            if (last_x >= 0) g_best_A.push_back(last_x);
            for (int i = nhi - 1; i >= 0; i--) g_best_A.push_back(hi[i]);
            printf("  *** PROVER_B NEW BEST n=%d D=%d S=%d A=[", N, D, S);
            for (int i = 0; i < N; i++) printf("%d%s", g_best_A[i], i + 1 < N ? "," : "");
            printf("] ***\n");
            fflush(stdout);
        }
        loc_inc = g_inc.load(memory_order_relaxed);
    }

    void dfs(int placed) {
        nodes++;
        if ((nodes & 65535) == 0) loc_inc = g_inc.load(memory_order_relaxed);
        int rem = N - placed;
        if (rem == 0) {
            int S = full_S();
            if (S < loc_inc) record_best(S, -1);
            return;
        }

        int p = lo[nlo - 1], q = hi[nhi - 1];
        if (q - p < OGR[rem + 2]) return;

        int added[20], nadd;
        if (rem == 1) {
            for (int x = p + 1; x <= q - 1; x++) {
                if (!try_place_diffs(x, added, nadd)) continue;
                sum_present[2 * x] = 1;
                for (int i = 0; i < nlo; i++) sum_present[x + lo[i]] = 1;
                for (int i = 0; i < nhi; i++) sum_present[x + hi[i]] = 1;
                int S = full_S();
                if (S < loc_inc) record_best(S, x);
                sum_present[2 * x] = 0;
                for (int i = 0; i < nlo; i++) sum_present[x + lo[i]] = 0;
                for (int i = 0; i < nhi; i++) sum_present[x + hi[i]] = 0;
                for (int k = 0; k < nadd; k++) used_diff[added[k]] = 0;
            }
            return;
        }

        if (placed >= 4 && check_and_bound() >= loc_inc) return;

        if (nhi <= nlo) {
            int y_lo = p + OGR[rem + 1], y_hi = q - 1;
            for (int y = y_lo; y <= y_hi; y++) {
                if (!try_place_diffs(y, added, nadd)) continue;
                hi[nhi++] = y;
                sum_present[2 * y] = 1;
                for (int i = 0; i < nlo; i++) sum_present[y + lo[i]] = 1;
                for (int i = 0; i < nhi - 1; i++) sum_present[y + hi[i]] = 1;
                dfs(placed + 1);
                sum_present[2 * y] = 0;
                for (int i = 0; i < nlo; i++) sum_present[y + lo[i]] = 0;
                for (int i = 0; i < nhi - 1; i++) sum_present[y + hi[i]] = 0;
                nhi--;
                for (int k = 0; k < nadd; k++) used_diff[added[k]] = 0;
            }
        } else {
            int x_lo = p + 1, x_hi = q - OGR[rem + 1];
            if (placed == 3) x_hi = min(x_hi, D - hi[1]);
            for (int x = x_hi; x >= x_lo; x--) {
                if (!try_place_diffs(x, added, nadd)) continue;
                lo[nlo++] = x;
                sum_present[2 * x] = 1;
                for (int i = 0; i < nlo - 1; i++) sum_present[x + lo[i]] = 1;
                for (int i = 0; i < nhi; i++) sum_present[x + hi[i]] = 1;
                dfs(placed + 1);
                sum_present[2 * x] = 0;
                for (int i = 0; i < nlo - 1; i++) sum_present[x + lo[i]] = 0;
                for (int i = 0; i < nhi; i++) sum_present[x + hi[i]] = 0;
                nlo--;
                for (int k = 0; k < nadd; k++) used_diff[added[k]] = 0;
            }
        }
    }

    uint64_t solve_D(int n, int d) {
        N = n; D = d; T_sums = n * (n + 1) / 2;
        loc_inc = g_inc.load(memory_order_relaxed);
        nodes = 0;
        memset(used_diff, 0, sizeof(used_diff));
        memset(sum_present, 0, sizeof(sum_present));
        lo[0] = 0; nlo = 1;
        hi[0] = D; nhi = 1;
        used_diff[D] = 1;
        sum_present[0] = sum_present[D] = sum_present[2 * D] = 1;
        dfs(2);
        return nodes;
    }
};

int main(int argc, char** argv) {
    int n = stoi(argv[1]), d_lo = stoi(argv[2]), d_hi = stoi(argv[3]), inc = stoi(argv[4]);
    int nthreads = (argc > 5) ? stoi(argv[5]) : 2;
    g_inc.store(inc);
    vector<int> Ds;
    if (n == 14 && d_lo == 127) {
        Ds.push_back(129);
        for (int d = 127; d <= d_hi; d++) if (d != 129) Ds.push_back(d);
    } else {
        for (int d = d_lo; d <= d_hi; d++) Ds.push_back(d);
    }
    atomic<size_t> next_idx{0};
    atomic<uint64_t> tot_nodes{0};
    int m = n * (n + 1) / 2 - 1;
    auto t0 = chrono::steady_clock::now();

    auto worker = [&]() {
        while (true) {
            size_t idx = next_idx.fetch_add(1);
            if (idx >= Ds.size()) break;
            int d = Ds[idx];
            int cur_inc = g_inc.load(memory_order_relaxed);
            if (balanced_L(m, 2 * d) >= cur_inc) {
                lock_guard<mutex> lk(g_mtx);
                printf("PROVER_B n=%2d D=%3d | CUTOFF | nodes=0 (0.00s)\n", n, d);
                fflush(stdout);
                continue;
            }
            auto td = chrono::steady_clock::now();
            IndSolver s;
            uint64_t nd = s.solve_D(n, d);
            tot_nodes.fetch_add(nd);
            double dt = chrono::duration<double>(chrono::steady_clock::now() - td).count();
            lock_guard<mutex> lk(g_mtx);
            printf("PROVER_B n=%2d D=%3d | done (inc=%4d) | nodes=%11llu (%.2fs)\n",
                   n, d, g_inc.load(memory_order_relaxed), (unsigned long long)nd, dt);
            fflush(stdout);
        }
    };
    vector<thread> ts;
    for (int t = 0; t < nthreads; t++) ts.emplace_back(worker);
    for (auto& t : ts) t.join();
    double tot_t = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("PROVER_B_DONE n=%d D=[%d..%d] final_inc=%d tot_nodes=%llu wall=%.2fs (%.2f Mnodes/s)\n",
           n, d_lo, d_hi, g_inc.load(), (unsigned long long)tot_nodes.load(), tot_t,
           tot_nodes.load() / (tot_t * 1e6 + 1e-9));
    return 0;
}
