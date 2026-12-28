// Second program for a first player of degree at most two (C++17).
//
//   quadratic2 n T     searches all strategies for n = 2, 3 or 4 rounds in which
//                      f has degree at most two and at least T pairs are won.
//   quadratic2 n T k   the same for the masks in orbit number k only.
//
// Shares no code with quadratic.cpp and combines the blocks differently. It fixes
// the low answer bits of f completely, optimises the 2^(n-1) by 2^n halves of
// the grid with the same top bit of y, and then combines the two halves.
// A strategy wins (x,y), z = x^y, if f(x) ^ g(y) ^ h(z) == (y|z).
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <mutex>
#include <thread>
#include <vector>
using std::array; using std::vector;

static void need(bool ok) { if (!ok) { std::puts("CHECK FAILED"); std::exit(1); } }

template <int n> struct Search {
    static constexpr int N = 1 << n, D = N / 2, m = n - 1;
    using Mask = array<std::uint16_t, N>;     // bit y of entry z: top bit correct
    using Low = array<int, D>;                // a table of low answers
    struct Bits { int f, g, h; };             // the three tables of top bits
    int T;
    std::map<Mask, Bits> masks;

    // Degree at most two without affine part: one coefficient per pair i<j.
    static int quadratic(int inputs, int width, int code, int x) {
        int v = 0, k = 0;
        for (int i = 0; i < inputs; i++) for (int j = i + 1; j < inputs; j++, k++)
            if ((x >> i & 1) && (x >> j & 1)) v ^= (code >> (width * k)) & ((1 << width) - 1);
        return v;
    }

    // Step 1. All masks with at least N*N/2 + E correct top bits.
    int E = 0;
    void choose(int z, int excess, const int *gain, Mask &s, Bits t) {
        if (excess < E) return;
        if (z == N) { masks.emplace(s, t); return; }
        choose(z + 1, excess, gain, s, t);
        s[z] ^= (1 << N) - 1; t.h ^= 1 << z;
        choose(z + 1, excess - 2 * gain[z], gain, s, t);
        s[z] ^= (1 << N) - 1;
    }
    void step1() {
        // Sum over nonzero t of (K_t - N*N/2) is (N/2)(W-N), and K_t is even.
        while (E * (N - 1) < D * (T - N)) E += 2;
        for (int q = 0; q < 1 << (n * (n - 1) / 2); q++) {
            Bits t{0, 0, 0};
            for (int x = 0; x < N; x++) t.f |= quadratic(n, 1, q, x) << x;
            for (t.g = 0; t.g < 1 << N; t.g += 2) {          // g(0) = 0
                Mask s; int gain[N], excess = 0; t.h = 0;
                for (int z = 0; z < N; z++) {
                    int ones = 0;                            // y that want h(z) = 1
                    for (int y = 0; y < N; y++)
                        ones |= ((t.f >> (y ^ z) ^ t.g >> y ^ (y | z) >> (n - 1)) & 1) << y;
                    int c = __builtin_popcount(ones);
                    if (2 * c >= N) t.h |= 1 << z, s[z] = ones;
                    else s[z] = ones ^ ((1 << N) - 1);
                    gain[z] = std::abs(c - D);
                    excess += gain[z];
                }
                choose(0, excess, gain, s, t);
            }
        }
    }

    // Step 2. Orbits under x_i -> x_i + x_j (i not the top bit) in all inputs,
    // translations of y and z, and exchange of y and z.
    struct Orbit { Mask s; Bits t; int size; };
    vector<Orbit> orbits;
    void step2() {
        while (!masks.empty()) {
            auto first = *masks.begin();
            masks.erase(masks.begin());
            vector<Mask> q{first.first};
            for (size_t k = 0; k < q.size(); k++) {
                auto image = [&](auto move) {
                    Mask r{};
                    for (int z = 0; z < N; z++) for (int y = 0; y < N; y++) if (q[k][z] >> y & 1) {
                        int Y = y, Z = z;
                        move(Y, Z);
                        r[Z] |= 1 << Y;
                    }
                    if (masks.erase(r)) q.push_back(r);
                };
                for (int i = 0; i < n - 1; i++) for (int j = 0; j < n; j++) if (i != j)
                    image([&](int &y, int &z) { y ^= (y >> j & 1) << i; z ^= (z >> j & 1) << i; });
                for (int i = 0; i < n; i++) {
                    image([&](int &y, int &) { y ^= 1 << i; });
                    image([&](int &, int &z) { z ^= 1 << i; });
                }
                image([](int &y, int &z) { std::swap(y, z); });
            }
            orbits.push_back({first.first, first.second, int(q.size())});
        }
    }

    // Step 3. One orbit and one homogeneous quadratic Q for the low bits of f.
    // Low bits: f = Q for top bit 0 and Q + L with L linear for top bit 1.
    static constexpr int quads = 1 << (m * m * (m - 1) / 2), linears = 1 << (m * m);
    struct Cell { int z, want; };             // h(z) ^ g(y) must equal want
    struct Half {                             // all cells with one top bit of y
        vector<Cell> cell[D];                 // by low bits of y
        int rest[D + 1][2];                   // cells left, by top bit of z
    };
    struct Result { int best = 0; long rows = 0; Low F0{}, F1{}, G[2]{}; };

    // Best score of the block with top bits (j,k) for y and z, on its own.
    struct Block {
        vector<Cell> cell[D]; int rest[D + 1], hist[D][D] = {}, best = 0;
        void go(int y, int score) {
            if (score + rest[y] <= best) return;
            if (y == D) { best = score; return; }
            for (int v = 0; v < (y ? D : 1); v++) {
                int s = 0;
                for (auto c : cell[y]) s += add(hist[c.z], c.want ^ v);
                go(y + 1, score + s);
                for (auto c : cell[y]) hist[c.z][c.want ^ v]--;
            }
        }
    };
    // Adds one vote and says whether the largest number of votes went up.
    template <class A> static int add(A &h, int v) {
        int top = 0;
        for (int i = 0; i < D; i++) top = std::max<int>(top, h[i]);
        return ++h[v] > top;
    }
    static int blockBest(const Mask &s, int j, int k, const Low &F) {
        Block b;
        for (int y = 0; y < D; y++) for (int z = 0; z < D; z++)
            if (s[z + D * k] >> (y + D * j) & 1) b.cell[y].push_back({z, F[y ^ z] ^ (y | z)});
        b.rest[D] = 0;
        for (int y = D; y--;) b.rest[y] = b.rest[y + 1] + b.cell[y].size();
        b.go(0, 0);
        return b.best;
    }

    struct Rows {
        int T, first, cap[2][2];              // cap[j][k]: best score of block (j,k)
        Half half[2];
        int own[2][N][D] = {}, both[N][D] = {};
        Low G[2]{};
        Result *out; const Low *F0, *F1;
        int firstScore = 0;
        // Choose g on the first half, then on the second. s: own score by top
        // bit of z. joint: score of all chosen cells with a common h.
        void go(int stage, int y, int s0, int s1, int joint) {
            int j = stage ? 1 - first : first;
            const Half &H = half[j];
            int bound = std::min(s0 + H.rest[y][0], cap[j][0]) + std::min(s1 + H.rest[y][1], cap[j][1]);
            int other = stage ? firstScore : cap[1 - j][0] + cap[1 - j][1];
            if (bound + other < T) return;
            if (stage && joint + H.rest[y][0] + H.rest[y][1] < T) return;
            if (y == D) {
                if (!stage) {
                    out->rows++;
                    firstScore = s0 + s1;
                    go(1, 0, 0, 0, joint);
                } else if (joint > out->best) {
                    out->best = joint; out->F0 = *F0; out->F1 = *F1;
                    out->G[0] = G[0]; out->G[1] = G[1];
                }
                return;
            }
            for (int v = 0; v < (stage || y ? D : 1); v++) {
                int a[2] = {}, b = 0;
                for (auto c : H.cell[y]) {
                    a[c.z >= D] += add(own[stage][c.z], c.want ^ v);
                    b += add(both[c.z], c.want ^ v);
                }
                G[j][y] = v;
                go(stage, y + 1, s0 + a[0], s1 + a[1], joint + b);
                for (auto c : H.cell[y]) { own[stage][c.z][c.want ^ v]--; both[c.z][c.want ^ v]--; }
            }
        }
    };

    static Result solve(const Mask &s, int code, int T, int &sum) {
        Result out;
        Low Q;
        for (int x = 0; x < D; x++) Q[x] = quadratic(m, m, code, x);
        Rows r;
        r.T = T; r.out = &out; sum = 0;
        for (int j = 0; j < 2; j++) for (int k = 0; k < 2; k++) sum += r.cap[j][k] = blockBest(s, j, k, Q);
        if (sum < T) return out;
        // Any L is an affine correction for a single block, so the caps hold for all L.
        r.first = r.cap[1][0] + r.cap[1][1] > r.cap[0][0] + r.cap[0][1];
        for (int l = 0; l < linears; l++) {
            Low P = Q;
            for (int x = 0; x < D; x++) for (int i = 0; i < m; i++) if (x >> i & 1) P[x] ^= (l >> (m * i)) & (D - 1);
            r.F0 = &Q; r.F1 = &P;
            for (int j = 0; j < 2; j++) {
                Half &H = r.half[j];
                H.rest[D][0] = H.rest[D][1] = 0;
                for (int y = D; y--;) {
                    H.cell[y].clear();
                    H.rest[y][0] = H.rest[y + 1][0]; H.rest[y][1] = H.rest[y + 1][1];
                    for (int z = 0; z < N; z++) if (s[z] >> (y + D * j) & 1) {
                        int k = z >= D, low = z & (D - 1);
                        H.cell[y].push_back({z, (j ^ k ? P : Q)[y ^ low] ^ (y | low)});
                        H.rest[y][k]++;
                    }
                }
            }
            r.go(0, 0, 0, 0, 0);
        }
        return out;
    }

    // Rebuild the strategy and count its wins in the original game.
    static void direct(const Orbit &o, const Result &r) {
        array<int, N> f, g, h;
        for (int x = 0; x < N; x++) f[x] = (x < D ? r.F0 : r.F1)[x & (D - 1)] | (o.t.f >> x & 1) * D;
        for (int y = 0; y < N; y++) g[y] = r.G[y >= D][y & (D - 1)] | (o.t.g >> y & 1) * D;
        int wins = 0;
        for (int z = 0; z < N; z++) {
            int votes[N] = {}, top = 0;
            for (int y = 0; y < N; y++) votes[f[y ^ z] ^ g[y] ^ (y | z)]++;
            for (int v = 0; v < D; v++) if (int w = v | (o.t.h >> z & 1) * D; votes[w] >= top) top = votes[w], h[z] = w;
        }
        for (int x = 0; x < N; x++) for (int y = 0; y < N; y++) wins += (f[x] ^ g[y] ^ h[x ^ y]) == (x | y);
        for (int a = 0; a < N; a++) if (__builtin_popcount(a) > 2) {
            int c = 0;
            for (int b = 0; b < N; b++) if ((a & b) == b) c ^= f[b];
            need(c == 0);                      // no monomial of degree three or more
        }
        need(wins == r.best);
        std::printf("  a strategy with %d wins, deg f <= 2:", wins);
        for (auto *t : {&f, &g, &h}) { std::printf(" "); for (int v : *t) std::printf("%x", v); }
        std::puts("");
    }

    int run(int target, int only) {
        T = target;
        step1();
        std::printf("rounds %d, target %d: %zu masks with at least %d of %d correct top bits\n", n, T, masks.size(), N * D + E, N * N);
        step2();
        std::printf("%zu orbits\n", orbits.size());
        if (only) {
            need(0 < only && only <= int(orbits.size()));
            orbits = {orbits[only - 1]};
            std::printf("only orbit %d\n", only);
        }
        std::fflush(stdout);
        int jobs = orbits.size() * quads, top = 0;
        vector<Result> res(jobs); vector<int> sum(jobs);
        std::atomic<int> next{0};
        auto work = [&] { for (int i; (i = next++) < jobs;) res[i] = solve(orbits[i / quads].s, i % quads, T, sum[i]); };
        vector<std::thread> pool;
        for (int i = 0; i < 4; i++) pool.emplace_back(work);
        for (auto &t : pool) t.join();
        for (size_t o = 0; o < orbits.size(); o++) {
            int left = 0, bound = 0, best = 0, arg = 0; long rows = 0;
            for (int c = 0; c < quads; c++) {
                int i = o * quads + c;
                bound = std::max(bound, sum[i]); left += sum[i] >= T; rows += res[i].rows;
                if (res[i].best > best) best = res[i].best, arg = i;
            }
            if (bound < T) continue;
            std::printf("orbit %zu of size %d: block sum at most %d, %d quadratics left, %ld first halves, best %d\n",
                        only ? size_t(only) : o + 1, orbits[o].size, bound, left, rows, best);
            if (best > top) direct(orbits[o], res[arg]);
            top = std::max(top, best);
        }
        if (top) std::printf("maximum %d\n", top);
        else std::printf("no strategy with deg f <= 2 wins %d pairs%s\n", T, only ? " in this orbit" : "");
        return top;
    }
};

int main(int argc, char **argv) {
    need(argc == 3 || argc == 4);
    int n = std::atoi(argv[1]), T = std::atoi(argv[2]), only = argc == 4 ? std::atoi(argv[3]) : 0;
    if (n == 2) Search<2>().run(T, only);
    else if (n == 3) Search<3>().run(T, only);
    else if (n == 4) Search<4>().run(T, only);
    else need(false);
}
