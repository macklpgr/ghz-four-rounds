// The parallel GHZ game with one, two and three rounds by brute force (C++17).
// A strategy wins (x,y) if f(x) ^ g(y) ^ h(x^y) == (x|y).
//
// One and two rounds: every triple of tables is tried.
// Three rounds: subtracting an affine correction makes f vanish at 0,1,2,4 and
// g at 0. All 8^4 such f and all 8^7 such g are tried, with no other symmetry
// and no pruning. The best h is chosen separately at each input.
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <mutex>
#include <thread>
#include <vector>

static void need(bool ok) { if (!ok) { std::puts("CHECK FAILED"); std::exit(1); } }

template <int n> void everything() {
    constexpr int N = 1 << n;
    constexpr int tables = n == 1 ? 4 : 256;   // N^N
    int best = 0; long count = 0;
    auto at = [](int t, int x) { return (t >> (n * x)) & (N - 1); };
    for (int f = 0; f < tables; f++) for (int g = 0; g < tables; g++) for (int h = 0; h < tables; h++) {
        int w = 0;
        for (int x = 0; x < N; x++) for (int y = 0; y < N; y++)
            w += (at(f, x) ^ at(g, y) ^ at(h, x ^ y)) == (x | y);
        if (w > best) best = w, count = 0;
        count += w == best;
    }
    std::printf("rounds %d: maximum %d of %d, attained by %ld triples\n", n, best, N * N, count);
    need(best == (n == 1 ? 3 : 10));
}

// The seven free values of g, or of a row of required answers, in 21 bits.
static std::uint8_t most[1 << 21], ties[1 << 21];

int main() {
    everything<1>();
    everything<2>();
    for (int w = 0; w < 1 << 21; w++) {
        int c[8] = {1};
        for (int j = 0; j < 7; j++) c[(w >> (3 * j)) & 7]++;
        most[w] = *std::max_element(c, c + 8);
        ties[w] = std::count(c, c + 8, most[w]);
    }
    // Index 0: f cubic, g cubic. 1: f of degree at most two, g cubic. 2: the
    // other way round. 3: both of degree at most two.
    int best[4] = {}; std::uint64_t number[4] = {};
    std::atomic<int> next{0}; std::mutex lock;
    auto work = [&] {
        int b[4] = {}; std::uint64_t c[4] = {};
        for (int code; (code = next++) < 4096;) {
            int f[8] = {};
            f[3] = code & 7; f[5] = code >> 3 & 7; f[6] = code >> 6 & 7; f[7] = code >> 9;
            int row[8];
            for (int z = 0; z < 8; z++) {
                auto required = [&](int y) { return f[z ^ y] ^ ((z ^ y) | y); };
                row[z] = 0;
                for (int y = 1; y < 8; y++) row[z] |= (required(y) ^ required(0)) << (3 * (y - 1));
            }
            // The coefficient of x1x2x3 is the XOR of all eight values.
            int low = (f[3] ^ f[5] ^ f[6] ^ f[7]) == 0;
            for (int g = 0; g < 1 << 21; g++) {
                int w = 0;
                for (int r : row) w += most[g ^ r];
                if (w < 30) continue;
                int e = g ^ (g >> 9) ^ (g >> 18);   // folds the seven values of g
                int k = low + 2 * (((e ^ (e >> 3) ^ (e >> 6)) & 7) == 0);
                std::uint64_t t = 1;
                for (int r : row) t *= ties[g ^ r];
                if (w > b[k]) b[k] = w, c[k] = 0;
                if (w == b[k]) c[k] += t;
            }
        }
        std::lock_guard<std::mutex> hold(lock);
        for (int k = 0; k < 4; k++) {
            if (b[k] > best[k]) best[k] = b[k], number[k] = 0;
            if (b[k] == best[k]) number[k] += c[k];
        }
    };
    std::vector<std::thread> pool;
    for (int i = 0; i < 4; i++) pool.emplace_back(work);
    for (auto &t : pool) t.join();
    const char *name[4] = {"f and g cubic", "deg f <= 2, g cubic", "f cubic, deg g <= 2", "deg f <= 2, deg g <= 2"};
    std::uint64_t all = 0;
    for (int k = 0; k < 4; k++) {
        std::printf("rounds 3, %s: maximum %d, attained by %llu normalised triples\n", name[k], best[k], (unsigned long long)number[k]);
        if (best[k] == 31) all += number[k];
    }
    std::printf("rounds 3: maximum 31 of 64, attained by %llu * 2^15 = %llu triples\n", (unsigned long long)all, (unsigned long long)all << 15);
    need(best[0] == 31 && best[1] == 31 && best[2] == 31 && best[3] == 30);
}
