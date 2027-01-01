// Enumerate primitive periodic doubling self-correspondences, up to rotation.
// Uses the proved digit bound (4) in QUADRATIC.md.
// c++ -O3 -std=c++17 search/periods.cpp -o periods
// ./periods 16 > periods.csv
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using Z = int64_t;
enum { D, A, F, S, W };
constexpr int limit = 24;

// A step reads a fixed input (fixed != 0), or one variable digit x.
// It emits zero, one or two constants and at most one variable expression.
// If present, the variable (a*x+b)/d is at position pos in the output.
// Every omitted position is 1, except the step W with input 2, which emits 2.
struct Rule {
    int src, dst, fixed, len, pos, a, b, d;
};
constexpr Rule steps[] = {
    {S, W, 1, 0, -1, 0, 0, 1}, {W, A, 1, 0, -1, 0, 0, 1}, {W, W, 2, 1, -1, 0, 0, 1},
    {D, F, 0, 1, 0, 2, 0, 1},  {D, S, 0, 1, 0, 2, 1, 1},  {A, F, 0, 1, 0, 2, 1, 1},
    {A, S, 0, 1, 0, 2, 2, 1},  {F, D, 0, 1, 0, 1, 0, 2},  {F, W, 0, 2, 0, 1, -1, 2},
    {W, D, 0, 2, 1, 1, -1, 2}, {W, W, 0, 3, 1, 1, -2, 2}};
constexpr int types = int(size(steps));
struct Mat {
    int a = 1, b = 0, c = 0, d = 1;
    Mat times(Mat y) const {
        return {(a * y.a + b * y.c) & 1, (a * y.b + b * y.d) & 1, (c * y.a + d * y.c) & 1,
                (c * y.b + d * y.d) & 1};
    }
};
constexpr Mat mod2[] = {{0, 0, 0, 1}, {0, 1, 0, 1}, {1, 0, 0, 0}, {1, 0, 1, 0}, {1, 1, 1, 1}};
struct Found {
    vector<int> word;
    int state, rotation;
};
struct Search {
    int n, t[limit], output[limit], base[limit], dest[limit], value[limit];
    map<vector<int>, Found> answers;
    uint64_t shapes = 0;
    explicit Search(int length) : n(length) {}
    int shift(int j, int r) const { return j + r >= n ? j + r - n : j + r; }
    bool propagate(int i, int v) {
        while (true) {
            if (v <= 0 || v >= (1 << ((n + 1) / 2 + 1)))
                return false;
            if (value[i])
                return value[i] == v;
            value[i] = v;
            auto rule = steps[t[i]];
            if (rule.fixed)
                return v == rule.fixed;
            int k = rule.a * v + rule.b;
            if (k <= 0 || k % rule.d)
                return false;
            v = k / rule.d;
            i = dest[i];
        }
    }
    void match(int rot) {
        fill(value, value + n, 0);
        for (int i = 0; i < n; ++i)
            if (base[i] >= 0)
                dest[i] = shift(base[i], rot);
        for (int k = 0; k < n; ++k)
            if (output[k] && !propagate(shift(k, rot), output[k]))
                return;
        for (int i = 0; i < n; ++i)
            if (!value[i]) {
                // The remaining dependencies are disjoint cycles, each affine.
                int j = i;
                Z a = 1, b = 0, d = 1;
                do {
                    auto rule = steps[t[j]];
                    if (rule.fixed)
                        throw runtime_error("path was not assigned");
                    a *= rule.a;
                    b = b * rule.a + d * rule.b;
                    d *= rule.d;
                    j = dest[j];
                } while (j != i);
                // A free cycle would generate infinitely many unbounded solutions
                // at this same period, impossible by the height bound.
                if (a == d || b % (d - a))
                    return;
                Z v = b / (d - a);
                if (v <= 0 || v >= Z(1) << ((n + 1) / 2 + 1))
                    return;
                if (!propagate(i, int(v)))
                    return;
            }
        Mat h, prefix;
        for (int j = 0; j < n; ++j) {
            if (j == rot)
                prefix = h;
            h = h.times({value[j] & 1, 1, 1, 0});
        }
        if (h.a != 1 || h.d != 1 || h.b || h.c)
            return;
        const int state = steps[t[0]].src;
        Mat norm = prefix.times(mod2[state]);
        if (norm.a == norm.d)
            return;
        vector<int> w(value, value + n), key = w;
        for (int i = 1; i < n; ++i) {
            vector<int> u = w;
            rotate(u.begin(), u.begin() + i, u.end());
            if (u == w)
                return;
            if (u < key)
                key = u;
        }
        answers.emplace(key, Found{w, state, rot});
    }
    void solve() {
        // Rotate only at a state boundary. Keeping one shape per orbit
        // suffices because all output rotations are tested.
        for (int j = 1; j < n; ++j)
            if (t[j] == t[0]) {
                int k = 1;
                while (k < n && t[k] == t[shift(j, k)])
                    ++k;
                if (k < n && t[shift(j, k)] < t[k])
                    return;
            }
        ++shapes;
        int k = 0;
        for (int i = 0; i < n; ++i) {
            Rule r = steps[t[i]];
            base[i] = r.fixed ? -1 : k + r.pos;
            for (int h = 0; h < r.len; ++h)
                output[k++] = (h == r.pos ? 0 : r.fixed == 2 ? 2 : 1);
        }
        if (k != n)
            throw runtime_error("length mismatch");
        for (int rot = 0; rot < n; ++rot)
            match(rot);
    }
    void extend(int i, int k, int state) {
        if (k > n || k + 3 * (n - i) < n)
            return;
        if (i == n) {
            if (k == n && state == steps[t[0]].src)
                solve();
            return;
        }
        for (int j = t[0]; j < types; ++j)
            if (steps[j].src == state) {
                t[i] = j;
                extend(i + 1, k + steps[j].len, steps[j].dst);
            }
    }
    void run() {
        for (int j = 0; j < types; ++j) {
            t[0] = j;
            extend(1, steps[j].len, steps[j].dst);
        }
        int largest = 0;
        for (const auto &entry : answers) {
            const auto &ans = entry.second;
            cout << n << ',' << "DAFSW"[ans.state] << ',' << ans.rotation << ',';
            for (int i = 0; i < n; ++i) {
                if (i)
                    cout << ' ';
                cout << ans.word[i];
                largest = max(largest, ans.word[i]);
            }
            cout << '\n';
        }
        cout.flush();
        cerr << n << ',' << shapes << ',' << answers.size() << ',' << largest << endl;
    }
};
int main(int argc, char **argv) {
    if (argc != 2)
        return 1;
    int top = stoi(argv[1]);
    if (top < 1 || top > limit)
        return 1;
    cout << "length,state,rotation,word\n";
    cerr << "length,shapes,classes,max_digit\n";
    for (int n = 1; n <= top; ++n)
        Search(n).run();
}
