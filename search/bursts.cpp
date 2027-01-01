// C++17. Continue a packed terminal graph with unrestricted doubling steps.
// Each row reports the least final digit cap retaining a branching SCC.
// c++ -O3 -std=c++17 search/bursts.cpp -o bursts
// ./bursts results/compact/scc15.42.graph 14 1000 witness
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using byte_t = uint8_t;
using U = uint32_t;
using L = uint64_t;
constexpr U NONE = numeric_limits<U>::max();
enum State : U { D, A, F, S, W };
constexpr U kernel[] = {1, 1, 2, 2, 3}, image[] = {2, 3, 1, 3, 3};
size_t limit;
static void check(bool ok, const char *message = "graph check") {
    if (!ok)
        throw runtime_error(message);
}
static U narrow(size_t n) {
    check(n < NONE, "index overflow");
    return static_cast<U>(n);
}
struct Word {
    vector<byte_t> bytes;
    U peak = 0;
    void append(U d) {
        check(d);
        peak = max(peak, d);
        while (d >= 128) {
            bytes.push_back(byte_t(d | 128));
            d >>= 7;
        }
        bytes.push_back(byte_t(d));
    }
    U read(size_t &i) const {
        U v = 0;
        for (U k = 0; k <= 28; k += 7) {
            check(i < bytes.size());
            U b = bytes[i++];
            check(k < 28 || b < 16);
            v |= (b & 127) << k;
            if (b < 128)
                return v;
        }
        throw runtime_error("digit overflow");
    }
    template <class Emit> void run(U s, Emit emit) const {
        Word out;
        out.bytes.reserve(bytes.size() + 4);
        for (size_t i = 0; i < bytes.size();) {
            U a = read(i);
            if (s <= A) {
                check(a <= (NONE - 2) / 2, "digit overflow");
                U d = 2 * a + s;
                if (i == bytes.size()) {
                    Word next = out;
                    out.append(d);
                    emit(F, move(out));
                    next.append(d + 1);
                    emit(S, move(next));
                    return;
                }
                bool one = bytes[i] == 1;
                out.append(d + U(one));
                s = one ? S : F;
            } else if (s == F) {
                if (a == 1)
                    return;
                out.append(a / 2);
                if (a & 1) {
                    out.append(1);
                    s = W;
                } else
                    s = D;
            } else if (s == S) {
                if (a != 1)
                    return;
                s = W;
            } else if (a == 1)
                s = A;
            else if (a == 2)
                out.append(2);
            else {
                out.append(1);
                out.append((a - 1) / 2);
                if (a & 1)
                    s = D;
                else {
                    out.append(1);
                    s = W;
                }
            }
        }
        emit(s, move(out));
    }
};
struct Edge {
    U to, id;
    Word word;
};
struct Vertex {
    U tag, origin;
    L code;
    vector<Edge> out;
};
struct Graph {
    vector<Vertex> v;
    size_t used = 0;
    void charge(size_t n) {
        used += n;
        check(used <= limit, "working allocation budget");
    }
    void resize(size_t n) {
        narrow(n);
        charge(n * sizeof(Vertex));
        v.resize(n);
    }
    void add(U src, U dst, U id, Word word) {
        charge(2 * sizeof(Edge) + word.bytes.capacity() + 24);
        v[src].out.push_back({dst, id, move(word)});
    }
    pair<U, U> size() const {
        size_t m = 0;
        for (auto &x : v)
            m += x.out.size();
        return {narrow(v.size()), narrow(m)};
    }
    void read(istream &in, U &cap, U &level) {
        U n, m;
        check(bool(in >> cap >> level >> n >> m) && cap <= 35 && n > 0 && m > n);
        resize(n);
        U edge = 0;
        for (U i = 0; i < n; ++i) {
            U id, tag, k;
            check(bool(in >> id >> tag >> k) && id == i && tag >= 1 && tag <= 3);
            v[i].tag = tag;
            v[i].origin = i;
            for (U j = 0; j < k; ++j) {
                U dest;
                string str;
                check(bool(in >> dest >> str) && dest < n);
                Word w;
                if (str != "-")
                    for (char c : str) {
                        U a = (c >= '0' && c <= '9') ? U(c - '0') : U(c - 'a' + 10);
                        check(a > 0 && a <= cap);
                        w.append(a);
                    }
                add(i, dest, edge++, move(w));
            }
        }
        string trailing;
        check(edge == m && !(in >> trailing));
    }
    Graph lift() const {
        Graph g;
        check(v.size() < (NONE / 5));
        g.resize(5 * v.size());
        for (U i = 0; i < v.size(); ++i)
            for (U s = D; s <= W; ++s) {
                if (v[i].tag == kernel[s])
                    continue;
                U p = i * 5 + s;
                Vertex &a = g.v[p];
                a.tag = image[s];
                a.origin = v[i].origin;
                check(v[i].code <= (numeric_limits<L>::max() - 4) / 5);
                a.code = v[i].code * 5 + s;
                for (auto &e : v[i].out)
                    e.word.run(s, [&](U t, Word w) {
                        if (v[e.to].tag != kernel[t]) {
                            g.add(p, 5 * e.to + t, e.id, move(w));
                            check(g.used + used <= limit, "live label budget");
                        }
                    });
            }
        return g;
    }
    // Iterative Tarjan. For each component count internal multiedges
    // without deduplicating parallel arcs. Retain only e > v.
    struct Part {
        vector<U> id;
        U n = 0, m = 0;
    };
    Part parts(U cap) const {
        U n = narrow(v.size()), clock = 0;
        Part result;
        result.id.assign(n, NONE);
        vector<U> rank(n), low(n), open;
        vector<pair<U, U>> frames;
        vector<byte_t> active(n);
        auto push = [&](U x) {
            open.push_back(x);
            rank[x] = low[x] = ++clock;
            active[x] = 1;
            frames.emplace_back(x, 0);
        };
        for (U i = 0; i < n; ++i) {
            if (rank[i])
                continue;
            push(i);
            while (!frames.empty()) {
                U x = frames.back().first;
                U &pos = frames.back().second;
                auto &row = v[x].out;
                if (pos < row.size()) {
                    auto &e = row[pos++];
                    if (e.word.peak > cap)
                        continue;
                    U y = e.to;
                    if (!rank[y])
                        push(y);
                    else if (active[y])
                        low[x] = min(low[x], rank[y]);
                    continue;
                }
                frames.pop_back();
                if (!frames.empty()) {
                    U y = frames.back().first;
                    low[y] = min(low[y], low[x]);
                }
                if (low[x] != rank[x])
                    continue;
                size_t start = open.size();
                do {
                    check(start > 0);
                    U y = open[--start];
                    result.id[y] = x;
                    active[y] = 0;
                } while (open[start] != x);
                size_t internal = 0;
                for (size_t j = start; j < open.size(); ++j)
                    for (auto &e : v[open[j]].out)
                        if (e.word.peak <= cap && result.id[e.to] == x)
                            ++internal;
                size_t count = open.size() - start;
                if (internal <= count) {
                    for (size_t j = start; j < open.size(); ++j)
                        result.id[open[j]] = NONE;
                } else {
                    result.n = narrow(result.n + count);
                    result.m = narrow(result.m + internal);
                }
                open.resize(start);
            }
        }
        check(open.empty());
        return result;
    }
    void keep() {
        auto p = parts(NONE);
        vector<U> index(v.size(), NONE);
        U k = 0;
        for (U i = 0; i < v.size(); ++i)
            if (p.id[i] != NONE)
                index[i] = k++;
        size_t bytes = 0;
        for (U i = 0; i < v.size(); ++i)
            if (index[i] != NONE) {
                auto &row = v[i].out;
                row.erase(
                    remove_if(row.begin(), row.end(), [&](auto &e) { return p.id[i] != p.id[e.to]; }),
                    row.end());
                bytes += row.capacity() * sizeof(Edge);
                for (auto &e : row) {
                    e.to = index[e.to];
                    bytes += e.word.bytes.capacity() + 24;
                }
                if (index[i] != i)
                    v[index[i]] = move(v[i]);
            }
        v.resize(k);
        v.shrink_to_fit();
        used = bytes + v.capacity() * sizeof(Vertex);
        check(size() == make_pair(p.n, p.m));
        check(p.n != 0, "unrestricted graph empty");
    }
    void save(const string &name, U cap, const Part &p) const {
        ofstream o(name);
        check(bool(o), "witness file");
        o << cap << ' ' << p.n << ' ' << p.m << '\n';
        for (U i = 0; i < v.size(); ++i)
            if (p.id[i] != NONE) {
                o << i << ' ' << v[i].origin << ' ' << v[i].code;
                for (auto &e : v[i].out)
                    if (e.word.peak <= cap && p.id[i] == p.id[e.to])
                        o << ' ' << e.to << ' ' << e.id;
                o << '\n';
            }
        o.close();
        check(bool(o));
    }
};
int main(int argc, char **argv) try {
    check(argc == 4 || argc == 5, "usage: bursts graph levels MB [prefix]");
    limit = stoull(argv[3]) * 1000000;
    U depth = U(stoul(argv[2]));
    check(1 <= depth && depth <= 26);
    ifstream in(argv[1]);
    Graph g;
    U cap, start;
    g.read(in, cap, start);
    cout << "cap,left,offset,vertices,edges,threshold,at_v,at_e,bytes\n";
    for (U k = 1; k <= depth; ++k) {
        g = g.lift();
        g.keep();
        auto sz = g.size();
        U lo = 0, hi = 1;
        // Establish a passing upper bound from actual arcs.
        for (auto &x : g.v)
            for (auto &e : x.out)
                hi = max(hi, e.word.peak);
        while (hi > lo + 1) {
            U mid = lo + (hi - lo) / 2;
            if (g.parts(mid).n)
                hi = mid;
            else
                lo = mid;
        }
        auto p = g.parts(hi);
        check(p.n && hi >= 1 && !g.parts(hi - 1).n);
        if (argc == 5)
            g.save(string(argv[4]) + to_string(k) + ".sub", hi, p);
        cout << cap << ',' << start + 1 << ',' << k << ',' << sz.first << ',' << sz.second << ',' << hi
             << ',' << p.n << ',' << p.m << ',' << g.used << endl;
    }
    return 0;
} catch (const exception &e) {
    cerr << e.what() << '\n';
    return 2;
}
