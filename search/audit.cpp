// Second calculation for the tail bound, C++17. No dependencies.
// For 2 use five states instead of six. For a different prime read the list
// of matrices only. Derive all single-digit edges from integral factorization.
// Delete dead vertices on the implicit product graph.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using namespace std;
using U = uint32_t;
using B = uint16_t;
constexpr U none = numeric_limits<U>::max();
static void insist(bool b) {
    if (!b)
        throw runtime_error("invalid graph or exhausted index space");
}
static U as_index(size_t i) {
    insist(i < none);
    return U(i);
}

struct Matrix {
    int a, b, c, d;
    Matrix operator*(Matrix n) const {
        return {a * n.a + b * n.c, a * n.b + b * n.d, c * n.a + d * n.c, c * n.b + d * n.d};
    }
    int det() const { return a * d - b * c; }
    bool operator==(Matrix y) const { return a == y.a && b == y.b && c == y.c && d == y.d; }
};
const Matrix Id{1, 0, 0, 1};
vector<Matrix> state = {{2, 0, 0, 1}, {2, 1, 0, 1}, {1, 0, 0, 2}, {1, 0, -1, 2}, {1, 1, 1, -1}};
static int prime = 2;
static U width = 5;
static Matrix H(int a) { return {a, 1, 1, 0}; }
static bool compatible(int first, int second) {
    if (first == int(width))
        return true;
    Matrix k = state[second] * state[first];
    return k.a % prime || k.b % prime || k.c % prime || k.d % prime;
}

// Check whether M H(a) N^{-1} factors as a word of H(b), 1 <= b <= cap.
// The minimum ratio over columns with positive second entry determines
// the first partial quotient. The identity encodes an empty word.
static bool emission(Matrix M, int a, Matrix N, int cap, string &out) {
    Matrix r = M * H(a) * Matrix{N.d, -N.b, -N.c, N.a};
    int d = N.det();
    if (r.a % d || r.b % d || r.c % d || r.d % d)
        return false;
    r = Matrix{r.a / d, r.b / d, r.c / d, r.d / d};
    Matrix prod = Id;
    while (!(r == Id)) {
        if (min(r.c, r.d) < 0 || r.a < r.c || r.b < r.d)
            return false;
        int q = min(r.c ? r.a / r.c : cap + 1, r.d ? r.b / r.d : cap + 1);
        if (q <= 0 || q > cap)
            return false;
        prod = prod * H(q);
        out.push_back(char(q));
        r = {r.c, r.d, r.a - q * r.c, r.b - q * r.d};
    }
    insist(prod * N == M * H(a));
    return true;
}

struct Rule {
    B from, to;
    U output;
};
struct Arc {
    U vertex, label;
};
struct Graph {
    vector<B> tag;
    vector<U> start;
    vector<Arc> edge;
    vector<string> word;
};
struct Degree {
    U in = 0, out = 0;
};
using Moves = vector<vector<vector<pair<int, string>>>>;
static Moves factor(int c) {
    Moves trans(c + 1, vector<vector<pair<int, string>>>(width));
    for (int a = 1; a <= c; ++a)
        for (U s = 0; s < width; ++s) {
            vector<pair<int, string>> choices;
            for (U t = 0; t < width; ++t) {
                string w;
                if (emission(state[s], a, state[t], c, w))
                    choices.emplace_back(t, w);
            }
            // A shorter word that is a prefix of a longer one is valid
            // on its entire domain. Keep just the shortest alternatives.
            for (const auto &r : choices) {
                bool duplicate = false;
                for (const auto &u : choices)
                    if (u.second.size() < r.second.size() &&
                        equal(u.second.begin(), u.second.end(), r.second.begin()))
                        duplicate = true;
                if (!duplicate)
                    trans[a][s].push_back(r);
            }
        }
    return trans;
}
struct Transitions {
    vector<vector<Rule>> rules;
    vector<vector<U>> offsets;
    vector<vector<Rule>> rev;
    vector<vector<U>> rev_offsets;
    vector<string> dictionary;
    explicit Transitions(const Graph &g, const Moves &trans) {
        unordered_map<string, U> ids;
        for (auto &w : g.word) {
            rules.emplace_back();
            for (B k = 0; k < width; ++k) {
                vector<pair<int, string>> paths = {{k, ""}};
                for (unsigned char a : w) {
                    vector<pair<int, string>> next;
                    for (auto &path : paths)
                        for (auto &u : trans.at(a)[path.first])
                            next.emplace_back(u.first, path.second + u.second);
                    paths.swap(next);
                }
                for (auto &path : paths) {
                    auto r = ids.emplace(path.second, as_index(dictionary.size()));
                    if (r.second)
                        dictionary.push_back(path.second);
                    rules.back().push_back({k, B(path.first), r.first->second});
                }
            }
            if (width > 12) {
                rev.push_back(rules.back());
                sort(rev.back().begin(), rev.back().end(), [](Rule x, Rule y) { return x.to < y.to; });
                offsets.emplace_back(width + 1, 0);
                rev_offsets.emplace_back(width + 1, 0);
                for (auto r : rules.back()) {
                    ++offsets.back()[r.from + 1];
                    ++rev_offsets.back()[r.to + 1];
                }
                for (U j = 0; j < width; ++j) {
                    offsets.back()[j + 1] += offsets.back()[j];
                    rev_offsets.back()[j + 1] += rev_offsets.back()[j];
                }
            }
        }
    }
};

struct Lift {
    const Graph &base;
    const Transitions &table;
    vector<U> incoming;
    vector<Arc> back;
    vector<Degree> deg;
    vector<U> waiting;
    vector<vector<unsigned char>> allow;
    // The full simultaneous product has one copy of each vertex per state.
    // Its edges are regenerated from the preceding level in either direction.
    template <class F> void visit(U src, Arc arc, F f, U q = none, bool inbound = false) const {
        bool restricted = width > 12 && q != none;
        auto &row = (restricted && inbound ? table.rev : table.rules)[arc.label];
        U l = 0, h = as_index(row.size());
        if (restricted) {
            auto &index = (inbound ? table.rev_offsets : table.offsets)[arc.label];
            l = index[q % width];
            h = index[q % width + 1];
        }
        for (U i = l; i < h; ++i) {
            Rule rule = row[i];
            if (allow[base.tag[src]][rule.from] && allow[base.tag[arc.vertex]][rule.to])
                f(src * width + rule.from, arc.vertex * width + rule.to, rule.output);
        }
    }
    Lift(const Graph &g, const Transitions &t) : base(g), table(t) {
        U n = as_index(g.tag.size());
        insist(n < none / width);
        allow.assign(width + 1, vector<unsigned char>(width));
        for (U s = 0; s <= width; ++s)
            for (U j = 0; j < width; ++j)
                allow[s][j] = compatible(s, j);
        incoming.resize(n + 1);
        for (auto e : g.edge)
            ++incoming[e.vertex];
        U sum = 0;
        for (U &k : incoming) {
            sum += k;
            k = sum;
        }
        back.resize(g.edge.size());
        deg.resize(width * n);
        for (U v = 0; v < n; ++v)
            for (U i = g.start[v]; i < g.start[v + 1]; ++i) {
                auto e = g.edge[i];
                back[--incoming[e.vertex]] = {v, e.label};
                visit(v, e, [&](U from, U to, U) {
                    insist(++deg[from].out != none);
                    insist(++deg[to].in != none);
                });
            }
        for (U u = 0; u < width * n; ++u)
            if (!deg[u].in || !deg[u].out)
                waiting.push_back(u);
    }
    // A vertex is queued once, when either count first vanishes. Each
    // remaining vertex counts edges to vertices not yet processed.
    void peel() {
        while (!waiting.empty()) {
            U q = waiting.back();
            waiting.pop_back();
            U v = q / width;
            if (deg[q].out)
                for (U i = base.start[v]; i < base.start[v + 1]; ++i) {
                    visit(
                        v, base.edge[i],
                        [&](U from, U to, U) {
                            if (from == q && deg[to].in && deg[to].out && --deg[to].in == 0)
                                waiting.push_back(to);
                        },
                        q);
                }
            if (deg[q].in)
                for (U i = incoming[v]; i < incoming[v + 1]; ++i) {
                    visit(
                        back[i].vertex, {v, back[i].label},
                        [&](U from, U to, U) {
                            if (to == q && deg[from].in && deg[from].out && --deg[from].out == 0)
                                waiting.push_back(from);
                        },
                        q, true);
                }
        }
        vector<U>().swap(incoming);
        vector<Arc>().swap(back);
        vector<U>().swap(waiting);
    }
    Graph rebuild() {
        Graph h;
        size_t m = 0;
        for (U q = 0; q < deg.size(); ++q) {
            auto &d = deg[q];
            if (!d.in || !d.out) {
                d.in = none;
                continue;
            }
            d.in = as_index(h.tag.size()); // repurpose as new index
            h.tag.push_back(B(q % width));
            h.start.push_back(as_index(m));
            m += d.out;
        }
        h.start.push_back(as_index(m));
        h.edge.resize(m);
        vector<U> map(table.dictionary.size(), none);
        vector<U> used(width);
        for (U v = 0; v < base.tag.size(); ++v) {
            fill(used.begin(), used.end(), 0);
            for (U i = base.start[v]; i < base.start[v + 1]; ++i) {
                visit(v, base.edge[i], [&](U from, U to, U label) {
                    U s = deg[from].in, t = deg[to].in;
                    if (s == none || t == none)
                        return;
                    if (map[label] == none) {
                        map[label] = as_index(h.word.size());
                        h.word.push_back(table.dictionary[label]);
                    }
                    U j = h.start[s] + used[from % width]++;
                    insist(j < h.start[s + 1]);
                    h.edge[j] = {t, map[label]};
                });
            }
            for (U i = 0; i < width; ++i)
                if (deg[width * v + i].in != none)
                    insist(used[i] == deg[width * v + i].out);
        }
        return h;
    }
};
static void run(int c) {
    insist(c >= 1 && c <= 100);
    Graph g;
    g.tag = {B(width)};
    const auto transitions = factor(c);
    g.start = {0, U(c)};
    for (int d = 1; d <= c; ++d) {
        g.word.emplace_back(1, char(d));
        g.edge.push_back({0, U(d - 1)});
    }
    auto t0 = chrono::steady_clock::now();
    for (int n = 1; n <= 150; ++n) {
        insist(g.tag.size() < 440000000 / width);
        Transitions r(g, transitions);
        Lift l(g, r);
        l.peel();
        g = l.rebuild();
        cout << c << ',' << n << ',' << g.tag.size() << ',' << g.edge.size() << ',' << g.word.size()
             << endl;
        if (g.edge.size() == g.tag.size()) {
            vector<bool> seen(g.tag.size());
            for (U i = 0; i < g.tag.size(); ++i) {
                insist(g.start[i] == i && g.start[i + 1] == i + 1);
                U v = g.edge[i].vertex;
                insist(v < g.tag.size() && !seen[v]);
                seen[v] = true;
            }
            cerr << "cap " << c << " stopped at " << n << " with " << g.tag.size() << " states in "
                 << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << " seconds\n";
            return;
        }
    }
    throw runtime_error("inconclusive");
}
int main(int argc, char **argv) {
    if (argc != 3)
        return 1;
    cout << "C,level,vertices,edges,words" << endl;
    if (string(argv[1]) == "--table") {
        ifstream input(argv[2]);
        int c, unused;
        input >> prime >> c >> width >> unused;
        insist(input.good() && prime >= 2 && prime <= 127 && width > 0 && width < 10000);
        for (int i = 2; i < prime; ++i)
            insist(prime % i != 0);
        state.resize(width);
        for (Matrix &m : state) {
            input >> m.a >> m.b >> m.c >> m.d;
            for (int x : {m.a, m.b, m.c, m.d})
                insist(input.good() && x >= -127 && x <= 127);
            insist(m.det() == prime || m.det() == -prime);
        }
        insist(state.front() == Matrix{prime, 0, 0, 1});
        run(c);
        return 0;
    }
    int a = stoi(argv[1]), b = stoi(argv[2]);
    insist(a <= b);
    for (int i = a; i <= b; ++i)
        run(i);
}
