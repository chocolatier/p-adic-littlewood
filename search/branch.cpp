// SCC computation for the binary tail problem, C++17. Expand one level of
// the five-state transducer implicitly. After the SCC test compress paths
// with forced continuation. Each edge still has its own identity.
// Example: c++ -O3 -std=c++17 search/branch.cpp -o branch
//          ./branch 1 14
// With -DMARK_HITS, require an actual recurring digit above the
// threshold at the unrestricted position. See FREQUENCY.md.
#ifdef MARK_HITS
#define TWO_HITS
#endif
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using U = uint32_t;
using L = uint64_t;
using B = uint8_t;
constexpr U NA = numeric_limits<U>::max(), DEAD = NA - 1, CLOSED = U(1) << 31;
static void require(bool valid) {
    if (!valid)
        throw runtime_error("invalid graph or exhausted index space");
}
static U index32(size_t n) {
    require(n < CLOSED - 2);
    return U(n);
}

enum State : B { D = 0, A = 1, F = 2, S = 3, W = 4 };
constexpr B image[5] = {2, 3, 1, 3, 3}; // (x,y)^T mod 2 encoded by x+2y
constexpr B kernel[5] = {1, 1, 2, 2, 3};
// In a profile, a single unconstrained doubling can produce a digit up to
// 2*C+2. The first digit is in the least significant field.
#ifdef WIDE_HITS
constexpr U BITS = 6;
#elif defined(TWO_HITS)
constexpr U BITS = 5;
#else
constexpr U BITS = 4;
#endif
constexpr U MASK = (1u << BITS) - 1;
// H(word) on a nonzero column over F_2.
static B act(L word, B v) {
    if (!word)
        return v;
    B w = act(word >> BITS, v);
    return B(((word & 1) & w) ^ (w >> 1) ^ ((w & 1) << 1));
}
struct Step {
    L word = 0;
    B state = 0, len = 0;
#ifdef MARK_HITS
    bool hit = false;
#endif
};
static int cap = 0;
#ifdef MARK_HITS
static int threshold = 0;
static bool need_hit = false;
#endif
// Read up to five digits. Only a final move out of D or A can have two
// choices. An internal move must respect the following input digit.
static bool move5(U in, B s, bool second, Step &out) {
#ifdef MARK_HITS
    bool hit = (in & CLOSED) != 0;
    in &= ~CLOSED;
#endif
    L word = 0;
    U bits = 0;
    bool valid = true;
    auto emit = [&](U a) {
#ifdef MARK_HITS
        hit |= a > U(threshold);
#endif
#ifdef TWO_HITS
        if (a > U(cap))
            valid = false;
#endif
        word |= L(a) << bits;
        bits += BITS;
    };
    while (in) {
        U a = in & MASK;
        in >>= BITS;
        if (s == D || s == A) {
            bool small = in ? (in & MASK) == 1 : second;
            U digit = 2 * a + s + small;
            if (digit > U(cap))
                return false;
            emit(digit);
            s = small ? S : F;
            if (!in)
                second = false;
        } else if (s == F) {
            if (a == 1)
                return false;
            emit(a / 2);
            if (a & 1) {
                emit(1);
                s = W;
            } else
                s = D;
        } else if (s == S) {
            if (a != 1)
                return false;
            s = W;
        } else if (a == 1)
            s = A;
        else if (a == 2)
            emit(2);
        else {
            emit(1);
            emit((a - 1) / 2);
            if (a & 1)
                s = D;
            else
                emit(1);
        }
    }
    if (second || !valid)
        return false;
    out = {word, s, B(bits / BITS)};
#ifdef MARK_HITS
    out.hit = hit;
#endif
    return true;
}

struct Arc {
    U to, word;
};
struct Graph {
    vector<B> tag;
    vector<U> row;
    vector<Arc> edges;
    explicit Graph(bool initial = false) {
        if (!initial)
            return;
        tag.push_back(0);
        row = {0, U(cap)};
        for (int a = 1; a <= cap; ++a)
            edges.push_back({0, U(a)});
    }
};
// The lift consists of (base vertex, admissible new state) pairs.
// Each image line permits at most four of the five states.
struct Product {
    const Graph &g;
    B state[4][5]{}, slot[4][5]{}, count[4]{};
    U stride, n;
    vector<U> mark;
    size_t live = 0, live_edges = 0, branches = 0, cycles = 0, cycle_v = 0, groups = 0;
    explicit Product(const Graph &g)
        : g(g), stride(g.tag[0] ? 4 : 5), n(index32(g.tag.size() * stride)), mark(n, NA) {
        for (B t = 0; t < 4; ++t)
            for (B s = 0; s < 5; ++s) {
                slot[t][s] = 5;
                if (t != kernel[s]) {
                    state[t][count[t]] = s;
                    slot[t][s] = count[t]++;
                }
            }
        index32(g.edges.size());
    }
    B current(U v) const { return state[g.tag[v / stride]][v % stride]; }
    U first(U v) const { return 2 * g.row[v / stride]; }
    // Enumerate one successor, advancing the cursor. Use both copies of a
    // one-letter lookahead choice, leaving inadmissible paths for SCC removal.
    bool next(U v, U &i, U &to, Step &out) const {
        U u = v / stride, end = 2 * g.row[u + 1];
        B s = current(v);
        while (i < end) {
            U index = i++;
            const Arc &e = g.edges[index / 2];
            if (!move5(e.word, s, index & 1, out))
                continue;
            B id = slot[g.tag[e.to]][out.state];
            if (id == 5)
                continue;
            to = e.to * stride + id;
            return true;
        }
        return false;
    }
    // Gabow's two stacks, no recursion. Unassigned vertices use their
    // position on the active stack. Completed vertices have the high bit set.
    void prune() {
        struct Cursor {
            U v, i;
        };
        vector<Cursor> path;
        vector<U> active, roots;
        for (U initial = 0; initial < n; ++initial) {
            if (initial % stride >= count[g.tag[initial / stride]]) {
                mark[initial] = DEAD;
                continue;
            }
            if (mark[initial] != NA)
                continue;
            require(path.empty() && active.empty() && roots.empty());
            auto discover = [&](U u) {
                mark[u] = U(active.size());
                roots.push_back(mark[u]);
                active.push_back(u);
                path.push_back({u, first(u)});
            };
            discover(initial);
            while (!path.empty()) {
                U v = path.back().v, u;
                Step out;
                if (next(v, path.back().i, u, out)) {
                    if (mark[u] == NA)
                        discover(u);
                    else if (mark[u] < CLOSED)
                        while (roots.back() > mark[u])
                            roots.pop_back();
                    continue;
                }
                path.pop_back();
                if (roots.back() != mark[v])
                    continue;
                U left = roots.back();
                roots.pop_back();
                U label = CLOSED + v;
                require(active[left] == v);
                for (size_t j = left; j < active.size(); ++j)
                    mark[active[j]] = label;
                size_t edges = 0, branched = 0, vertices = active.size() - left;
                bool eligible = true;
#ifdef MARK_HITS
                eligible = !need_hit;
#endif
                for (size_t j = left; j < active.size(); ++j) {
                    U w = active[j], i = first(w), d = 0;
                    while (next(w, i, u, out)) {
                        if (mark[u] == label) {
                            ++d;
#ifdef MARK_HITS
                            eligible |= out.hit;
#endif
                        }
                    }
                    edges += d;
                    branched += d > 1;
                    require(d > 0 || vertices == 1);
                }
                if (edges > vertices && eligible) {
                    require(branched > 0);
                    live += vertices;
                    live_edges += edges;
                    branches += branched;
                    groups++;
                } else {
                    if (edges == vertices) {
                        cycles++;
                        cycle_v += vertices;
                    } else if (edges < vertices)
                        require(edges == 0 && vertices == 1);
                    for (size_t j = left; j < active.size(); ++j)
                        mark[active[j]] = DEAD;
                }
                active.resize(left);
            }
        }
        require(active.empty() && roots.empty());
    }
    bool internal(U v, U &i, U &to, Step &out) const {
        while (next(v, i, to, out))
            if (mark[to] == mark[v])
                return true;
        return false;
    }
    Graph compact(U width) const {
        Graph h;
        if (!live)
            return h;
        vector<U> id(n, NA), queue;
        queue.reserve(branches + live / width);
        auto visit = [&](U v) {
            if (id[v] == NA) {
                id[v] = index32(queue.size());
                queue.push_back(v);
            }
            return id[v];
        };
        // Every branching vertex is retained. In a strongly connected
        // component with a branch, each forced path eventually reaches one.
        for (U v = 0; v < n; ++v)
            if (mark[v] != DEAD) {
                U i = first(v), to;
                Step out;
                require(internal(v, i, to, out));
                if (internal(v, i, to, out))
                    visit(v);
            }
        require(queue.size() == branches);
        h.edges.reserve(branches + live_edges - live + live / width);
        h.tag.reserve(queue.capacity());
        h.row.reserve(queue.capacity() + 1);
        // Extra vertices split words too long for one edge. Their image
        // lines are transported from the end using the unconsumed suffix.
        vector<Arc> extra;
        vector<B> extra_tag;
        const U bits = BITS * width, mask = (1u << bits) - 1;
        for (size_t j = 0; j < queue.size(); ++j) {
            U v = queue[j], i = first(v), to;
            Step out;
            h.row.push_back(index32(h.edges.size()));
            h.tag.push_back(image[current(v)]);
            while (internal(v, i, to, out)) {
                L word = out.word;
                U flags = 0;
#ifdef MARK_HITS
                flags = out.hit ? CLOSED : 0;
#endif
                U len = out.len, steps = 0;
                while (id[to] == NA && len < width) {
                    U w = to, k = first(w), dest;
                    Step more;
                    require(internal(w, k, dest, more));
                    if (len + more.len > width)
                        break;
                    word |= more.word << (BITS * len);
#ifdef MARK_HITS
                    flags |= more.hit ? CLOSED : 0;
#endif
                    len += more.len;
                    to = dest;
                    require(++steps <= live);
                }
                U dest = visit(to);
                require(act(word, image[current(to)]) == image[current(v)]);
                if (len <= width)
                    h.edges.push_back({dest, flags | U(word)});
                else {
                    // Extra vertices have only the prescribed incoming and
                    // outgoing arcs, so one marked fragment suffices.
                    h.edges.push_back({~index32(extra.size()), flags | (U(word) & mask)});
                    word >>= bits;
                    while (word) {
                        extra_tag.push_back(act(word, image[current(to)]));
                        U end = (word >> bits) ? ~index32(extra.size() + 1) : dest;
                        extra.push_back({end, U(word) & mask});
                        word >>= bits;
                    }
                }
            }
            require(h.edges.size() > h.row.back());
        }
        U offset = index32(h.tag.size());
        require(offset == queue.size() && extra_tag.size() == extra.size());
        index32(queue.size() + extra.size());
        for (size_t i = 0; i < extra.size(); ++i) {
            h.row.push_back(index32(h.edges.size()));
            h.tag.push_back(extra_tag[i]);
            h.edges.push_back(extra[i]);
        }
        h.row.push_back(index32(h.edges.size()));
        for (Arc &a : h.edges) {
            if (a.to >= CLOSED)
                a.to = offset + (~a.to);
            require(a.to < h.tag.size() && (a.word & ~CLOSED) <= mask);
        }
        require(h.edges.size() - h.tag.size() == live_edges - live);
        return h;
    }
};
#ifdef TWO_HITS
// Two exponents exceeding the requested cap in each sufficiently long
// window. Only the longer-first order of the two low stretches is needed.
static Graph lift(const Graph &g, size_t budget) {
    if (g.tag.size() > budget)
        throw runtime_error("budget reached, inconclusive");
    Product p(g);
    p.prune();
    return p.compact(BITS == 6 ? 3 : 4);
}
int main(int argc, char **argv) {
    if (argc < 3)
        return 1;
    int c = stoi(argv[1]), start = stoi(argv[2]);
    size_t budget = argc > 3 ? stoull(argv[3]) : 55000000;
    require(c >= 2 && c <= (BITS == 6 ? 30 : 14) && start >= 1);
#ifdef MARK_HITS
    threshold = c;
#endif
    cap = c;
    Graph main(true);
    int record = 2 * (start - 1);
    cout << "cap,left,right,vertices,edges" << endl;
    auto log = [](int i, int j, const Graph &g) {
        cout << cap << ',' << i << ',' << j << ',' << g.tag.size() << ',' << g.edges.size() << endl;
    };
    for (int first = 1; first <= 150; ++first) {
        log(first, -1, main);
        if (main.tag.empty()) {
            cerr << "cap " << c << " two hits in " << record + 2 << endl;
            return 0;
        }
        if (first >= start) {
            cap = 2 * c + 2;
#ifdef MARK_HITS
            need_hit = true;
#endif
            Graph other = lift(main, budget);
            cap = c;
            for (int second = 0; second <= first; ++second) {
                log(first, second, other);
                if (other.tag.empty())
                    break;
                record = max(record, first + second);
                if (second < first)
                    other = lift(other, budget);
            }
#ifdef MARK_HITS
            need_hit = false;
#endif
        }
        main = lift(main, budget);
    }
    throw runtime_error("level limit reached, inconclusive");
}
#else
// Extract short return words from the last nonempty graph. These are only
// candidates. A separate exact matrix check confirms a complete tower.
static void returns(const Graph &g, int level, const string &prefix) {
    if (prefix.empty() || g.tag.empty())
        return;
    ofstream file(prefix + to_string(cap) + ".txt");
    require(bool(file));
    file << cap << " " << level << '\n';
    auto digits = [](U word) {
        string s;
        while (word) {
            s += "0123456789abcdef"[word & 15];
            word >>= 4;
        }
        return s;
    };
    vector<U> seen(g.tag.size(), NA), last(g.tag.size()), label(g.tag.size()), queue;
    U seen_code = 0, written = 0;
    for (U v = 0; v < g.tag.size() && written < 48; ++v) {
        if (g.row[v + 1] - g.row[v] < 2)
            continue;
        vector<string> words;
        for (U i = g.row[v]; i < g.row[v + 1] && words.size() < 6; ++i) {
            Arc a = g.edges[i];
            U start = a.to;
            queue.clear();
            queue.push_back(start);
            seen[start] = ++seen_code;
            for (size_t j = 0; j < queue.size() && seen[v] != seen_code; ++j) {
                U u = queue[j];
                for (U k = g.row[u]; k < g.row[u + 1]; ++k) {
                    Arc e = g.edges[k];
                    if (seen[e.to] == seen_code)
                        continue;
                    seen[e.to] = seen_code;
                    last[e.to] = u;
                    label[e.to] = e.word;
                    queue.push_back(e.to);
                }
            }
            require(seen[v] == seen_code);
            vector<U> path;
            for (U u = v; u != start; u = last[u])
                path.push_back(label[u]);
            string w = digits(a.word);
            for (auto it = path.rbegin(); it != path.rend(); ++it)
                w += digits(*it);
            for (const string &z : words)
                if (w + z != z + w) {
                    file << z << ' ' << w << '\n';
                    ++written;
                }
            words.push_back(w);
        }
    }
    require(bool(file));
}
static void run(U width, size_t budget, const string &prefix) {
    auto start = chrono::steady_clock::now();
    Graph g(true);
    for (int j = 1; j <= 150; ++j) {
        if (g.tag.size() > budget)
            throw runtime_error("budget reached, inconclusive");
        Product p(g);
        p.prune();
        if (!p.live)
            returns(g, j - 1, prefix);
        g = p.compact(width);
        cout << cap << ',' << j << ',' << p.groups << ',' << p.cycles << ',' << p.cycle_v << ','
             << p.live << ',' << p.live_edges << ',' << p.branches << ',' << g.tag.size() << ','
             << g.edges.size() << endl;
        if (g.tag.empty()) {
            cerr << "cap " << cap << " stopped at " << j << " in "
                 << chrono::duration<double>(chrono::steady_clock::now() - start).count() << " s\n";
            return;
        }
    }
    throw runtime_error("level limit reached, inconclusive");
}
int main(int argc, char **argv) {
    if (argc < 3)
        return 1;
    int lo = stoi(argv[1]), hi = stoi(argv[2]);
    U w = argc > 3 ? stoul(argv[3]) : 5;
    size_t budget = argc > 4 ? stoull(argv[4]) : 50000000;
    require(1 <= lo && lo <= hi && hi <= 15 && w >= 1 && w <= 5);
    cout << "C,level,branching_scc,cycles,cycle_v,live_v,live_e,branches,vertices,edges" << endl;
    for (cap = lo; cap <= hi; ++cap)
        run(w, budget, argc > 5 ? argv[5] : "");
}
#endif
