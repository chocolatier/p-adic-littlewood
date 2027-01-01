//! Path-based SCC search (Gabow), iterative to tolerate long return times.
//! Only internal edges of components with a branching vertex survive.
use super::{id, Graph};

const UNSEEN: u32 = u32::MAX;
const REJECTED: u32 = u32::MAX - 1;
const CLOSED: u32 = 1 << 31;

impl Graph {
    pub(super) fn cyclic_core(self) -> (Self, [usize; 5]) {
        let n = self.states.len();
        assert!(n < (CLOSED - 2) as usize);
        let mut mark = vec![UNSEEN; n];
        let mut active: Vec<u32> = Vec::new(); // unassigned vertices in discovery order
        let mut roots: Vec<u32> = Vec::new(); // possible starts of components in active
        let mut dfs: Vec<(usize, u32)> = Vec::new(); // current call path and edge cursors
        let (mut components, mut cycles, mut cycle_vertices, mut transient, mut kept_edges) =
            (0usize, 0usize, 0usize, 0usize, 0usize);
        for src in 0..n {
            if mark[src] != UNSEEN {
                continue;
            }
            assert!(active.is_empty() && roots.is_empty() && dfs.is_empty());
            mark[src] = 0;
            active.push(id(src));
            roots.push(0);
            dfs.push((src, self.starts[src]));
            while let Some(&mut (v, ref mut next)) = dfs.last_mut() {
                if *next < self.starts[v + 1] {
                    let u = self.edges[*next as usize].to as usize;
                    *next += 1;
                    if mark[u] == UNSEEN {
                        mark[u] = id(active.len());
                        roots.push(mark[u]);
                        active.push(id(u));
                        dfs.push((u, self.starts[u]));
                    } else if mark[u] < CLOSED {
                        // A path reaches an earlier open vertex. Every
                        // provisional component since that vertex merges.
                        while *roots.last().unwrap() > mark[u] {
                            roots.pop();
                        }
                    }
                    continue;
                }
                dfs.pop();
                if Some(&mark[v]) != roots.last() {
                    continue;
                }
                let i = roots.pop().unwrap() as usize;
                let group = &active[i..];
                let label = CLOSED + id(v);
                assert_eq!(group[0], id(v));
                for &u in group {
                    mark[u as usize] = label;
                }
                let mut internal = 0usize;
                for &u in group {
                    internal += self
                        .row(u as usize)
                        .iter()
                        .filter(|e| mark[e.to as usize] == label)
                        .count();
                }
                if internal > group.len() {
                    components += 1;
                    kept_edges += internal;
                } else {
                    if internal == group.len() {
                        cycles += 1;
                        cycle_vertices += group.len();
                    } else {
                        assert_eq!((group.len(), internal), (1, 0));
                        transient += 1;
                    }
                    for &u in group {
                        mark[u as usize] = REJECTED;
                    }
                }
                active.truncate(i);
            }
        }
        assert!(active.is_empty() && roots.is_empty());
        drop(dfs);
        drop(active);
        drop(roots);
        let count = n - cycle_vertices - transient;
        let mut states = Vec::with_capacity(count);
        let mut index = vec![UNSEEN; n];
        for (u, &component) in mark.iter().enumerate() {
            assert!(component >= CLOSED && component != UNSEEN);
            if component != REJECTED {
                index[u] = id(states.len());
                states.push(self.states[u]);
            }
        }
        let mut starts = Vec::with_capacity(count + 1);
        let mut edges = Vec::with_capacity(kept_edges);
        let mut remap = vec![UNSEEN; self.words.len()];
        let mut words = Vec::new();
        for (u, &component) in mark.iter().enumerate() {
            if component == REJECTED {
                continue;
            }
            starts.push(id(edges.len()));
            for e in self.row(u) {
                let j = e.to as usize;
                if mark[j] != component {
                    continue;
                }
                let word = &mut remap[e.label()];
                if *word == UNSEEN {
                    *word = id(words.len());
                    words.push(self.words[e.label()].clone());
                }
                assert!(index[j] < id(count));
                edges.push(e.updated(index[j], *word));
            }
            assert!(id(edges.len()) > *starts.last().unwrap());
        }
        starts.push(id(edges.len()));
        assert_eq!(states.len(), count);
        assert_eq!(edges.len(), kept_edges);
        let cross = self.edges.len() - kept_edges - cycle_vertices;
        let g = Self {
            states,
            starts,
            edges,
            words,
        };
        (g, [components, cycles, cycle_vertices, transient, cross])
    }
}

impl Graph {
    // Recover a pair of first returns to a branching vertex. The graph
    // contains only SCC-internal edges, so every successor has a way back.
    pub(super) fn returns(&self, cap: u8, level: usize, path: &str) {
        use std::io::Write;
        if cap > 15 || self.states.is_empty() {
            return;
        }
        let mut out = std::io::BufWriter::new(std::fs::File::create(path).unwrap());
        writeln!(out, "{cap} {level}").unwrap();
        let mut count = 0;
        let mut parent = vec![(usize::MAX, 0u8); self.states.len()];
        let mut q = Vec::new();
        for v in 0..self.states.len() {
            if self.row(v).len() < 2 {
                continue;
            }
            let mut words = Vec::<String>::new();
            for e in self.row(v).iter().take(4) {
                let t = e.to as usize;
                q.clear();
                q.push(t);
                parent[t] = (t, 0);
                let mut k = 0;
                while parent[v].0 == usize::MAX {
                    let u = q[k];
                    k += 1;
                    for a in self.row(u) {
                        let j = a.to as usize;
                        if parent[j].0 == usize::MAX {
                            parent[j] = (u, a.input());
                            q.push(j);
                        }
                    }
                }
                let mut u = v;
                let mut word = Vec::new();
                while u != t {
                    let (prev, d) = parent[u];
                    word.push(d);
                    u = prev;
                }
                word.push(e.input());
                let w: String = word
                    .iter()
                    .rev()
                    .map(|&d| char::from_digit(d.into(), 16).unwrap())
                    .collect();
                for &u in &q {
                    parent[u] = (usize::MAX, 0);
                }
                for z in &words {
                    if z.bytes().chain(w.bytes()).ne(w.bytes().chain(z.bytes())) {
                        writeln!(out, "{z} {w}").unwrap();
                        count += 1;
                    }
                }
                words.push(w);
            }
            if count >= 40 {
                break;
            }
        }
        out.flush().unwrap();
    }
}
