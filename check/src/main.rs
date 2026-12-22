// Second program for the closure step: it takes the four final types as given and verifies them.
// For every atom H (one line of the atom file, n <= MAX):
//  (V) for every vertex r and every assignment of the four types (all orientations) to V(H)-r without a bad cycle avoiding r,
//      the type of the complement of r contains one of the four types;
//  (E) for every edge e no assignment to V(H) is free of bad cycles avoiding e. This also covers assignments without any bad cycle.
// Differences from ../src/main.rs: no list of cycles is made. Vertices are added along an ear decomposition of H-r (or H-e), and after each vertex
// a depth-first search carries the set of possible lengths along paths through the assigned vertices.
// Lengths above 127 are dropped. That is safe: it can only allow more assignments and make the containment in (V) harder.
// Usage: check ATOMFILE MIN MAX
use std::sync::{atomic::{AtomicUsize, Ordering::Relaxed}, Mutex};
type B = u128;
fn iv(a: u32, b: u32) -> B { (a..=b).map(|k| 1u128 << k).sum() }
const BAD: B = 1 << 4 | 1 << 8 | 1 << 16 | 1 << 32 | 1 << 64;
fn plus(a: B, b: B) -> B { let (mut r, mut x) = (0, b); while x != 0 { r |= a << x.trailing_zeros(); x &= x - 1; } r }
// a type is stored as the set for the pair of ports that EXCLUDES port i: t[0]=S12, t[1]=S02, t[2]=S01
type T = [B; 3];
struct S<'a> { nb: &'a Vec<[usize; 3]>, opts: &'a Vec<T>, base: &'a Vec<T>, ban: (usize, usize), order: Vec<usize>, on: Vec<bool>, vis: Vec<bool>, t: Vec<T>, r: usize, nodes: u64, full: u64, fail: Option<String> }
impl<'a> S<'a> {
    fn port(&self, x: usize, y: usize) -> usize { (0..3).find(|&i| self.nb[x][i] == y).unwrap() }
    fn banned(&self, x: usize, y: usize) -> bool { (x, y) == self.ban || (y, x) == self.ban }
    // paths from x (left through port f) back to x: c[k] collects the numbers of vertices other than x, for the pair of ports of x excluding port k
    fn walk(&mut self, x: usize, f: usize, u: usize, p: usize, s: B, c: &mut T) {
        for q in 0..3 { if q == p { continue; }
            let w = self.nb[u][q]; if self.banned(u, w) { continue; }
            if w == x { let a = self.port(x, u); if a > f { c[3 - f - a] |= plus(s, self.t[u][3 - p - q]); } }
            else if self.on[w] && !self.vis[w] { self.vis[w] = true; let z = plus(s, self.t[u][3 - p - q]); let pw = self.port(w, u); self.walk(x, f, w, pw, z, c); self.vis[w] = false; }
        }
    }
    fn cycles_at(&mut self, x: usize) -> T {
        let mut c = [0; 3]; if (0..3).filter(|&f| self.on[self.nb[x][f]] && !self.banned(x, self.nb[x][f])).count() < 2 { return c; }
        self.vis[x] = true;
        for f in 0..2 { let u = self.nb[x][f]; if self.banned(x, u) || !self.on[u] { continue; } self.vis[u] = true; let p = self.port(u, x); self.walk(x, f, u, p, 1, &mut c); self.vis[u] = false; }
        self.vis[x] = false; c
    }
    fn hole_type(&mut self) -> T { // for each pair of ports of r, path lengths through the rest
        let r = self.r; let mut t = [0; 3]; self.vis[r] = true;
        for f in 0..2 { let u = self.nb[r][f]; let p = self.port(u, r); self.vis[u] = true; self.to_hole(u, p, 1, f, &mut t); self.vis[u] = false; }
        self.vis[r] = false; t
    }
    fn to_hole(&mut self, u: usize, p: usize, s: B, f: usize, t: &mut T) {
        for q in 0..3 { if q == p { continue; } let w = self.nb[u][q]; let z = plus(s, self.t[u][3 - p - q]);
            if w == self.r { let a = self.port(w, u); if a > f { t[3 - a - f] |= z; } }
            else if !self.vis[w] { self.vis[w] = true; let pw = self.port(w, u); self.to_hole(w, pw, z, f, t); self.vis[w] = false; } }
    }
    fn go(&mut self, i: usize) {
        if self.fail.is_some() { return; } self.nodes += 1;
        if i == self.order.len() { self.full += 1;
            if self.r == usize::MAX { self.fail = Some(format!("complete assignment, edge {:?}", self.ban)); return; }
            let t = self.hole_type(); const P: [[usize; 3]; 6] = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
            if !self.base.iter().any(|b| P.iter().any(|p| (0..3).all(|k| b[p[k]] & !t[k] == 0))) { self.fail = Some(format!("type not dominated, vertex {}: {:?}", self.r, t)); }
            return; }
        let x = self.order[i]; let c = self.cycles_at(x); self.on[x] = true;
        for k in 0..self.opts.len() { let o = self.opts[k]; if (0..3).all(|j| plus(c[j], o[j]) & BAD == 0) { self.t[x] = o; self.go(i + 1); } }
        self.on[x] = false;
    }
}
// order: shortest cycle of the graph without the hole, then repeatedly a shortest ear
fn ears(nb: &Vec<[usize; 3]>, r: usize, ban: (usize, usize)) -> Vec<usize> {
    let n = nb.len(); let ok = |x: usize, y: usize| x != r && y != r && (x, y) != ban && (y, x) != ban;
    let mut order: Vec<usize> = vec![]; let mut best: Option<Vec<usize>> = None;
    let bfs = |s: usize, first: usize, stop: &dyn Fn(usize) -> bool, block: &dyn Fn(usize) -> bool| -> Option<Vec<usize>> { // path s, first, ..., stop
        let mut par = vec![usize::MAX; n]; par[first] = s; if stop(first) { return Some(vec![s, first]); } let mut q = vec![first]; let mut h = 0;
        while h < q.len() { let u = q[h]; h += 1; for &w in &nb[u] { if !ok(u, w) || (u == first && w == s) || par[w] != usize::MAX { continue; }
            if stop(w) { let mut p = vec![w, u]; let mut z = u; while z != first { z = par[z]; p.push(z); } p.push(s); p.reverse(); return Some(p); }
            if w == s || block(w) { continue; } par[w] = u; q.push(w); } } None };
    for s in 0..n { for &f in &nb[s] { if !ok(s, f) { continue; } if let Some(p) = bfs(s, f, &|w| w == s, &|_| false) { if best.as_ref().map_or(true, |b| p.len() < b.len()) { best = Some(p); } } } }
    let mut b = best.unwrap(); b.pop(); order.extend(b);
    let total = if r == usize::MAX { n } else { n - 1 };
    while order.len() < total { let mut best: Option<Vec<usize>> = None;
        for &s in &order { for &f in &nb[s] { if !ok(s, f) || order.contains(&f) { continue; }
            if let Some(p) = bfs(s, f, &|w| w != s && order.contains(&w), &|_| false) { if best.as_ref().map_or(true, |b| p.len() < b.len()) { best = Some(p); } } } }
        let b = best.expect("not 2-connected"); order.extend(&b[1..b.len() - 1]); }
    order
}
fn main() {
    let a: Vec<String> = std::env::args().collect(); let (lo, hi): (usize, usize) = (a[2].parse().unwrap(), a[3].parse().unwrap());
    let base: Vec<T> = vec![[2, 2, 2], [iv(2, 3); 3], [iv(4, 7), iv(3, 7), iv(3, 7)], [iv(6, 15), iv(4, 15), iv(4, 15)]];
    let mut opts: Vec<T> = vec![]; for b in &base { for p in [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] { let t = [b[p[0]], b[p[1]], b[p[2]]]; if !opts.contains(&t) { opts.push(t); } } }
    let mut g: Vec<Vec<[usize; 3]>> = vec![];
    for l in std::fs::read_to_string(&a[1]).unwrap().lines() { let mut it = l.split_whitespace(); let n: usize = it.next().unwrap().parse().unwrap(); if n < lo || n > hi { continue; }
        let mut ad = vec![vec![]; n]; for e in it { let (x, y) = e.split_once('-').unwrap(); let (x, y): (usize, usize) = (x.parse().unwrap(), y.parse().unwrap()); assert!(x != y && !ad[x].contains(&y)); ad[x].push(y); ad[y].push(x); }
        g.push(ad.into_iter().map(|v| { assert_eq!(v.len(), 3); [v[0], v[1], v[2]] }).collect()); }
    let next = AtomicUsize::new(0); let tot = Mutex::new((0u64, 0u64, 0u64, 0u64, vec![]));
    std::thread::scope(|s| { for _ in 0..std::thread::available_parallelism().unwrap().get() { s.spawn(|| loop {
        let k = next.fetch_add(1, Relaxed); if k >= g.len() { break; } let nb = &g[k]; let n = nb.len(); let none = (usize::MAX, usize::MAX);
        let mut jobs: Vec<(usize, (usize, usize))> = (0..n).map(|r| (r, none)).collect(); for x in 0..n { for &y in &nb[x] { if x < y { jobs.push((usize::MAX, (x, y))); } } }
        let (mut nv, mut ne, mut full) = (0, 0, 0); let mut bad = vec![];
        for (r, ban) in jobs { let mut q = S { nb, opts: &opts, base: &base, ban, order: ears(nb, r, ban), on: vec![false; n], vis: vec![false; n], t: vec![[0; 3]; n], r, nodes: 0, full: 0, fail: None };
            q.go(0); if r == usize::MAX { ne += q.nodes } else { nv += q.nodes } full += q.full; if let Some(f) = q.fail { bad.push(format!("atom {} (n={}): {}", k, n, f)); } }
        let mut t = tot.lock().unwrap(); t.0 += 1; t.1 += nv; t.2 += ne; t.3 += full; t.4.extend(bad); if t.0 % 5000 == 0 { eprintln!("{} atoms", t.0); }
    }); } });
    let t = tot.into_inner().unwrap(); println!("n {}..{} atoms {} nodes(V) {} nodes(E) {} complete assignments(V) {} failures {}", lo, hi, t.0, t.1, t.2, t.3, t.4.len()); for f in t.4.iter().take(5) { println!("{}", f); }
    println!("{}", if t.4.is_empty() { "VERIFIED" } else { "FAILED" });
}
