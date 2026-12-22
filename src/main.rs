// Closure of cubic "pieces" under gluing along 3-edge-cuts and 2-edge-cuts, avoiding every cycle whose length is a power of 2.
// A 3-piece is (S01,S02,S12): possible numbers of vertices on a path between two of its three outgoing edges.
// A 2-piece is S: numbers of vertices on a path through it. Trivial pieces: vertex = ({1},{1},{1}); plain edge = {0}.
// Only pieces minimal under inclusion are kept: replacing a piece by a smaller one keeps every cycle length allowed.
use std::io::BufRead;
type B = u128; // bit k = length k, lengths up to 127
const POW: B = (1 << 4) | (1 << 8) | (1 << 16) | (1 << 32) | (1 << 64);
static OVER: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
fn sum(a: B, b: B) -> B { // sumset; lengths above 127 are dropped and counted
    if a == 1 { return b; } if b == 1 { return a; }
    let (mut r, mut x) = (0, b);
    while x != 0 { let k = x.trailing_zeros(); x &= x - 1; if k > 0 && a >> (128 - k) != 0 { OVER.fetch_add(1, std::sync::atomic::Ordering::Relaxed); } r |= a << k; }
    r
}
type T3 = [B; 3]; // S01,S02,S12
const PERM: [[usize; 3]; 6] = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
fn idx(i: usize, j: usize) -> usize { i + j - 1 }
fn orient(t: &T3, p: &[usize; 3]) -> T3 { let mut r = [0; 3]; for (i, j) in [(0, 1), (0, 2), (1, 2)] { r[idx(i, j)] = t[idx(p[i].min(p[j]), p[i].max(p[j]))]; } r }
fn sub3(a: &T3, b: &T3) -> bool { PERM.iter().any(|p| { let c = orient(a, p); (0..3).all(|k| c[k] & !b[k] == 0) }) }
fn add3(v: &mut Vec<(T3, usize)>, t: T3, n: usize) -> bool { if v.iter().any(|x| sub3(&x.0, &t)) { return false; } v.retain(|x| !sub3(&t, &x.0)); v.push((t, n)); true }
fn add2(v: &mut Vec<(B, usize)>, t: B, n: usize) -> bool { if v.iter().any(|x| x.0 & !t == 0) { return false; } v.retain(|x| t & !x.0 != 0); v.push((t, n)); true }
struct Atom { n: usize, adj: Vec<Vec<usize>>, edges: Vec<(usize, usize)>, cyc: Vec<Vec<usize>> }
fn cycles(n: usize, adj: &Vec<Vec<usize>>) -> Vec<Vec<usize>> {
    fn go(s: usize, p: &mut Vec<usize>, on: &mut Vec<bool>, adj: &Vec<Vec<usize>>, out: &mut Vec<Vec<usize>>) {
        let u = *p.last().unwrap();
        for &w in &adj[u] { if w == s && p.len() > 2 && p[1] < u { out.push(p.clone()); } else if w > s && !on[w] { on[w] = true; p.push(w); go(s, p, on, adj, out); p.pop(); on[w] = false; } }
    }
    let mut out = vec![]; for s in 0..n { let mut on = vec![false; n]; on[s] = true; go(s, &mut vec![s], &mut on, adj, &mut out); } out
}
enum Hole { V(usize), E(usize), None }
struct Job<'a> { a: &'a Atom, order: Vec<usize>, chk: Vec<Vec<usize>>, hole: Hole, thru: Vec<(usize, usize)>, p3: &'a Vec<(T3, usize)>, p2: &'a Vec<(B, usize)>, o3: Vec<Vec<T3>>,
    v: Vec<T3>, e: Vec<B>, r3: Vec<(T3, usize)>, r2: Vec<(B, usize)>, closed: Option<usize>, nodes: u64, lim: u64, maxsz: usize }
impl<'a> Job<'a> {
    fn eid(&self, u: usize, w: usize) -> usize { let k = (u.min(w), u.max(w)); self.a.edges.iter().position(|&x| x == k).unwrap() }
    fn len(&self, c: &[usize], skipv: usize, skipe: usize) -> B {
        let m = c.len(); let mut s: B = 1;
        for i in 0..m { let (u, x, w) = (c[(i + m - 1) % m], c[i], c[(i + 1) % m]);
            if x != skipv { let a = self.a.adj[x].iter().position(|&z| z == u).unwrap(); let b = self.a.adj[x].iter().position(|&z| z == w).unwrap(); s = sum(s, self.v[x][idx(a.min(b), a.max(b))]); }
            let e = self.eid(x, w); if e != skipe && self.e[e] != 1 { s = sum(s, self.e[e]); } }
        s
    }
    fn rec(&mut self, i: usize, size: usize) {
        self.nodes += 1; if self.nodes > self.lim || size > self.maxsz { return; }
        if i == self.order.len() {
            match self.hole {
                Hole::None => { if self.closed.map_or(true, |x| size < x) { self.closed = Some(size); } }
                Hole::V(r) => { let mut t = [0; 3]; for &(c, k) in &self.thru.clone() { let cy = self.a.cyc[c].clone(); t[k] |= self.len(&cy, r, usize::MAX); } add3(&mut self.r3, t, size); }
                Hole::E(r) => { let mut t = 0; for &(c, _) in &self.thru.clone() { let cy = self.a.cyc[c].clone(); t |= self.len(&cy, usize::MAX, r); } add2(&mut self.r2, t, size); }
            }
            return;
        }
        let x = self.order[i];
        if x < self.a.n { for k in 0..self.p3.len() { let sz = self.p3[k].1; for o in 0..self.o3[k].len() { self.v[x] = self.o3[k][o]; if self.ok(i) { self.rec(i + 1, size + sz); } } } }
        else { for k in 0..self.p2.len() { self.e[x - self.a.n] = self.p2[k].0; if self.ok(i) { self.rec(i + 1, size + self.p2[k].1); } } self.e[x - self.a.n] = 1; }
    }
    fn ok(&self, i: usize) -> bool { self.chk[i].iter().all(|&c| self.len(&self.a.cyc[c], usize::MAX, usize::MAX) & POW == 0) }
}
fn main() {
    let args: Vec<String> = std::env::args().collect(); let maxn: usize = args[2].parse().unwrap(); let use2 = args[3] == "1"; let lim: u64 = args[4].parse().unwrap(); let maxsz: usize = args[5].parse().unwrap();
    let mut atoms = vec![];
    for l in std::io::BufReader::new(std::fs::File::open(&args[1]).unwrap()).lines() { let l = l.unwrap(); let mut it = l.split(' '); let n: usize = it.next().unwrap().parse().unwrap(); if n > maxn { continue; }
        let mut edges: Vec<(usize, usize)> = it.map(|e| { let (a, b) = e.split_once('-').unwrap(); (a.parse().unwrap(), b.parse().unwrap()) }).collect(); edges.sort();
        let mut adj = vec![vec![]; n]; for &(a, b) in &edges { adj[a].push(b); adj[b].push(a); } let cyc = cycles(n, &adj); atoms.push(Atom { n, adj, edges, cyc }); }
    let mut p3: Vec<(T3, usize)> = vec![([2, 2, 2], 1)]; let mut p2: Vec<(B, usize)> = vec![(1, 0)];
    println!("atoms {}", atoms.len());
    for round in 1..=40 {
        let mut jobs: Vec<(usize, u8, usize)> = vec![]; for (k, a) in atoms.iter().enumerate() { jobs.push((k, 0, 0)); for r in 0..a.n { jobs.push((k, 1, r)); } if use2 { for r in 0..a.edges.len() { jobs.push((k, 2, r)); } } }
        let next = std::sync::atomic::AtomicUsize::new(0); let res = std::sync::Mutex::new((vec![], vec![], None::<(usize, usize)>, 0u64, 0usize));
        let o3: Vec<Vec<T3>> = p3.iter().map(|t| { let mut v: Vec<T3> = PERM.iter().map(|p| orient(&t.0, p)).collect(); v.sort(); v.dedup(); v }).collect();
        std::thread::scope(|s| { for _ in 0..std::thread::available_parallelism().unwrap().get() { s.spawn(|| loop {
            let j = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed); if j >= jobs.len() { break; } let (k, kind, r) = jobs[j]; let a = &atoms[k];
            let hole = match kind { 0 => Hole::None, 1 => Hole::V(r), _ => Hole::E(r) };
            // greedy order: finish short cycles first
            let mut items: Vec<usize> = (0..a.n).filter(|&x| !(kind == 1 && x == r)).collect(); let has2 = p2.len() > 1; if has2 { items.extend((0..a.edges.len()).filter(|&e| !(kind == 2 && e == r)).map(|e| a.n + e)); }
            let eid = |u: usize, w: usize| a.edges.iter().position(|&x| x == (u.min(w), u.max(w))).unwrap();
            let mut need: Vec<(usize, Vec<usize>)> = vec![]; let mut thru = vec![];
            for (c, cy) in a.cyc.iter().enumerate() { let m = cy.len(); let es: Vec<usize> = (0..m).map(|i| eid(cy[i], cy[(i + 1) % m])).collect();
                if kind == 1 && cy.contains(&r) { let i = cy.iter().position(|&x| x == r).unwrap(); let (u, w) = (cy[(i + m - 1) % m], cy[(i + 1) % m]); let p = |z: usize| a.adj[r].iter().position(|&q| q == z).unwrap(); let (x, y) = (p(u), p(w)); thru.push((c, idx(x.min(y), x.max(y)))); }
                else if kind == 2 && es.contains(&r) { thru.push((c, 0)); }
                else { let mut v = cy.clone(); if has2 { v.extend(es.iter().map(|e| a.n + e)); } need.push((c, v)); } }
            let mut order: Vec<usize> = vec![]; let mut chk: Vec<Vec<usize>> = vec![]; let mut done = vec![false; need.len()];
            while order.len() < items.len() {
                let best = (0..need.len()).filter(|&i| !done[i]).min_by_key(|&i| (need[i].1.iter().filter(|x| !order.contains(x)).count(), need[i].1.len()));
                let add: Vec<usize> = match best { Some(i) => need[i].1.iter().cloned().filter(|x| !order.contains(x)).collect(), None => items.iter().cloned().filter(|x| !order.contains(x)).collect() };
                for x in add { order.push(x); let mut now = vec![]; for i in 0..need.len() { if !done[i] && need[i].1.iter().all(|z| order.contains(z)) { done[i] = true; now.push(need[i].0); } } chk.push(now); }
                for i in 0..need.len() { if !done[i] && need[i].1.iter().all(|z| order.contains(z)) { done[i] = true; chk.last_mut().unwrap().push(need[i].0); } }
            }
            let mut jb = Job { a, order, chk, hole, thru, p3: &p3, p2: &p2, o3: o3.clone(), v: vec![[2, 2, 2]; a.n], e: vec![1; a.edges.len()], r3: vec![], r2: vec![], closed: None, nodes: 0, lim, maxsz };
            jb.rec(0, 0);
            let mut g = res.lock().unwrap(); for (t, n) in jb.r3 { add3(&mut g.0, t, n); } for (t, n) in jb.r2 { add2(&mut g.1, t, n); }
            if let Some(z) = jb.closed { if g.2.map_or(true, |(y, _)| z < y) { g.2 = Some((z, k)); } } g.3 += jb.nodes; if jb.nodes > lim { g.4 += 1; }
        }); } });
        let g = res.into_inner().unwrap(); let mut new = 0;
        for (t, n) in g.0 { if add3(&mut p3, t, n) { new += 1; } } for (t, n) in g.1 { if add2(&mut p2, t, n) { new += 1; } }
        if use2 { let l = p2.clone(); for a in &l { for b in &l { if a.1 > 0 && b.1 > 0 && a.1 + b.1 <= maxsz { if add2(&mut p2, sum(a.0, b.0), a.1 + b.1) { new += 1; } } } } }
        println!("round {} new {} 3-pieces {} 2-pieces {} closed {:?} nodes {} cut-off jobs {} overflow {}", round, new, p3.len(), p2.len(), g.2, g.3, g.4, OVER.load(std::sync::atomic::Ordering::Relaxed));
        let mut l: Vec<_> = p3.iter().map(|x| x.1).collect(); l.sort(); println!("   sizes 3: {:?}", &l[..l.len().min(40)]); let mut l: Vec<_> = p2.iter().map(|x| x.1).collect(); l.sort(); println!("   sizes 2: {:?}", &l[..l.len().min(40)]);
        if g.2.is_some() { println!("COUNTEREXAMPLE CANDIDATE"); break; } if new == 0 { println!("CLOSED: fixed point reached"); break; }
    }
}
