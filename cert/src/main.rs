// Makes short certificates. A graph K (degrees 2 and 3) is unfillable if every assignment of the four types to its vertices gives a cycle of length 4,8,16,32 or 64.
// If K is a subgraph of H-r then H has no assignment that is good away from r. For each atom H we look for a few unfillable subgraphs whose vertex sets have empty intersection.
// usage: cert gen|ATOMFILE|CERTFILE MIN MAX OUTPREFIX|canon [threads] [nocert]
use std::{io::Write, sync::{atomic::{AtomicUsize, Ordering::Relaxed}, Mutex, RwLock}};
type B = u128;
const BAD: B = 1 << 4 | 1 << 8 | 1 << 16 | 1 << 32 | 1 << 64;
fn iv(a: u32, b: u32) -> B { (a..=b).map(|k| 1u128 << k).sum() }
fn plus(a: B, b: B) -> B { let (mut r, mut x) = (0, b); while x != 0 { r |= a << x.trailing_zeros(); x &= x - 1; } r }
mod gen;
pub type Adj = Vec<Vec<usize>>;
struct F<'a> { nb: &'a Adj, o3: &'a [[B; 3]], o2: &'a [B], ord: Vec<usize>, on: Vec<bool>, vis: Vec<bool>, t: Vec<[B; 3]>, nodes: u64 }
impl<'a> F<'a> { // t[x][k]: set for the pair of ports excluding port k; for degree 2 only t[x][2]
    fn port(&self, x: usize, y: usize) -> usize { self.nb[x].iter().position(|&z| z == y).unwrap() }
    fn walk(&mut self, x: usize, f: usize, u: usize, p: usize, s: B, c: &mut [B; 3]) { for q in 0..self.nb[u].len() { if q == p { continue; } let w = self.nb[u][q]; let z = plus(s, self.t[u][3 - p - q]);
        if w == x { let a = self.port(x, u); if a > f { c[3 - f - a] |= z; } } else if self.on[w] && !self.vis[w] { self.vis[w] = true; let pw = self.port(w, u); self.walk(x, f, w, pw, z, c); self.vis[w] = false; } } }
    fn fill(&mut self, i: usize) -> bool { self.nodes += 1; if i == self.ord.len() { return true; } let x = self.ord[i]; let mut c = [0; 3]; let d = self.nb[x].len();
        if (0..d).filter(|&f| self.on[self.nb[x][f]]).count() >= 2 { self.vis[x] = true; for f in 0..d - 1 { let u = self.nb[x][f]; if !self.on[u] { continue; } self.vis[u] = true; let p = self.port(u, x); self.walk(x, f, u, p, 1, &mut c); self.vis[u] = false; } self.vis[x] = false; }
        self.on[x] = true;
        if d == 2 { for k in 0..self.o2.len() { let o = self.o2[k]; if plus(c[2], o) & BAD == 0 { self.t[x] = [0, 0, o]; if self.fill(i + 1) { self.on[x] = false; return true; } } } }
        else { for k in 0..self.o3.len() { let o = self.o3[k]; if (0..3).all(|j| plus(c[j], o[j]) & BAD == 0) { self.t[x] = o; if self.fill(i + 1) { self.on[x] = false; return true; } } } }
        self.on[x] = false; false }
}
fn ears(nb: &Adj, act: &[bool], start: usize) -> Vec<Vec<usize>> { // shortest cycle through start, then shortest ears; returns vertex lists
    let n = nb.len(); let bfs = |s: usize, f: usize, stop: &dyn Fn(usize) -> bool| -> Option<Vec<usize>> { let mut par = vec![usize::MAX; n]; par[f] = s; let mut q = vec![f]; let mut h = 0; while h < q.len() { let u = q[h]; h += 1; for &w in &nb[u] { if !act[w] || (u == f && w == s) || par[w] != usize::MAX { continue; } if stop(w) { let mut p = vec![u]; let mut z = u; while z != f { z = par[z]; p.push(z); } p.reverse(); return Some(p); } if w == s { continue; } par[w] = u; q.push(w); } } None };
    let mut inn = vec![false; n]; let mut out = vec![]; let mut best: Option<Vec<usize>> = None; if !act[start] { return out; }
    for &f in &nb[start] { if act[f] { if let Some(mut p) = bfs(start, f, &|w| w == start) { p.insert(0, start); if best.as_ref().map_or(true, |b| p.len() < b.len()) { best = Some(p); } } } }
    match best { Some(b) => { for &x in &b { inn[x] = true; } out.push(b); } None => return out }
    loop { let mut best: Option<Vec<usize>> = None; for s in 0..n { if !inn[s] { continue; } for &f in &nb[s] { if !act[f] || inn[f] { continue; } if let Some(p) = bfs(s, f, &|w| w != s && inn[w]) { if best.as_ref().map_or(true, |b| p.len() < b.len()) { best = Some(p); } } } }
        match best { Some(b) => { for &x in &b { inn[x] = true; } out.push(b); } None => return out } }
}
fn core(es: &[(usize, usize)]) -> Vec<(usize, usize)> { let mut e = es.to_vec(); loop { let mut d = [0u8; 64]; for &(a, b) in &e { d[a] += 1; d[b] += 1; } let l = e.len(); e.retain(|&(a, b)| d[a] > 1 && d[b] > 1); if e.len() == l { return e; } } }
struct Ctx { o3: Vec<[B; 3]>, o2: Vec<B> }
impl Ctx {
    fn fillable(&self, es: &[(usize, usize)], budget: &mut u64) -> bool { // graph given by edges, min degree 2
        if es.is_empty() { return true; } let n = es.iter().map(|e| e.0.max(e.1)).max().unwrap() + 1; let mut nb = vec![vec![]; n]; for &(a, b) in es { nb[a].push(b); nb[b].push(a); }
        let act: Vec<bool> = nb.iter().map(|v| v.len() > 0).collect(); let mut best: Vec<Vec<usize>> = vec![]; for s in 0..n { if act[s] { let e = ears(&nb, &act, s); if !e.is_empty() && (best.is_empty() || e[0].len() < best[0].len()) { best = e; } } }
        let mut ord: Vec<usize> = best.concat(); for s in 0..n { if act[s] && !ord.contains(&s) { ord.push(s); } }
        let mut f = F { nb: &nb, o3: &self.o3, o2: &self.o2, ord, on: vec![false; n], vis: vec![false; n], t: vec![[0; 3]; n], nodes: 0 }; let r = f.fill(0); *budget += f.nodes; r }
}
#[derive(Clone)] struct K { n: usize, es: Vec<(usize, usize)>, plan: Vec<(usize, Vec<usize>)> } // plan: vertex, earlier neighbours
fn mk(es: &[(usize, usize)], cx: &Ctx) -> K { // vertices numbered along the ear order that makes the exhaustive search shortest
    let n = es.iter().map(|e| e.0.max(e.1)).max().unwrap() + 1; let mut nb = vec![vec![]; n]; for &(a, b) in es { nb[a].push(b); nb[b].push(a); } let act: Vec<bool> = nb.iter().map(|v| v.len() > 0).collect(); let mut best: Option<(u64, Vec<usize>)> = None;
    for s in 0..n { if !act[s] { continue; } let ord: Vec<usize> = ears(&nb, &act, s).concat(); if ord.len() != act.iter().filter(|&&x| x).count() { continue; } let mut f = F { nb: &nb, o3: &cx.o3, o2: &cx.o2, ord: ord.clone(), on: vec![false; n], vis: vec![false; n], t: vec![[0; 3]; n], nodes: 0 }; assert!(!f.fill(0)); if best.as_ref().map_or(true, |b| f.nodes < b.0) { best = Some((f.nodes, ord)); } }
    let ord = best.expect("no ear order").1; let mut lab = vec![usize::MAX; n]; for (i, &x) in ord.iter().enumerate() { lab[x] = i; }
    let plan = ord.iter().map(|&x| (nb[x].len(), nb[x].iter().map(|&y| lab[y]).filter(|&l| l < lab[x]).collect())).collect(); let mut e: Vec<_> = es.iter().map(|&(a, b)| (lab[a].min(lab[b]), lab[a].max(lab[b]))).collect(); e.sort(); K { n: ord.len(), es: e, plan } }
fn embed(k: &K, nb: &Adj, skip: u64) -> Option<Vec<usize>> { fn go(i: usize, k: &K, nb: &Adj, m: &mut Vec<usize>, used: u64) -> bool { if i == k.n { return true; } let p = &k.plan[i].1; for &w in &nb[m[p[0]]] { if used >> w & 1 == 1 { continue; } if p[1..].iter().all(|&q| nb[m[q]].contains(&w)) { m.push(w); if go(i + 1, k, nb, m, used | 1 << w) { return true; } m.pop(); } } false }
    for s in 0..nb.len() { if skip >> s & 1 == 1 { continue; } let mut m = vec![s]; if go(1, k, nb, &mut m, skip | 1 << s) { return Some(m); } } None }
fn adj(e: &[u8]) -> Adj { let mut ad = vec![vec![]; e.len() / 3]; for c in e.chunks(2) { ad[c[0] as usize].push(c[1] as usize); ad[c[1] as usize].push(c[0] as usize); } ad }
fn main() {
    let a: Vec<String> = std::env::args().collect(); let (lo, hi): (usize, usize) = (a[2].parse().unwrap(), a[3].parse().unwrap()); let th: usize = a.get(5).map_or(24, |x| x.parse().unwrap());
    let base = [[2, 2, 2], [iv(2, 3); 3], [iv(4, 7), iv(3, 7), iv(3, 7)], [iv(6, 15), iv(4, 15), iv(4, 15)]]; let mut o3: Vec<[B; 3]> = vec![]; for b in &base { for p in [[0, 1, 2], [1, 0, 2], [1, 2, 0]] { let t = [b[p[0]], b[p[1]], b[p[2]]]; if !o3.contains(&t) { o3.push(t); } } }
    let cx = Ctx { o3, o2: vec![2, iv(2, 3), iv(4, 7), iv(6, 15)] };
    let mut g: Vec<Vec<u8>> = vec![];
    if a[1] == "gen" { let lv = gen::levels(hi, th); for (n, l) in lv { if n < lo { continue; } g.extend(l); } }
    else { for l in std::fs::read_to_string(&a[1]).unwrap().lines() { let mut it = l.split_whitespace(); if l.contains(',') { let v: Vec<u8> = it.next().unwrap().split(',').enumerate().flat_map(|(x, u)| u.bytes().flat_map(move |y| [x as u8, y - b'a'])).collect(); let n = v.len() / 3; if n >= lo && n <= hi { g.push(v); } continue; } // a line of a certificate
        let n: usize = it.next().unwrap().parse().unwrap(); if n < lo || n > hi { continue; } let mut v: Vec<u8> = vec![]; for e in it { let (x, y) = e.split_once('-').unwrap(); v.push(x.parse().unwrap()); v.push(y.parse().unwrap()); } assert_eq!(v.len(), 3 * n); g.push(v); } }
    if a[4] == "canon" { let mut v: Vec<u128> = g.iter().map(|x| gen::canon3(&gen::adj3(x))).collect(); v.sort(); let l = v.len(); let h = v.iter().fold(0u128, |s, x| s.wrapping_mul(0x9E3779B97F4A7C15F39CC0605CEDC835).wrapping_add(*x)); v.dedup(); println!("graphs {} distinct {} digest {:032x}", l, v.len(), h); return; }
    let keep = a.get(6).map_or(true, |x| x != "nocert"); let use_ = Mutex::new(vec![0usize; 0]);
    let lib: RwLock<Vec<(K, AtomicUsize)>> = RwLock::new(vec![]); let next = AtomicUsize::new(0); let done = AtomicUsize::new(0); let out: Mutex<Vec<(usize, Vec<(usize, Vec<usize>)>)>> = Mutex::new(vec![]); let work = Mutex::new((0u64, 0u64)); let t0 = std::time::Instant::now();
    std::thread::scope(|s| { for _ in 0..th.min(g.len()) { s.spawn(|| loop { let gi = next.fetch_add(1, Relaxed); if gi >= g.len() { break; } let nb = &adj(&g[gi]); let n = nb.len(); let mut inter: u64 = (1 << n) - 1; let mut cert: Vec<(usize, Vec<usize>)> = vec![]; let mut nodes = 0u64;
        while inter != 0 { let mut found: Option<(usize, Vec<usize>)> = None;
            let r = inter.trailing_zeros() as usize;
            let cnt; { let l = lib.read().unwrap(); cnt = l.len(); let mut ix: Vec<usize> = (0..l.len()).collect(); let hits: Vec<usize> = l.iter().map(|x| x.1.load(Relaxed)).collect(); ix.sort_by_key(|&i| std::cmp::Reverse(hits[i]));
                for sk in [inter, 1u64 << r] { if found.is_none() { for &i in &ix { if let Some(m) = embed(&l[i].0, nb, sk) { l[i].1.fetch_add(1, Relaxed); found = Some((i, m)); break; } } } if sk.count_ones() == 1 { break; } } }
            if found.is_none() { // make a new unfillable graph inside H-r
                let act: Vec<bool> = (0..n).map(|x| x != r).collect(); let mut best: Option<Vec<(usize, usize)>> = None;
                for st in (0..n).filter(|&x| x != r) { let er = ears(nb, &act, st); let mut inn = vec![false; n]; for e in &er { for &x in e { inn[x] = true; } let mut es = vec![]; for x in 0..n { for &y in &nb[x] { if x < y && inn[x] && inn[y] { es.push((x, y)); } } } if best.as_ref().map_or(false, |b| b.len() <= es.len()) { break; } if !cx.fillable(&es, &mut nodes) { best = Some(es); break; } } if let Some(b) = &best { if b.len() < 12 { break; } } }
                let mut es = best.unwrap_or_else(|| panic!("fillable: atom {} vertex {}", gi, r));
                let mut i = 0; while i < es.len() { let mut e = es.clone(); e.remove(i); let c = core(&e); if !c.is_empty() && !cx.fillable(&c, &mut nodes) { es = c; i = 0; } else { i += 1; } }
                let k = mk(&es, &cx); assert_eq!(k.es.len(), es.len()); let mut l = lib.write().unwrap(); let mut id = None; for i in cnt..l.len() { if let Some(m) = embed(&l[i].0, nb, 1 << r) { id = Some((i, m)); break; } }
                found = Some(id.unwrap_or_else(|| { let m = embed(&k, nb, 1 << r).unwrap(); l.push((k, AtomicUsize::new(1))); (l.len() - 1, m) })); }
            let (i, m) = found.unwrap(); inter &= m.iter().fold(0u64, |s, &x| s | 1 << x); cert.push((i, m)); }
        { let mut w = work.lock().unwrap(); w.0 += nodes; w.1 += cert.len() as u64; } { let mut u = use_.lock().unwrap(); for (i, _) in &cert { if u.len() <= *i { u.resize(*i + 1, 0); } u[*i] += 1; } } if keep { out.lock().unwrap().push((gi, cert)); } let d = done.fetch_add(1, Relaxed) + 1; if d % (if keep { 10000 } else { 1000000 }) == 0 { eprintln!("{} atoms, library {}, {:.0}s", d, lib.read().unwrap().len(), t0.elapsed().as_secs_f64()); }
    }); } });
    let l = lib.into_inner().unwrap(); let mut o = out.into_inner().unwrap(); o.sort(); let mut used = use_.into_inner().unwrap(); used.resize(l.len(), 0); let mut ord: Vec<usize> = (0..l.len()).filter(|&i| used[i] > 0).collect(); ord.sort_by_key(|&i| std::cmp::Reverse(used[i])); let mut rn = vec![0; l.len()]; for (j, &i) in ord.iter().enumerate() { rn[i] = j; }
    let mut f = std::io::BufWriter::new(std::fs::File::create(format!("{}_library.txt", a[4])).unwrap()); for &i in &ord { writeln!(f, "{} {}", l[i].0.n, l[i].0.es.iter().map(|e| format!("{}-{}", e.0, e.1)).collect::<Vec<_>>().join(" ")).unwrap(); }
    if keep { let ch = |x: usize| (b'a' + x as u8) as char; let mut f = std::io::BufWriter::new(std::fs::File::create(format!("{}_cert.txt", a[4])).unwrap());
    // a line: the upper neighbours of vertices a,b,c,... separated by commas, then for each witness: number of the library graph and the images of its vertices 0,1,2,...
    for (gi, c) in &o { let nb = &adj(&g[*gi]); let up: Vec<String> = (0..nb.len()).map(|x| { let mut v: Vec<usize> = nb[x].iter().cloned().filter(|&y| y > x).collect(); v.sort(); v.iter().map(|&y| ch(y)).collect() }).collect(); writeln!(f, "{} {}", up.join(",").trim_end_matches(','), c.iter().map(|(i, m)| format!("{}{}", rn[*i], m.iter().map(|&x| ch(x)).collect::<String>())).collect::<Vec<_>>().join(" ")).unwrap(); } }
    let w = work.into_inner().unwrap(); println!("atoms {} orders {}..{} library {} (sizes {:?}) embeddings {} search nodes {} time {:.0}s", done.load(Relaxed), lo, hi, ord.len(), { let mut h = std::collections::BTreeMap::new(); for &i in &ord { *h.entry(l[i].0.n).or_insert(0) += 1; } h }, w.1, w.0, t0.elapsed().as_secs_f64());
}
