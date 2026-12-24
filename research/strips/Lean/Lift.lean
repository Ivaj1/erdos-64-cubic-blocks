import Std

/- Graphs are represented by an adjacency relation. The lemmas below even work
for directed edges. A walk supplies its initial and final vertex separately. -/
namespace EG
variable {V : Type} {G : V → V → Prop} {x y z : V}
def Walk (G : V → V → Prop) (x : V) : List V → V → Prop
  | [], y => G x y
  | a :: as, y => G x a ∧ Walk G a as y

def Cycle (G : V → V → Prop) (n : Nat) : Prop :=
  3 ≤ n ∧ ∃ x xs, Walk G x xs x ∧ (x :: xs).Nodup ∧ xs.length + 1 = n

theorem glue {a b : List V} (p : Walk G x a y) (q : Walk G y b z) :
    Walk G x (a ++ y :: b) z := by
  induction a generalizing x with
  | nil => exact ⟨p, q⟩
  | cons v vs ih =>
    rw [Walk] at p
    exact ⟨p.1, ih p.2⟩

/-- The list contains available internal vertices, including both unused
mates if there are two. The last indices count double and single pairs. -/
inductive Turn (G : V → V → Prop) (x y : V) : List V → Nat → Nat → Prop where
  | plain (v : V) (a : G x v) (b : G v y) : Turn G x y [v] 0 0
  | shortcut (v : V) (a : G x v) (b : G v y) (c : G x y) :
      Turn G x y [v] 1 0
  | left (v l : V) (a : G x v) (b : G v y) (c : G x l) (d : G l v) :
      Turn G x y [l,v] 0 1
  | right (v r : V) (a : G x v) (b : G v y) (c : G v r) (d : G r y) :
      Turn G x y [v,r] 0 1
  | both (v l r : V) (a : G x v) (b : G v y)
      (c : G x l) (d : G l v) (e : G v r) (f : G r y) :
      Turn G x y [l,v,r] 0 2

def Window (G : V → V → Prop) (x y : V) (bag : List V) (lo hi : Nat) : Prop :=
  lo ≤ hi ∧ ∀ t, lo ≤ t → t ≤ hi →
    ∃ xs, xs.Sublist bag ∧ Walk G x xs y ∧ xs.length + 1 = t

theorem turn_window {bag : List V} {s u : Nat} (p : Turn G x y bag s u) :
    s ≤ 1 ∧ Window G x y bag (2 - s) (2 + u) := by
  cases p with
  | plain v a b =>
    refine ⟨by omega, by omega, fun t l h => ?_⟩
    exact ⟨[v], .refl _, ⟨a,b⟩, by simp; omega⟩
  | shortcut v a b c =>
    refine ⟨by omega, by omega, fun t l h => ?_⟩
    by_cases h1 : t = 1
    · exact ⟨[], .cons _ (.refl _), c, by simp [h1]⟩
    · exact ⟨[v], .refl _, ⟨a,b⟩, by simp; omega⟩
  | left v w a b c d =>
    refine ⟨by omega, by omega, fun t l h => ?_⟩
    by_cases h2 : t = 2
    · exact ⟨[v], .cons _ (.refl _), ⟨a,b⟩, by simp [h2]⟩
    · exact ⟨[w,v], .refl _, ⟨c,d,b⟩, by simp; omega⟩
  | right v w a b c d =>
    refine ⟨by omega, by omega, fun t l h => ?_⟩
    by_cases h2 : t = 2
    · exact ⟨[v], .cons₂ _ (.cons _ (.refl _)), ⟨a,b⟩, by simp [h2]⟩
    · exact ⟨[v,w], .refl _, ⟨a,c,d⟩, by simp; omega⟩
  | both v w r a b c d e f =>
    refine ⟨by omega, by omega, fun t l h => ?_⟩
    by_cases h2 : t = 2
    · exact ⟨[v], .cons _ (.cons₂ _ (.cons _ (.refl _))), ⟨a,b⟩, by simp [h2]⟩
    by_cases h3 : t = 3
    · exact ⟨[v,r], .cons _ (.refl _), ⟨a,e,f⟩, by simp [h3]⟩
    · exact ⟨[w,v,r], .refl _, ⟨c,d,e,f⟩, by simp; omega⟩

theorem add_window {a b : List V} {l h l' h' : Nat}
    (p : Window G x y a l h) (q : Window G y z b l' h') :
    Window G x z (a ++ y :: b) (l+l') (h+h') := by
  obtain ⟨hp,p⟩ := p
  obtain ⟨hq,q⟩ := q
  refine ⟨by omega, fun t tl th => ?_⟩
  let i := min h (t-l')
  obtain ⟨xs, xa, xp, xl⟩ := p i (by unfold i; omega) (by unfold i; omega)
  obtain ⟨ys, ya, yp, yl⟩ := q (t-i) (by unfold i; omega) (by unfold i; omega)
  refine ⟨xs ++ y :: ys, xa.append (.cons₂ _ ya), glue xp yp, ?_⟩
  simp only [List.length_append, List.length_cons]
  unfold i at *
  omega

inductive Strip (G : V → V → Prop) :
    V → V → List V → Nat → Nat → Nat → Prop where
  | single {x y bag s u} (p : Turn G x y bag s u) : Strip G x y bag 1 s u
  | join {x y z a b r s u r' s' u'}
      (p : Strip G x y a r s u) (q : Strip G y z b r' s' u') :
      Strip G x z (a ++ y :: b) (r+r') (s+s') (u+u')

theorem strip_window {bag : List V} {r s u : Nat} (p : Strip G x y bag r s u) :
    s ≤ r ∧ Window G x y bag (2*r-s) (2*r+u) := by
  induction p with
  | single t => exact turn_window t
  | join _ _ ih jh =>
    obtain ⟨a,p⟩ := ih
    obtain ⟨b,q⟩ := jh
    refine ⟨by omega, ?_⟩
    have w := add_window p q
    obtain ⟨m,v⟩ := w
    exact ⟨by omega, fun t l h => v t (by omega) (by omega)⟩

/-- The local graph hypotheses give a *simple* closed walk of each length.
The no-repetition hypothesis is on the single list of all available vertices,
before making any choices. -/
theorem simple_lift {bag : List V} {r s u t : Nat}
    (p : Strip G x x bag r s u) (nd : (x :: bag).Nodup)
    (hr : 3 ≤ r) (lo : 2*r - s ≤ t) (hi : t ≤ 2*r + u) : Cycle G t := by
  obtain ⟨hs,_,ways⟩ := strip_window p
  obtain ⟨xs,sub,path,len⟩ := ways t lo hi
  exact ⟨by omega,x,xs,path,(sub.cons₂ x).nodup nd,len⟩

end EG
