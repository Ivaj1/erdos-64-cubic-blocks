import Deletion
import Doubling
namespace EG
open Finset
variable {V : Type} {G M : V → V → Prop}
theorem Walk.mono {x y : V} {xs : List V} (p : Walk M x xs y)
    (h : ∀ u v, M u v → G u v) : Walk G x xs y := by
  induction xs generalizing x with
  | nil => exact h x y p
  | cons v vs ih =>
    rw [Walk] at p
    exact ⟨h x v p.1,ih p.2⟩

theorem Avoids.sub (a : Avoids G) (h : ∀ u v, M u v → G u v) : Avoids M := by
  rintro k hk ⟨ge,x,xs,p,nd,eq⟩
  exact a k hk ⟨ge,x,xs,p.mono h,nd,eq⟩

variable [DecidableEq V] [Fintype V]
def adj (N : V → Finset V) (u v : V) := v ∈ N u
def high (N : V → Finset V) := univ.filter (fun x => 4 ≤ (N x).card)
def low (N : V → Finset V) := univ.filter (fun x => (N x).card = 3)
def aux (N : V → Finset V) (u : V) :=
  (high N).filter (fun v => u ∈ high N ∧ u ≠ v ∧
    ∃ z ∈ low N, N z ∩ high N = {u,v})

variable {N : V → Finset V}
omit [DecidableEq V] in
theorem high_low {x : V} (a : x ∈ low N) (b : x ∈ high N) : False := by
  have := (mem_filter.mp a).2
  have := (mem_filter.mp b).2
  omega

theorem aux_symm {u v : V} (e : v ∈ aux N u) : u ∈ aux N v := by
  obtain ⟨vH,uH,n,z,hz,eq⟩ := mem_filter.mp e
  exact mem_filter.mpr ⟨uH,vH,n.symm,z,hz,by rw [eq,pair_comm]⟩

noncomputable def midpoint (N : V → Finset V) (u v : V) : V :=
  if e : v ∈ aux N u then Classical.choose (mem_filter.mp e).2.2.2 else u

theorem midpoint_spec {u v : V} (e : v ∈ aux N u) :
    midpoint N u v ∈ low N ∧ N (midpoint N u v) ∩ high N = {u,v} := by
  unfold midpoint
  rw [dif_pos e]
  exact Classical.choose_spec (mem_filter.mp e).2.2.2

noncomputable def subdivision (H : Critical N) : Once (adj N) (adj (aux N)) where
  mid := midpoint N
  step := by
    intro a b e
    have p := (midpoint_spec e).2
    have aa : a ∈ N (midpoint N a b) ∩ high N := by rw [p]; simp
    have bb : b ∈ N (midpoint N a b) ∩ high N := by rw [p]; simp
    exact ⟨H.sym (mem_inter.mp aa).1,(mem_inter.mp bb).1⟩
  foreign := by
    intro a b c d e f eq
    have hl := (midpoint_spec e).1
    have ch := (mem_filter.mp f).2.1
    exact high_low (eq ▸ hl) ch
  unique := by
    intro a b c d e f eq
    have h : ({a,b} : Finset V) = {c,d} := by
      rw [← (midpoint_spec e).2, ← (midpoint_spec f).2,eq]
    have au : a ∈ ({c,d} : Finset V) := by rw [← h]; simp
    have bu : b ∈ ({c,d} : Finset V) := by rw [← h]; simp
    have ab := (mem_filter.mp e).2.2.1
    simp only [mem_insert,mem_singleton] at au bu
    rcases au with l|l <;> rcases bu with r|r
    · exact (ab (l.trans r.symm)).elim
    · exact Or.inl ⟨l,r⟩
    · exact Or.inr ⟨l,r⟩
    · exact (ab (l.trans r.symm)).elim

/-- Order minimality on a finite ambient type. Every smaller graph can be
represented on a proper subset W, with isolated unused labels. -/
def SmallerSolved (V : Type) [DecidableEq V] : Prop :=
  ∀ (W : Finset V) (F : V → Finset V), W.Nonempty → (∃ x, x ∉ W) →
    (∀ x, x ∉ F x) → (∀ x y, y ∈ F x → x ∈ F y) →
    (∀ x y, y ∈ F x → x ∈ W ∧ y ∈ W) →
    (∀ x ∈ W, 3 ≤ (F x).card) → ¬ Avoids (adj F)

def induced (F : V → Finset V) (W : Finset V) (x : V) :=
  if x ∈ W then F x ∩ W else ∅

omit [Fintype V] in
theorem order_deletion (solved : SmallerSolved V) (av : Avoids (adj N))
    (simpN : ∀ x, x ∉ N x) (symN : ∀ x y, y ∈ N x → x ∈ N y)
    (W : Finset V) (ne : W.Nonempty) (proper : ∃ x, x ∉ W) :
    ∃ x ∈ W, (N x ∩ W).card ≤ 2 := by
  by_contra! bad
  have spec : ∀ x y, y ∈ induced N W x ↔ x ∈ W ∧ y ∈ N x ∧ y ∈ W := by
    intro x y
    by_cases hx : x ∈ W <;> simp [induced,hx]
  apply solved W (induced N W) ne proper
  · intro x hit
    exact simpN x ((spec x x).mp hit).2.1
  · intro x y hit
    obtain ⟨a,b,c⟩ := (spec x y).mp hit
    exact (spec y x).mpr ⟨c,symN x y b,a⟩
  · intro x y hit
    obtain ⟨a,_,c⟩ := (spec x y).mp hit
    exact ⟨a,c⟩
  · intro x hx
    rw [induced,if_pos hx]
    exact bad x hx
  · exact av.sub (fun x y hit => ((spec x y).mp hit).2.1)

/-- A nonempty high set is proper by the one-vertex deletion lemma.
Every induced nonempty subgraph of the high graph has a vertex of degree ≤2. -/
theorem auxiliary_degenerate (H : Critical N) (solved : SmallerSolved V)
    (av : Avoids (adj N)) (W : Finset V) (sub : W ⊆ high N) (ne : W.Nonempty) :
    ∃ x ∈ W, (aux N x ∩ W).card ≤ 2 := by
  obtain ⟨a,ha⟩ := ne
  obtain ⟨y,_,hy⟩ := low_neighbor H a
  have lowY : y ∈ low N := mem_filter.mpr ⟨mem_univ _,hy⟩
  exact order_deletion solved ((subdivision H).transfer av)
    (fun x hx => (mem_filter.mp hx).2.2.1 rfl) (fun _ _ e => aux_symm e)
    W ⟨a,ha⟩ ⟨y,fun hit => high_low lowY (sub hit)⟩

end EG
