import Uniform
import Pairing
import Detours
namespace EG
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {N : V → Finset V}

/-- Degree three is a lower bound. Minimality first in order is imposed
on all graphs on any smaller set. At fixed order we only need minimality
under taking proper spanning subgraphs, a consequence of size minimality. -/
structure Minimal (N : V → Finset V) : Prop where
  sym : ∀ x y, y ∈ N x → x ∈ N y
  simple : ∀ x, x ∉ N x
  mindeg : ∀ x, 3 ≤ (N x).card
  avoid : Avoids (adj N)
  order : SmallerSolved V
  spanning : ∀ F : V → Finset V, (∀ x, F x ⊆ N x) →
    (∃ x y, y ∈ N x ∧ y ∉ F x) → (∀ x y, y ∈ F x → x ∈ F y) →
    (∀ x, 3 ≤ (F x).card) → ¬ Avoids (adj F)

omit [Fintype V] in
theorem cut_spec {u v : V} (uv : u ≠ v) (x y : V) :
    y ∈ cut N u v x ↔ y ∈ N x ∧ ¬(x=u ∧ y=v) ∧ ¬(x=v ∧ y=u) := by
  by_cases xu : x=u
  · subst x
    simp [cut,uv,and_comm]
  by_cases xv : x=v
  · subst x
    simp [cut,uv.symm,and_comm]
  simp [cut,xu,xv]

theorem Minimal.critical (P : Minimal N) : Critical N where
  sym := fun h => P.sym _ _ h
  simple := P.simple
  min := P.mindeg
  ecrit := by
    intro u v edge
    have uv : u ≠ v := by intro h; exact P.simple u (h.symm ▸ edge)
    have sub : ∀ x, cut N u v x ⊆ N x := fun x y h => ((cut_spec uv x y).mp h).1
    have miss : v ∉ cut N u v u := fun h => ((cut_spec uv u v).mp h).2.1 ⟨rfl,rfl⟩
    have sym : ∀ x y, y ∈ cut N u v x → x ∈ cut N u v y := by
      intro x y h
      obtain ⟨a,b,c⟩ := (cut_spec uv x y).mp h
      exact (cut_spec uv y x).mpr ⟨P.sym x y a,fun z => c z.symm,fun z => b z.symm⟩
    by_contra! deg
    exact P.spanning _ sub ⟨u,v,edge,miss⟩ sym deg (P.avoid.sub fun x _ h => sub x h)
  vcrit := by
    intro S ne proper
    obtain ⟨x,hx⟩ := ne
    obtain ⟨y,hy⟩ := proper
    obtain ⟨w,hw,small⟩ := order_deletion P.order P.avoid P.simple P.sym
      (univ \ S) ⟨y,mem_sdiff.mpr ⟨mem_univ _,hy⟩⟩
      ⟨x,fun h => (mem_sdiff.mp h).2 hx⟩
    have eq : N w ∩ (univ \ S) = N w \ S := by ext; simp
    rw [eq] at small
    exact ⟨w,(mem_sdiff.mp hw).2,by omega⟩

/-- The complete, layout-independent structural restriction. -/
theorem minimal_four [Nonempty V] (P : Minimal N) :
    2*Fintype.card V + 4 ≤ 3*(low N).card :=
  uniform_four P.critical P.order P.avoid

/-- The polynomial estimate conditional on the explicit Layout construction. -/
theorem minimal_polynomial [Nonempty V] (P : Minimal N)
    (build : 0 < (high N).card → 100*deficit N ≤ (high N).card → Nonempty (Layout N)) :
    (2:ℝ)*(Fintype.card V:ℝ)/3 + (Fintype.card V:ℝ)^eta/30 ≤ ((low N).card:ℝ) :=
  graph_bound P.critical P.order P.avoid build

end EG
