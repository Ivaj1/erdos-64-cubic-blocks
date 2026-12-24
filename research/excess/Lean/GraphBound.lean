import Assemble
import Sparse
namespace EG
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {N : V → Finset V}

theorem aux_trace (H : Critical N) (solved : SmallerSolved V)
    (av : Avoids (adj N)) (ne : (high N).Nonempty) :
    ∃ e, Trace (high N).card e ∧ 4*(high N).card ≤ deficit N + 2*e := by
  obtain ⟨e,t,eq⟩ := make_trace H solved av (J:=aux N)
    (fun _ _ h => aux_symm h) (fun _ => Subset.rfl) (high N) Subset.rfl ne
  refine ⟨e,t,?_⟩
  rw [← eq,arcs,deficit,← sum_add_distrib]
  calc
    _ = ∑ _x ∈ high N, (4:ℕ) := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      have sub : aux N x ⊆ high N := filter_subset _ _
      rw [row_sum,inter_eq_left.mpr sub]
      omega

/-- A graph theorem independent of the existence of any path ledger.
It uses only the degree, minimality, simplicity and avoidance assumptions. -/
theorem four_excess (H : Critical N) (solved : SmallerSolved V)
    (av : Avoids (adj N)) (h : 4 ≤ (high N).card) :
    2*Fintype.card V + 4 ≤ 3*(low N).card := by
  obtain ⟨e,t,cap⟩ := aux_trace H solved av (card_pos.mp (by omega))
  have small := (sparse t).2 h
  have b := budget H av
  have l := spare H
  have n := split_vertices H
  omega

theorem positive_deficit (H : Critical N) (solved : SmallerSolved V)
    (av : Avoids (adj N)) (ne : 0 < (high N).card) : 0 < deficit N := by
  obtain ⟨x,hx,h⟩ := auxiliary_degenerate H solved av (high N) Subset.rfl (card_pos.mp ne)
  have sub : aux N x ⊆ high N := filter_subset _ _
  rw [inter_eq_left.mpr sub] at h
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨x,hx,by omega⟩

/-- The part of the construction not derived from the input graph in Lean.
I indexes same-colour pairs and L indexes blocks. The unpaired count,
block size, vertex counts and original auxiliary degrees are computed
from N. All fields must describe the same marked sets E. -/
structure Layout (N : V → Finset V) where
  K : ℕ
  indeg : V → ℕ
  outdeg : V → ℕ
  outcap : ∀ x ∈ high N, outdeg x ≤ 2
  original : ∀ x ∈ high N, indeg x + outdeg x = (aux N x).card
  paths : K + ∑ x ∈ high N, min (indeg x) 2 = 2*(high N).card
  I : Finset ℕ
  W : ℕ → ℕ
  E : ℕ → Finset ℕ
  totals : Totals (high N).card K I.card (∑ i ∈ I, W i)
  small : ∀ i ∈ I, ∀ x ∈ E i, x < W i
  meet : ∀ i ∈ I, ∀ x ∈ E i, ∀ y ∈ E i, x < y →
    Encounter (adj N) (deficit N) (loose N).card x y
  L : Finset ℕ
  D : ℕ → Block K
  partition : ∑ i ∈ L, (D i).size = (high N).card
  ceiling : L.card * deficit N ≤ (high N).card + deficit N
  double_count : (∑ i ∈ I, (E i).card) = ∑ i ∈ L, (D i).value

theorem layout_trim (T : Layout N) : T.K ≤ deficit N := by
  have first : 2*(high N).card ≤ deficit N + ∑ i ∈ high N, min (T.indeg i) 2 := by
    rw [deficit, ← sum_add_distrib]
    calc
      _ = ∑ _i ∈ high N, (2:ℕ) := by rw [sum_const,smul_eq_mul,mul_comm]
      _ ≤ _ := sum_le_sum fun i hi => by
        have := T.outcap i hi
        have := T.original i hi
        omega
  have := T.paths
  omega

/-- Main conditional theorem. No graph outside the large-high-set branch
needs a layout. All graph-level parameters are actual counts, not inputs. -/
theorem graph_bound [Nonempty V] (H : Critical N) (solved : SmallerSolved V)
    (av : Avoids (adj N))
    (build : 0 < (high N).card → 100*deficit N ≤ (high N).card → Nonempty (Layout N)) :
    (2:ℝ)*(Fintype.card V:ℝ)/3 + (Fintype.card V:ℝ)^eta/30 ≤ ((low N).card:ℝ) := by
  have ord := split_vertices H
  by_cases highpos : 0 < (high N).card
  · have positive := positive_deficit H solved av highpos
    have sp := spare H
    have cb := budget H av
    have ub := unpaired_budget H
    let d := (low N).card - 2*(high N).card
    have pos : 0 < d := by unfold d; omega
    have bal : 3*(low N).card = 2*Fintype.card V+d := by unfold d; omega
    have size : Fintype.card V = 3*(high N).card+d := by omega
    have cost : 8*deficit N + (loose N).card ≤ 20*d := by omega
    have bd : deficit N ≤ 2*d := by omega
    apply excess _ pos bal
    by_cases big : 100*deficit N ≤ (high N).card
    · obtain ⟨T⟩ := build highpos big
      have kb := layout_trim T
      have mass := mass_lower kb big T.D T.partition T.ceiling T.double_count
      have count := pairs_upper T.totals (kb.trans bd)
      exact tight_count pos size mass
        (pack_sum av positive cost count.1 count.2 T.small T.meet)
    · exact short_count pos (by omega)
  · exact few_high Fintype.card_pos (Or.inl (by omega))

end EG
