import Blocks
namespace EG
open Finset
variable {V : Type} {G : V → V → Prop} {n l : ℕ}

/-- Explicit interface to the combinatorial construction. The fields supply
the two descriptions of the marks, not their estimated total and not a cycle
of a prescribed length. Vertex count n and cubic count l are parameters.
There is no assertion here that an arbitrary graph has such data. -/
structure Ledger (G : V → V → Prop) (n l : ℕ) where
  h : ℕ
  a₀ : ℕ
  a₁ : ℕ
  a₂ : ℕ
  extra : ℕ
  order : n = l+h
  split : l = a₀+a₁+a₂
  sides : 4*h+extra = a₁+2*a₂
  b : ℕ
  unpaired : b ≤ 2*a₁ + 3*a₀
  K : ℕ
  B : ℕ
  positive : 0 < B
  trim : Trimming h K B a₁
  I : Finset ℕ
  W : ℕ → ℕ
  E : ℕ → Finset ℕ
  totals : Totals h K I.card (∑ i ∈ I, W i)
  small : ∀ i ∈ I, ∀ x ∈ E i, x < W i
  meet : ∀ i ∈ I, ∀ x ∈ E i, ∀ y ∈ E i, x < y → Encounter G B b x y
  L : Finset ℕ
  D : ℕ → Block K
  partition : ∑ i ∈ L, (D i).size = h
  ceiling : L.card * B ≤ h+B
  double_count : (∑ i ∈ I, (E i).card) = ∑ i ∈ L, (D i).value

theorem ledger_bound (avoid : Avoids G) (T : Ledger G n l) :
    (2:ℝ)*n/3 + (n:ℝ)^eta/30 ≤ (l:ℝ) := by
  let d := l - 2*T.h
  have ord := T.order
  have inc := T.sides
  have spl := T.split
  have bp := T.positive
  obtain ⟨kb,ba⟩ := trimmed T.trim
  have dpos : 0 < d := by unfold d; omega
  have bal : 3*l = 2*n+d := by unfold d; omega
  have size : n = 3*T.h+d := by omega
  have cost : 8*T.B+T.b ≤ 20*d := by have := T.unpaired; omega
  have a1 : T.a₁ ≤ 2*d := by omega
  apply excess _ dpos bal
  by_cases big : 100*T.B ≤ T.h
  · have low := mass_lower kb big T.D T.partition T.ceiling T.double_count
    have count := pairs_upper T.totals (kb.trans (ba.trans a1))
    exact tight_count dpos size low
      (pack_sum avoid bp cost count.1 count.2 T.small T.meet)
  · exact short_count dpos (by omega)

theorem few_high (pos : 0 < n) (small : n = l ∨ (n = l+1 ∧ 4 ≤ l)) :
    (2:ℝ)*n/3 + (n:ℝ)^eta/30 ≤ (l:ℝ) := by
  have hp : 0 < 3*l-2*n := by omega
  exact excess (short_count hp (by omega)) hp (by omega)

/-- Conditional counting theorem. The second branch gives an explicit
power-of-two simple cycle in the same graph relation G. -/
theorem certificate_dichotomy (T : Ledger G n l) :
    (2:ℝ)*n/3 + (n:ℝ)^eta/30 ≤ (l:ℝ) ∨ ∃ k : ℕ, 2 ≤ k ∧ Cycle G (2^k) := by
  by_cases a : Avoids G
  · exact Or.inl (ledger_bound a T)
  · unfold Avoids at a
    push Not at a
    exact Or.inr a

end EG
