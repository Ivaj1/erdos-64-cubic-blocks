import Fork
namespace Barrier
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

def boundary (G : V → Finset V) (X : Finset V) : ℕ :=
  ∑ x ∈ X, (G x \ X).card

def Expands (G : V → Finset V) : Prop :=
  ∀ X : Finset V, 2*X.card ≤ Fintype.card V → X.card ≤ 20*boundary G X

/-- Works with any embedded subgraph and any near-half cut of it.
The subgraph has a total of at most 2q missing incidences, with at
most q retained edges leaving its lower half. -/
theorem order {G F : V → Finset V} {X W : Finset V} {q : ℕ}
    (full : ∀ x, (G x).card = 3) (exp : Expands G)
    (sub : ∀ x ∈ W, F x ⊆ G x)
    (defects : (∑ x ∈ W, (3-(F x).card)) ≤ 2*q)
    (ss : X ⊆ W) (half : 2*X.card ≤ W.card)
    (gap : W.card ≤ 2*(X.card+q)) (cut : boundary F X ≤ q) :
    W.card ≤ 122*q := by
  have hw := card_le_univ W
  have le := exp X (by omega)
  have small : (∑ x ∈ X, (3-(F x).card)) ≤ 2*q :=
    le_trans (sum_le_sum_of_subset ss) defects
  have bound : boundary G X ≤ boundary F X + ∑ x ∈ X, (3-(F x).card) := by
    unfold boundary
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    have union : (G x \ X) ⊆ (F x \ X) ∪ (G x \ F x) := by
      intro y hy
      obtain ⟨hy,no⟩ := mem_sdiff.mp hy
      by_cases h : y ∈ F x
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h,no⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hy,h⟩)
    have lt := (card_le_card union).trans (card_union_le _ _)
    rw [card_sdiff_of_subset (sub x (ss hx)),full] at lt
    exact lt
  omega

theorem excludes {q m H : ℕ} (q2 : 2 ≤ q) (size : m ≤ 122*q)
    (live : 2*H ≤ m) : H < q^7 ∧ H < q^8 ∧ H < 4096*q^8 := by
  have h := Nat.mul_le_mul_right q (Nat.pow_le_pow_left q2 6)
  rw [← pow_succ] at h
  norm_num at h
  have more : q^7 ≤ q^8 := Nat.pow_le_pow_right (by omega : 0 < q) (by omega)
  omega
end Barrier
