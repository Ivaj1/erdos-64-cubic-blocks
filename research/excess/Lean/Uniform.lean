import GraphBound
namespace EG
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {N : V → Finset V}

omit [Fintype V] in
theorem handshake (H : Critical N) (W : Finset V) : ∃ m, arcs N W = 2*m := by
  induction W using Finset.strongInductionOn
  rename_i W ih
  by_cases he : W = ∅
  · exact ⟨0,by simp [he,arcs]⟩
  obtain ⟨x,hx⟩ := nonempty_of_ne_empty he
  obtain ⟨k,hk⟩ := ih _ (erase_ssubset hx)
  refine ⟨k+(N x ∩ W).card,?_⟩
  rw [cut_arcs (fun _ _ h => H.sym h) H.simple hx, hk]
  omega

theorem odd_excluded (H : Critical N)
    (eq : (∑ x ∈ high N, (N x).card) = 4*(high N).card)
    (odd : (low N).card = 2*(high N).card+3) : False := by
  obtain ⟨k,hk⟩ := handshake H univ
  have total : (∑ x ∈ univ, (N x).card) = 2*k := by
    rw [← hk]
    unfold arcs
    apply sum_congr rfl
    intro x _
    rw [row_sum,inter_univ]
  have rest : univ \ high N = low N := by
    ext x
    have := H.min x
    simp [high,low]
    omega
  have lo : (∑ x ∈ low N, (N x).card) = (low N).card * 3 :=
    sum_const_nat fun _ hx => (mem_filter.mp hx).2
  have split := sum_sdiff (f:=fun x => (N x).card) (subset_univ (high N))
  rw [rest,lo,eq,total] at split
  omega

/-- Even for just two or three high vertices the equality d=3
would make the sum of degrees odd. -/
theorem two_high (H : Critical N) (solved : SmallerSolved V)
    (av : Avoids (adj N)) (h : 2 ≤ (high N).card) :
    2*Fintype.card V + 4 ≤ 3*(low N).card := by
  obtain ⟨e,t,cap⟩ := aux_trace H solved av (card_pos.mp (by omega))
  have small := (sparse t).1 h
  have b := budget H av
  have l := spare H
  have n := split_vertices H
  have total := between H
  by_contra! bad
  exact odd_excluded H (by omega) (by omega)

theorem one_high_size (H : Critical N) (av : Avoids (adj N))
    {x : V} (hx : x ∈ high N) : 7 ≤ Fintype.card V := by
  have large := (mem_filter.mp hx).2
  have outside : ∀ z : V, x ≠ z → 2 ≤ (N z \ N x).card := by
    intro z xz
    have inter : (N z ∩ N x).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨az,ax⟩ := mem_inter.mp ha
      obtain ⟨bz,bx⟩ := mem_inter.mp hb
      exact unique_common H xz av ax az bx bz
    have s := card_sdiff_add_card_inter (N z) (N x)
    have m := H.min z
    omega
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (N x).card by omega)
  have xy : x ≠ y := by rintro rfl; exact H.simple x hy
  have out := outside y xy
  have choice : ∃ z ∈ N y \ N x, x ≠ z := by
    by_contra! h
    have single : (N y \ N x).card ≤ 1 :=
      card_le_one.mpr fun a ha b hb => (h a ha).symm.trans (h b hb)
    omega
  obtain ⟨z,hz,xz⟩ := choice
  have z0 := outside z xz
  have sub : N z \ N x ⊆ univ \ N x :=
    fun u hu => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hu).2⟩
  have lt : (N z \ N x).card < (univ \ N x).card := by
    apply card_lt_card
    exact (ssubset_iff_of_subset sub).mpr
      ⟨z,mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hz).2⟩,
        fun e => H.simple z (mem_sdiff.mp e).1⟩
  have all := card_sdiff_add_card_eq_card (subset_univ (N x))
  rw [card_univ] at all
  omega

theorem at_least_four [Nonempty V] (H : Critical N) : 4 ≤ Fintype.card V := by
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  have lt := card_lt_card ((ssubset_iff_of_subset (subset_univ (N x))).mpr
    ⟨x,mem_univ _,H.simple x⟩)
  rw [card_univ] at lt
  have := H.min x
  omega

/-- No path-data hypotheses. Covers the cases of zero or one high vertex too. -/
theorem uniform_four [Nonempty V] (H : Critical N) (solved : SmallerSolved V)
    (av : Avoids (adj N)) : 2*Fintype.card V + 4 ≤ 3*(low N).card := by
  have n := split_vertices H
  by_cases h : 2 ≤ (high N).card
  · exact two_high H solved av h
  by_cases p : 0 < (high N).card
  · obtain ⟨x,hx⟩ := card_pos.mp p
    have := one_high_size H av hx
    omega
  · have := at_least_four H
    omega
end EG
