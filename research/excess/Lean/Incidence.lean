import Auxiliary
import Counting
namespace EG
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {N : V → Finset V}
def load (N : V → Finset V) (x : V) := (N x ∩ high N).card
def leaves (N : V → Finset V) := (low N).filter (fun x => load N x = 2)
def loose (N : V → Finset V) := (leaves N).filter (fun x => N x ∩ leaves N = ∅)
def slack (N : V → Finset V) := ∑ x ∈ low N, (2-load N x)
def deficit (N : V → Finset V) := ∑ x ∈ high N, (4-(aux N x).card)

theorem split_vertices (H : Critical N) : Fintype.card V = (low N).card + (high N).card := by
  have eq : univ \ high N = low N := by
    ext x
    have := H.min x
    simp [high,low]
    omega
  have h := card_sdiff_add_card_eq_card (subset_univ (high N))
  rw [eq,card_univ] at h
  exact h.symm

theorem low_count (H : Critical N) (x : V) :
    (N x ∩ low N).card + load N x = (N x).card := by
  have eq : N x \ high N = N x ∩ low N := by
    ext y
    have := H.min y
    simp only [mem_sdiff,high,low,mem_filter,mem_inter,mem_univ,true_and]
    exact and_congr_right fun _ => by omega
  unfold load
  rw [← eq]
  exact card_sdiff_add_card_inter _ _

theorem load_le (H : Critical N) {x : V} (hx : x ∈ low N) : load N x ≤ 2 := by
  have d := (mem_filter.mp hx).2
  have z := low_count H x
  obtain ⟨y,hy,cy⟩ := low_neighbor H x
  have f : 0 < (N x ∩ low N).card :=
    card_pos.mpr ⟨y,mem_inter.mpr ⟨hy,mem_filter.mpr ⟨mem_univ _,cy⟩⟩⟩
  omega

omit [Fintype V] in
theorem incidence (H : Critical N) (S T : Finset V) :
    (∑ x ∈ S, (N x ∩ T).card) = ∑ y ∈ T, (N y ∩ S).card := by
  have one (x : V) (A : Finset V) :
      (N x ∩ A).card = ∑ y ∈ A, if y ∈ N x then (1:ℕ) else 0 := by
    rw [inter_comm, ← filter_mem_eq_inter,card_filter]
  simp only [one]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  simp only [show y ∈ N x ↔ x ∈ N y from ⟨fun h => H.sym h,fun h => H.sym h⟩]

theorem high_only_low (H : Critical N) {x : V} (hx : x ∈ high N) :
    N x ∩ low N = N x := by
  apply inter_eq_left.mpr
  intro y hy
  have min := H.min y
  have t : ¬ 4 ≤ (N y).card := no_high_edge H hy (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

theorem between (H : Critical N) :
    (∑ x ∈ high N, (N x).card) + slack N = 2*(low N).card := by
  have eq : (∑ x ∈ high N, (N x).card) = ∑ y ∈ low N, load N y := by
    apply Eq.trans _ (incidence H (high N) (low N))
    exact sum_congr rfl fun x hx => by rw [high_only_low H hx]
  rw [eq,slack,← sum_add_distrib]
  calc
    _ = ∑ _x ∈ low N, (2:ℕ) := sum_congr rfl fun x hx => by have := load_le H hx; omega
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

theorem spare (H : Critical N) :
    4*(high N).card + slack N ≤ 2*(low N).card := by
  rw [← between H]
  apply Nat.add_le_add_right
  calc
    _ = ∑ _x ∈ high N, (4:ℕ) := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ _ := sum_le_sum fun _ hx => (mem_filter.mp hx).2

theorem true_degree (H : Critical N) (av : Avoids (adj N)) {x : V} (hx : x ∈ high N) :
    (aux N x).card = (N x ∩ leaves N).card := by
  apply card_bij (fun y _ => midpoint N x y)
  · intro y hy
    obtain ⟨hz,eq⟩ := midpoint_spec hy
    have xz : x ∈ N (midpoint N x y) ∩ high N := by rw [eq]; simp
    refine mem_inter.mpr ⟨H.sym (mem_inter.mp xz).1,mem_filter.mpr ⟨hz,?_⟩⟩
    rw [load,eq,card_pair (mem_filter.mp hy).2.2.1]
  · intro y hy v hv equal
    rcases (subdivision H).unique (a:=x) (b:=y) (c:=x) (d:=v) hy hv equal with r|r
    · exact r.2
    · exact ((mem_filter.mp hy).2.2.1 r.2.symm).elim
  · intro z hz
    obtain ⟨zx,leaf⟩ := mem_inter.mp hz
    obtain ⟨lz,dz⟩ := mem_filter.mp leaf
    obtain ⟨u,v,uv,eq⟩ := card_eq_two.mp dz
    have inside : x ∈ ({u,v} : Finset V) := by
      rw [← eq]
      exact mem_inter.mpr ⟨H.sym zx,hx⟩
    have pair : ∃ y, x ≠ y ∧ N z ∩ high N = {x,y} := by
      simp only [mem_insert,mem_singleton] at inside
      rcases inside with e|e
      · exact ⟨v,by rw [e]; exact uv,by rw [e,eq]⟩
      · exact ⟨u,by rw [e]; exact uv.symm,by rw [e,eq,pair_comm]⟩
    obtain ⟨y,xy,p⟩ := pair
    have yz : y ∈ N z ∩ high N := by rw [p]; simp
    have hy : y ∈ aux N x :=
      mem_filter.mpr ⟨(mem_inter.mp yz).2,hx,xy,z,lz,p⟩
    refine ⟨y,hy,?_⟩
    have steps := (subdivision H).step (a:=x) (b:=y) hy
    exact unique_common H xy av steps.1 (H.sym steps.2) zx (H.sym (mem_inter.mp yz).1)

theorem budget (H : Critical N) (av : Avoids (adj N)) : deficit N ≤ slack N := by
  have sd : (∑ x ∈ high N, (aux N x).card) = ∑ z ∈ leaves N, load N z := by
    apply Eq.trans _ (incidence H (high N) (leaves N))
    exact sum_congr rfl fun _ hx => true_degree H av hx
  have left : deficit N + (∑ x ∈ high N, (aux N x).card) ≤
      ∑ x ∈ high N, (N x).card := by
    rw [deficit,← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    have d := (mem_filter.mp hx).2
    have z := card_le_card (inter_subset_left (s₁:=N x) (s₂:=leaves N))
    rw [← true_degree H av hx] at z
    omega
  rw [sd,leaves,sum_filter] at left
  have right : (∑ z ∈ low N, load N z) ≤
      (∑ z ∈ low N, if load N z = 2 then load N z else 0) + slack N := by
    rw [slack,← sum_add_distrib]
    apply sum_le_sum
    intro z hz
    have := load_le H hz
    split <;> omega
  have link : (∑ x ∈ high N, (N x).card) = ∑ z ∈ low N, load N z := by
    apply Eq.trans _ (incidence H (high N) (low N))
    exact sum_congr rfl fun x hx => by rw [high_only_low H hx]
  rw [link] at left
  omega

theorem unpaired_budget (H : Critical N) : (loose N).card ≤ 2*slack N := by
  calc
    _ = ∑ _x ∈ loose N, (1:ℕ) := by simp
    _ ≤ ∑ x ∈ loose N, (N x ∩ low N).card := by
      apply sum_le_sum
      intro x _
      obtain ⟨y,hy,cy⟩ := low_neighbor H x
      exact card_pos.mpr ⟨y,mem_inter.mpr ⟨hy,mem_filter.mpr ⟨mem_univ _,cy⟩⟩⟩
    _ = ∑ z ∈ low N, (N z ∩ loose N).card := incidence H _ _
    _ ≤ _ := by
      rw [slack,mul_sum]
      apply sum_le_sum
      intro z hz
      by_cases l : load N z = 2
      · have eq : N z ∩ loose N = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨xz,hx'⟩ := mem_inter.mp hx
          have hit : z ∈ N x ∩ leaves N :=
            mem_inter.mpr ⟨H.sym xz,mem_filter.mpr ⟨hz,l⟩⟩
          rw [(mem_filter.mp hx').2] at hit
          exact notMem_empty _ hit
        rw [eq,card_empty]
        omega
      · have sub : N z ∩ loose N ⊆ N z ∩ low N := by
          intro x hx
          obtain ⟨xz,xl⟩ := mem_inter.mp hx
          exact mem_inter.mpr ⟨xz,(mem_filter.mp (mem_filter.mp xl).1).1⟩
        have := card_le_card sub
        have := low_count H z
        have := (mem_filter.mp hz).2
        have := load_le H hz
        omega
end EG
