import Blocks
import Incidence
namespace EG
open Finset
variable {V : Type} [DecidableEq V] {J : V → Finset V}

def bit (J : V → Finset V) (x y : V) : ℕ := if y ∈ J x then 1 else 0
def arcs (J : V → Finset V) (W : Finset V) := ∑ x ∈ W, ∑ y ∈ W, bit J x y

theorem row_sum (W : Finset V) (x : V) :
    (∑ y ∈ W, bit J x y) = (J x ∩ W).card := by
  rw [inter_comm, ← filter_mem_eq_inter,card_filter]
  rfl

theorem bit_symm (s : ∀ x y, y ∈ J x → x ∈ J y) (x y : V) :
    bit J y x = bit J x y := by
  simp only [bit, show x ∈ J y ↔ y ∈ J x from ⟨s y x,s x y⟩]

theorem cut_arcs (s : ∀ x y, y ∈ J x → x ∈ J y) (f : ∀ x, x ∉ J x)
    {W : Finset V} {x : V} (hx : x ∈ W) :
    arcs J W = arcs J (W.erase x) + 2*(J x ∩ W).card := by
  have col : (∑ y ∈ W.erase x, bit J y x) = (J x ∩ W).card := by
    calc
      _ = ∑ y ∈ W.erase x, bit J x y := sum_congr rfl fun y _ => bit_symm s x y
      _ = _ := by
        rw [← row_sum,← sum_erase_add W (bit J x) hx]
        simp [bit,f x]
  have step : ∀ u, (∑ v ∈ W, bit J u v) =
      (∑ v ∈ W.erase x, bit J u v) + bit J u x :=
    fun u => (sum_erase_add W (bit J u) hx).symm
  unfold arcs
  conv => lhs; rw [← sum_erase_add W _ hx]
  conv => lhs; lhs; arg 2; ext u; rw [step u]
  rw [sum_add_distrib,col,row_sum]
  omega

theorem no_square {a b c d : V} (av : Avoids (adj J))
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    bit J a b + bit J b c + bit J c d + bit J d a ≤ 3 := by
  by_contra! h
  unfold bit at h
  have x : b ∈ J a := by split_ifs at h <;> first | assumption | omega
  have y : c ∈ J b := by split_ifs at h <;> first | assumption | omega
  have z : d ∈ J c := by split_ifs at h <;> first | assumption | omega
  have w : a ∈ J d := by split_ifs at h <;> first | assumption | omega
  apply av 2 (by omega)
  exact ⟨by norm_num,a,[b,c,d],⟨x,y,z,w⟩,by simp [ab,ac,ad,bc,bd,cd],rfl⟩

theorem four_case (s : ∀ x y, y ∈ J x → x ∈ J y) (f : ∀ x, x ∉ J x)
    (av : Avoids (adj J)) {W : Finset V} (h : W.card = 4) :
    ∃ e, Trace W.card e ∧ arcs J W = 2*e := by
  rw [h]
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := card_eq_four.mp h
  have u := no_square av ab ac ad bc bd cd
  have v := no_square av ab ad ac bd bc cd.symm
  have w := no_square av ac ab ad bc.symm cd bd
  rw [bit_symm s a d] at u
  rw [bit_symm s c d,bit_symm s a c] at v
  rw [bit_symm s b c,bit_symm s a d] at w
  refine ⟨_,Trace.four u v w,?_⟩
  have zero (x : V) : bit J x x = 0 := by simp [bit, f x]
  simp [arcs, sum_insert,ab,ac,ad,bc,bd,cd,zero,bit_symm s a b,bit_symm s a c,
    bit_symm s a d,bit_symm s b c,bit_symm s b d,bit_symm s c d]
  omega

variable [Fintype V] {N : V → Finset V}
/-- Produces the deletion trace for any subgraph J of the auxiliary graph
on any nonempty subset of its high vertices. -/
theorem make_trace (H : Critical N) (solved : SmallerSolved V)
    (av : Avoids (adj N)) (s : ∀ x y, y ∈ J x → x ∈ J y)
    (sub : ∀ x, J x ⊆ aux N x) (W : Finset V)
    (hw : W ⊆ high N) (ne : W.Nonempty) :
    ∃ e, Trace W.card e ∧ arcs J W = 2*e := by
  have f (x : V) : x ∉ J x := fun h => (mem_filter.mp (sub x h)).2.2.1 rfl
  have avoid : Avoids (adj J) := ((subdivision H).transfer av).sub (fun u _ h => sub u h)
  induction W using Finset.strongInductionOn
  rename_i W ih
  by_cases four : W.card = 4
  · exact four_case s f avoid four
  obtain ⟨x,hx,hdeg⟩ := auxiliary_degenerate H solved av W hw ne
  have less : J x ∩ W ⊆ aux N x ∩ W :=
    fun _ hz => mem_inter.mpr ⟨sub x (mem_inter.mp hz).1,(mem_inter.mp hz).2⟩
  have le : (J x ∩ W).card ≤ 2 := (card_le_card less).trans hdeg
  have deg : (J x ∩ W).card ≤ (W.erase x).card := by
    apply card_le_card
    intro y hy
    exact mem_erase.mpr ⟨fun e => f x (e ▸ (mem_inter.mp hy).1),(mem_inter.mp hy).2⟩
  have n := card_erase_add_one hx
  have step := cut_arcs s f hx
  by_cases zero : (W.erase x).card = 0
  · have ar : arcs J (W.erase x) = 0 := by rw [card_eq_zero.mp zero]; simp [arcs]
    refine ⟨0, ?_, by omega⟩
    rw [← n,zero]
    exact .one
  have z := erase_ssubset hx
  obtain ⟨e,t,eq⟩ := ih _ z ((erase_subset _ _).trans hw) (card_pos.mp (by omega))
  refine ⟨e+(J x ∩ W).card,?_,by omega⟩
  rw [← n]
  by_cases sm : (W.erase x).card < 4
  · generalize (W.erase x).card = q at t sm n zero deg ⊢
    cases t with
    | one => exact Trace.two (by omega)
    | two cap => exact Trace.three (by omega)
    | three => omega
    | four => omega
    | step => omega
  · exact Trace.step (by omega) t le

end EG
