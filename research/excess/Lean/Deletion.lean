import Bands
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Card
namespace EG
open Finset
variable {V : Type} [DecidableEq V]
def cut (N : V → Finset V) (u v x : V) : Finset V :=
  if x = u then (N x).erase v else if x = v then (N x).erase u else N x

/-- Local minimality hypotheses: deleting any edge or deleting any nonempty
proper vertex set leaves some remaining vertex below degree three. -/
structure Critical (N : V → Finset V) : Prop where
  sym : ∀ {x y}, x ∈ N y → y ∈ N x
  simple : ∀ x, x ∉ N x
  min : ∀ x, 3 ≤ (N x).card
  ecrit : ∀ u v, v ∈ N u → ∃ x, (cut N u v x).card < 3
  vcrit : ∀ S : Finset V, S.Nonempty → (∃ w, w ∉ S) →
    ∃ x, x ∉ S ∧ (N x \ S).card < 3

variable {N : V → Finset V} {u v : V}
theorem no_high_edge (H : Critical N) (uv : v ∈ N u)
    (hu : 4 ≤ (N u).card) (hv : 4 ≤ (N v).card) : False := by
  obtain ⟨x,hx⟩ := H.ecrit u v uv
  unfold cut at hx
  split at hx
  · subst x
    have := card_erase_add_one uv
    omega
  · split at hx
    · subst x
      have := card_erase_add_one (H.sym uv)
      omega
    · exact (H.min x).not_gt hx

theorem low_neighbor (H : Critical N) (x : V) :
    ∃ y ∈ N x, (N y).card = 3 := by
  have ne : (N x).Nonempty := card_pos.mp (by have := H.min x; omega)
  obtain ⟨z,hz⟩ := ne
  have nz : z ≠ x := by rintro rfl; exact H.simple z hz
  obtain ⟨y,_,hy⟩ := H.vcrit {x} (by simp) ⟨z,by simp [nz]⟩
  rw [sdiff_singleton_eq_erase] at hy
  have lower := H.min y
  by_cases k : x ∈ N y
  · have := card_erase_add_one k
    exact ⟨y, H.sym k, by omega⟩
  · rw [erase_eq_of_notMem k] at hy
    omega

/-- Two adjacent cubic leaves whose other neighbours are high must
have a common high neighbour. This proof also works with larger degrees. -/
theorem leaves_meet (H : Critical N) (uv : v ∈ N u)
    (hu : ∀ x ∈ N u, x ≠ v → 4 ≤ (N x).card)
    (hv : ∀ x ∈ N v, x ≠ u → 4 ≤ (N x).card) :
    ∃ x, x ∈ N u ∧ x ∈ N v ∧ 4 ≤ (N x).card := by
  have ne : u ≠ v := by rintro rfl; exact H.simple u uv
  let D : Finset V := {u,v}
  have dc : D.card = 2 := card_pair ne
  have out : ∃ x, x ∉ D := by
    by_contra! h
    have sub : N u ⊆ D := fun i _ => h i
    have := card_le_card sub
    have := H.min u
    omega
  obtain ⟨x,nx,bad⟩ := H.vcrit D ⟨u,by simp [D]⟩ out
  have xu : x ≠ u := by intro e; exact nx (by simp [D,e])
  have xv : x ≠ v := by intro e; exact nx (by simp [D,e])
  have cnt := card_sdiff_add_card_inter (N x) D
  have touched : (N x ∩ D).Nonempty := by
    apply card_pos.mp
    have := H.min x
    omega
  have high : 4 ≤ (N x).card := by
    obtain ⟨z,hz⟩ := touched
    obtain ⟨xz,dz⟩ := mem_inter.mp hz
    simp only [D,mem_insert,mem_singleton] at dz
    rcases dz with rfl|rfl
    · exact hu x (H.sym xz) xv
    · exact hv x (H.sym xz) xu
  have both : ¬ (N x ∩ D).card ≤ 1 := by omega
  rw [card_le_one] at both
  push Not at both
  obtain ⟨a,ha,b,hb,ab⟩ := both
  obtain ⟨xa,da⟩ := mem_inter.mp ha
  obtain ⟨xb,db⟩ := mem_inter.mp hb
  simp only [D,mem_insert,mem_singleton] at da db
  rcases da with rfl|rfl <;> rcases db with rfl|rfl
  · exact (ab rfl).elim
  · exact ⟨x,H.sym xa,H.sym xb,high⟩
  · exact ⟨x,H.sym xb,H.sym xa,high⟩
  · exact (ab rfl).elim

theorem unique_common (H : Critical N) (uv : u ≠ v)
    (av : Avoids (fun x y => y ∈ N x))
    {a b : V} (au : a ∈ N u) (va : a ∈ N v)
    (bu : b ∈ N u) (vb : b ∈ N v) : a = b := by
  by_contra ab
  have ua : u ≠ a := fun e => H.simple u (e.symm ▸ au)
  have ub : u ≠ b := fun e => H.simple u (e.symm ▸ bu)
  have av' : a ≠ v := fun e => H.simple v (e ▸ va)
  have vbn : v ≠ b := fun e => H.simple v (e.symm ▸ vb)
  apply av 2 (by omega)
  refine ⟨by norm_num, u,[a,v,b],⟨au,H.sym va,vb,H.sym bu⟩,?_,rfl⟩
  simp [ua,uv,ub,av',ab,vbn]

end EG
