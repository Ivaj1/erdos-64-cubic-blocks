import Incidence
namespace EG
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {N : V → Finset V} {x y : V}

def Paired (N : V → Finset V) (x y : V) : Prop :=
  x ∈ leaves N ∧ y ∈ leaves N ∧ y ∈ N x

theorem Paired.flip (H : Critical N) (p : Paired N x y) : Paired N y x :=
  ⟨p.2.1,p.1,H.sym p.2.2⟩

theorem leaf_unique (H : Critical N) (p : Paired N x y) {z : V}
    (hz : z ∈ N x) (lz : z ∈ low N) : z = y := by
  have cy := (mem_filter.mp p.2.1).1
  obtain ⟨xl,d⟩ := mem_filter.mp p.1
  have s := low_count H x
  have c := (mem_filter.mp xl).2
  have small : (N x ∩ low N).card ≤ 1 := by omega
  exact card_le_one.mp small z (mem_inter.mpr ⟨hz,lz⟩) y (mem_inter.mpr ⟨p.2.2,cy⟩)

theorem leaf_high (H : Critical N) (p : Paired N x y) :
    ∀ z ∈ N x, z ≠ y → 4 ≤ (N z).card := by
  intro z hz ne
  have m := H.min z
  by_contra! h
  exact ne (leaf_unique H p hz (mem_filter.mpr ⟨mem_univ _,by omega⟩))

theorem pair_center (H : Critical N) (av : Avoids (adj N)) (p : Paired N x y) :
    ∃! z, z ∈ N x ∧ z ∈ N y ∧ 4 ≤ (N z).card := by
  have xy : x ≠ y := fun e => H.simple x (e.symm ▸ p.2.2)
  obtain ⟨z,hz⟩ := leaves_meet H p.2.2 (leaf_high H p) (leaf_high H (p.flip H))
  exact ⟨z,hz,fun _ hw => unique_common H xy av hw.1 hw.2.1 hz.1 hz.2.1⟩

noncomputable def partner (N : V → Finset V) (x : V) : V := by
  classical
  exact if h : ∃ y, Paired N x y then Classical.choose h else x

theorem partner_eq (H : Critical N) (p : Paired N x y) : partner N x = y := by
  have h : ∃ y, Paired N x y := ⟨y,p⟩
  rw [partner,dif_pos h]
  have q := Classical.choose_spec h
  exact leaf_unique H p q.2.2 (mem_filter.mp q.2.1).1

theorem partner_reverse (H : Critical N) (x : V) : partner N (partner N x) = x := by
  by_cases h : ∃ y, Paired N x y
  · obtain ⟨y,p⟩ := h
    rw [partner_eq H p,partner_eq H (p.flip H)]
  · have eq : partner N x = x := by rw [partner,dif_neg h]
    rw [eq,eq]

theorem unpaired_iff (H : Critical N) (hx : x ∈ leaves N) :
    x ∈ loose N ↔ partner N x = x := by
  constructor
  · intro hit
    have h : ¬ ∃ y, Paired N x y := by
      rintro ⟨y,_,ly,hy⟩
      have hh := (mem_filter.mp hit).2
      have mem : y ∈ N x ∩ leaves N := mem_inter.mpr ⟨hy,ly⟩
      rw [hh] at mem
      exact notMem_empty _ mem
    rw [partner,dif_neg h]
  · intro eq
    refine mem_filter.mpr ⟨hx,eq_empty_iff_forall_notMem.mpr ?_⟩
    intro y hit
    obtain ⟨hy,ly⟩ := mem_inter.mp hit
    have e : y = x := (partner_eq H ⟨hx,ly,hy⟩).symm.trans eq
    exact H.simple x (e ▸ hy)

end EG
