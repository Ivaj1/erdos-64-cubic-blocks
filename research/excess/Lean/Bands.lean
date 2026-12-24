import Lift
namespace EG
variable {V : Type} {G : V → V → Prop}

/-- A partial matching extends to an involution by fixing every unused point. -/
theorem nodup_mates {mate : V → V} (rev : ∀ x, mate (mate x) = x)
    {l : List V} (h : l.Nodup) : (l.map mate).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_,ih nd⟩
    intro hx
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp hx
    have e := congrArg mate eq
    rw [rev,rev] at e
    exact no (e ▸ hy)

/-- The list of all optional insertions has no collisions, either internally
or with the original cycle. The singles are listed in their original order. -/
theorem reserved {mate : V → V} (rev : ∀ x, mate (mate x) = x)
    {old one all : List V} (nd : old.Nodup) (sub : one.Sublist old)
    (off : ∀ x ∈ one, mate x ∉ old)
    (order : (old ++ one.map mate).Perm all) : all.Nodup := by
  apply order.nodup
  refine List.nodup_append.mpr ⟨nd, nodup_mates rev (sub.nodup nd), ?_⟩
  intro x hx y hy hxy
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp hy
  exact off z hz ((eq.trans hxy.symm).symm ▸ hx)

/-- Local turn data from traversing one auxiliary cycle. The record does not
assume any realized cycle lengths. c counts the unpaired edges of that cycle. -/
structure Route (G : V → V → Prop) (b : Nat) where
  start : V
  bag : List V
  r : Nat
  s : Nat
  u : Nat
  c : Nat
  shape : Strip G start start bag r s u
  old : List V
  single : List V
  mate : V → V
  reverse : ∀ x, mate (mate x) = x
  simple : old.Nodup
  subseq : single.Sublist old
  off : ∀ x ∈ single, mate x ∉ old
  order : (old ++ single.map mate).Perm (start :: bag)
  enough : 3 ≤ r
  count : 2*s+u+c = r
  loose : c ≤ b

variable {b B S X Y P : Nat}
def Route.lo (p : Route G b) : Nat := 2*p.r - p.s
def Route.hi (p : Route G b) : Nat := 2*p.r + p.u

theorem Route.interval (p : Route G b) (l : p.lo ≤ P) (h : P ≤ p.hi) : Cycle G P :=
  simple_lift p.shape (reserved p.reverse p.simple p.subseq p.off p.order) p.enough l h

theorem Route.ratio (p : Route G b) : 3*p.hi + 2*b ≥ 4*p.lo := by
  have := p.count
  have := p.loose
  unfold Route.hi Route.lo
  omega

def Avoids (G : V → V → Prop) : Prop := ∀ k : Nat, 2 ≤ k → ¬ Cycle G (2^k)

/-- This is the forbidden band including both endpoints, without division. -/
def Band (S X Y : Nat) : Prop :=
  ∃ k : Nat, 2 ≤ k ∧ 4*X + 3*2^k + 4*S ≤ 4*Y ∧ Y+S ≤ X+2^k

/-- Either the two marks lie in one block, or their distance and the lower
endpoint have exactly the same middle contribution. -/
def Encounter (G : V → V → Prop) (B b X Y : Nat) : Prop :=
  Y ≤ X + 2*B ∨
  ∃ (p : Route G b) (mid ends marks : Nat), ends ≤ 4*B ∧ marks ≤ 4*B ∧
      p.lo = mid + ends ∧ Y = X + mid + marks

theorem distance_exclusion (avoid : Avoids G) (buffer : 8*B + b ≤ 2*S)
    (w : Encounter G B b X Y) : ¬ Band S X Y := by
  rintro ⟨k,hk,l,h⟩
  have pk : 0 < 2^k := Nat.pow_pos (by omega)
  rcases w with close | ⟨p,mid,ends,marks,he,hm,hl,hy⟩
  · omega
  · have ratio := p.ratio
    apply avoid k hk
    exact p.interval (by omega) (by omega)

end EG
