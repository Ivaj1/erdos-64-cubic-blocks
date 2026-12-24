import Reach

namespace Rail
open Finset
variable {R : Type} {S : System R} {r x y z : R} {s i j t : ℕ}

theorem single_flip (si : s ≤ i) (e : S.link (i+1) y z) (ny : y ≠ r) (nz : z ≠ r)
    (g : Grade S r s x (i+1) y = 1) :
    Reach S r s x (i+1) y 0 ↔ ¬ Reach S r s x (i+1) z 0 := by
  have eq := grade_rung (x:=x) si e ny nz
  have a : Reach S r s x (i+1) y 0 ↔ Reach S r s x (i+1) z 1 :=
    ⟨fun p => p.cross si e nz,fun p => p.cross si (S.flip e) ny⟩
  rw [eq] at g
  rw [a]
  unfold Grade at g
  split_ifs at g <;> grind

/-- In a strip with a fixed two-colouring the endpoint colour determines
the parity even for arbitrary lifetimes. -/
theorem route_colour (u : R → Bool) (col : ∀ i y z, S.link i y z → u y ≠ u z)
    {c : ℕ} (p : Trip S r s x t y c) : (u x = u y ↔ c%2=0) := by
  induction p with
  | first => simp
  | wait _ _ ih => exact ih
  | @use t v y c _ e _ ih =>
    have diff := col _ _ _ e
    cases hx : u x <;> cases hv : u v <;> cases hy : u y <;> simp_all <;> omega

theorem unreachable (u : R → Bool) (col : ∀ i y z, S.link i y z → u y ≠ u z)
    (lo : S.link 0 r x) (hi : S.link (t+1) y r)
    (no : ¬ Reach S r s x t y 0) (jt : j ≤ t) : Grade S r s x j y = 0 := by
  have eq : u x = u y := by
    have a := col _ _ _ lo
    have b := col _ _ _ hi
    cases hx : u x <;> cases hy : u y <;> cases hr : u r <;> simp_all
  have empty (q : ℕ) : ¬ Reach S r s x j y q := by
    intro reached
    obtain ⟨c,p,_⟩ := reached
    have e := (route_colour u col p).mp eq
    exact no ((show Reach S r s x j y 0 from ⟨_,p,e⟩).later jt
      (S.interval jt (by omega) p.last.2.1 (S.ends hi).1))
  simp [Grade, empty]

/-- A global pair of cut positions for the whole time interval. -/
theorem phases (sx : S.on s x) (nx : x ≠ r) (tx : S.on t x)
    (sy : S.on s y) (ty : S.on t y) (st : s ≤ t)
    (no : ¬ Reach S r s x t y 0) :
    ∃ L H, s ≤ L ∧ L ≤ H ∧ H ≤ t+1 ∧
      ∀ j, s ≤ j → j ≤ t →
        (j < L → Grade S r s x j y = 0 ∧ 1 ≤ Grade S r s x j x) ∧
        (L ≤ j → j < H → Grade S r s x j y = 1 ∧ Grade S r s x j x = 1) ∧
        (H ≤ j → Grade S r s x j y < 2 ∧ Grade S r s x j x = 2) := by
  classical
  have cut (v : R) (a : S.on s v) (b : S.on t v) (d : ℕ) :
      ∃ L, s ≤ L ∧ L ≤ t+1 ∧
          ∀ j, s ≤ j → j ≤ t → (L ≤ j ↔ d ≤ Grade S r s x j v) := by
    have em : ∃ j, s ≤ j ∧ (t < j ∨ d ≤ Grade S r s x j v) :=
      ⟨t+1,by omega,.inl (by omega)⟩
    let L := Nat.find em
    obtain ⟨sl,hs⟩ := Nat.find_spec em
    have upper : L ≤ t+1 := Nat.find_min' em ⟨by omega,.inl (by omega)⟩
    refine ⟨L,sl,upper,fun j sj jt => ⟨fun h => ?_,fun h => Nat.find_min' em ⟨sj,.inr h⟩⟩⟩
    have ge := hs.resolve_left (not_lt.mpr (h.trans jt))
    exact ge.trans (grade_mono h (S.interval sj jt a b))
  obtain ⟨L,sl,lt,left⟩ := cut y sy ty 1
  obtain ⟨F,sf,ft,full⟩ := cut x sx tx 2
  refine ⟨L,max L F,sl,by omega,by omega,?_⟩
  intro j sj jt
  have yes : Reach S r s x j x 0 :=
    ⟨0,(Trip.first sx nx).straight sj (S.interval sj jt sx tx),rfl⟩
  have neg : ¬ Reach S r s x j y 0 := fun p => no (p.later jt ty)
  have gx : 1 ≤ Grade S r s x j x ∧ Grade S r s x j x ≤ 2 := by
    unfold Grade
    split_ifs <;> grind
  have gy : Grade S r s x j y ≤ 1 := by
    unfold Grade
    split_ifs <;> grind
  have xl := full j sj jt
  have yl := left j sj jt
  omega

/-- A change of the root's side forces a change of both cardinalities
of the sets of nonroot labels. The last hypothesis counts a live
transition twice and an arrival or departure once. -/
theorem root_charge {a b c d v u : ℕ} (fa : a%2 ≠ c%2)
    (fb : b%2 ≠ d%2) (variation : (a-c)+(c-a)+(b-d)+(d-b) ≤ 2*v+u) :
    2 ≤ 2*v+u := by omega

/-- A persistent root with persistent partners on both boundaries. -/
theorem choose_root {P U : Finset R} (sub : P ⊆ U) (many : U.card < 2*P.card)
    (A B : R → R) (ma : ∀ x ∈ P, A x ∈ U) (mb : ∀ x ∈ P, B x ∈ U)
    (ia : ∀ x ∈ P, A (A x) = x) (ib : ∀ x ∈ P, B (B x) = x)
    (share : ∀ x ∈ P, ∀ y ∈ P, A x = B y → A x ∈ P) :
    ∃ r ∈ P, A r ∈ P ∧ B r ∈ P := by
  classical
  by_contra! bad
  let f := fun r => if A r ∈ P then B r else A r
  have mem (r) (hr : r ∈ P) : f r ∈ U \ P := by
    unfold f
    split
    · exact mem_sdiff.mpr ⟨mb r hr,bad r hr ‹_›⟩
    · exact mem_sdiff.mpr ⟨ma r hr,‹_›⟩
  have inj : Set.InjOn f ↑P := by
    intro x hx y hy eq
    have out := (mem_sdiff.mp (mem x hx)).2
    unfold f at eq out
    split_ifs at eq out
    · exact (ib x hx).symm.trans ((congrArg B eq).trans (ib y hy))
    · exact (out (eq.symm ▸ share y hy x hx eq.symm)).elim
    · exact (out (share x hx y hy eq)).elim
    · exact (ia x hx).symm.trans ((congrArg A eq).trans (ia y hy))
  have ub : P.card ≤ (U \ P).card := card_le_card_of_injOn f mem inj
  rw [card_sdiff_of_subset sub] at ub
  omega
end Rail
