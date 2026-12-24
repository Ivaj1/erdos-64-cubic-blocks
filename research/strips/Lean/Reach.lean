import Padding
namespace Rail
open EG Finset
variable {R : Type} {S : System R} {s i t j c w : ℕ} {r x y z : R}

/-- Reachable by any path of horizontal parity p. -/
def Reach (S : System R) (r : R) (s : ℕ) (x : R) (i : ℕ) (y : R) (p : ℕ) :=
  ∃ c, Trip S r s x i y c ∧ c%2=p

theorem Reach.later {p : ℕ} (q : Reach S r s x i y p) (ij : i ≤ j) (h : S.on j y) :
    Reach S r s x j y p := by
  obtain ⟨m,a,b⟩ := q
  exact ⟨m,a.straight ij h,b⟩

/-- Flip the status across a matched pair at the current layer. A witness
which already used that rung instead drops its last crossing. -/
theorem Reach.cross {p : ℕ} (q : Reach S r s x (i+1) y p) (l : s ≤ i)
    (e : S.link (i+1) y z) (nz : z ≠ r) :
    Reach S r s x (i+1) z (1-p) := by
  obtain ⟨m,a,b⟩ := q
  cases a with
  | first => omega
  | wait q _ => exact ⟨_,q.use e nz,by omega⟩
  | @use _ v _ m q f _ =>
    have eq : v=z := S.unique (S.flip f) e
    subst v
    exact ⟨m,q.wait (S.ends e).2.1,by omega⟩

noncomputable def Grade (S : System R) (r : R) (s : ℕ) (x : R) (i : ℕ) (y : R) : ℕ := by
  classical
  exact (if Reach S r s x i y 0 then 1 else 0) + (if Reach S r s x i y 1 then 1 else 0)

theorem grade_rung (l : s ≤ i) (e : S.link (i+1) y z) (ny : y ≠ r) (nz : z ≠ r) :
    Grade S r s x (i+1) y = Grade S r s x (i+1) z := by
  have p : Reach S r s x (i+1) y 0 ↔ Reach S r s x (i+1) z 1 :=
    ⟨fun q => q.cross l e nz,fun q => q.cross l (S.flip e) ny⟩
  have q : Reach S r s x (i+1) y 1 ↔ Reach S r s x (i+1) z 0 :=
    ⟨fun u => u.cross l e nz,fun u => u.cross l (S.flip e) ny⟩
  unfold Grade
  split_ifs <;> grind

theorem grade_mono (ij : i ≤ j) (hy : S.on j y) :
    Grade S r s x i y ≤ Grade S r s x j y := by
  have q0 : Reach S r s x i y 0 → Reach S r s x j y 0 := fun q => q.later ij hy
  have q1 : Reach S r s x i y 1 → Reach S r s x j y 1 := fun q => q.later ij hy
  unfold Grade
  split_ifs <;> grind

theorem single_colour (ij : i ≤ j) (hy : S.on j y)
    (a : Grade S r s x i y = 1) (b : Grade S r s x j y = 1) :
    Reach S r s x i y 0 ↔ Reach S r s x j y 0 := by
  refine ⟨fun p => p.later ij hy,?_⟩
  intro pj
  by_contra h
  have pi : Reach S r s x i y 1 := by
    unfold Grade at a
    split_ifs at a <;> omega
  have px := pi.later ij hy
  simp [Grade,pj,px] at b

/-- Compression by first discovery. Histories include inactive labels,
so the cardinality never decreases. -/
theorem shorten {U : Finset R} (cov : ∀ i y, S.on i y → y ∈ U)
    (q : Trip S r s x t y c) :
    ∃ m, Trip S r s x t y m ∧ m%2=c%2 ∧ m < 2*U.card := by
  classical
  let F := U ×ˢ range 2
  let A (t : ℕ) := F.filter (fun u => ∃ j ≤ t, Reach S r s x j u.1 u.2)
  have inc {a b : ℕ} (h : a ≤ b) : A a ⊆ A b := by
    intro v hv
    obtain ⟨mem,j,hj,p⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem,j,hj.trans h,p⟩
  have seen {t y c} (p : Trip S r s x t y c) : (y,c%2) ∈ A t :=
    mem_filter.mpr ⟨mem_product.mpr ⟨cov _ _ p.last.2.1,
      mem_range.mpr (Nat.mod_lt _ (by omega))⟩,t,le_rfl,c,p,rfl⟩
  suffices ans : ∀ t y c, Trip S r s x t y c →
      ∃ m, Trip S r s x t y m ∧ m%2=c%2 ∧ m < (A t).card by
    obtain ⟨m,p,b,h⟩ := ans t y c q
    have upper : (A t).card ≤ F.card := card_le_card (filter_subset _ _)
    unfold F at upper
    rw [card_product,card_range] at upper
    exact ⟨m,p,b,by omega⟩
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro y c p
    have hit := seen p
    by_cases first : ∃ j < t, Reach S r s x j y (c%2)
    · obtain ⟨j,hj,n,q,b⟩ := first
      obtain ⟨m,z,f,g⟩ := ih j hj y n q
      exact ⟨m,z.straight hj.le p.last.2.1,f.trans b,g.trans_le (card_le_card (inc hj.le))⟩
    cases p with
    | first a b =>
      exact ⟨0,.first a b,rfl,card_pos.mpr ⟨_,hit⟩⟩
    | @wait i y c q a => exact (first ⟨i,by omega,c,q,rfl⟩).elim
    | @use i v y n q e a =>
      have lt : (A i).card < (A (i+1)).card := by
        apply card_lt_card
        apply (ssubset_iff_of_subset (inc (Nat.le_succ _))).mpr
        refine ⟨_,hit,?_⟩
        intro old
        obtain ⟨_,j,hj,rj⟩ := mem_filter.mp old
        exact first ⟨j,by omega,rj⟩
      obtain ⟨m,z,f,g⟩ := ih i (by omega) v n q
      exact ⟨m+1,z.use e a,by omega,by omega⟩

theorem reached_power {U : Finset R} (hr : r ∈ U) (card : U.card = w)
    (cov : ∀ j y, S.on j y → y ∈ U)
    (e : S.link 0 r x) (f : S.link (t+1) y r)
    (cover : ∀ k, 0 < k → k ≤ 2*w*w → ∃ z ∈ U, S.link k x z)
    (last : S.on (2*w*w) x) {k : ℕ} (scale : t+2+w = 2^k)
    (routed : Reach S r (2*w*w) x t y 0) :
    ∃ j, 2 ≤ j ∧ Cycle S.graph (2^j) := by
  obtain ⟨c,q,par⟩ := routed
  obtain ⟨m,trip,p,h⟩ := shorten cov q
  have eq : m=2*(m/2) := by omega
  exact dyadic_close hr card e f cover last scale (i:=m/2) (eq ▸ trip) (by omega)

end Rail
