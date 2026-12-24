import Travel
namespace Rail
open EG Finset
variable {R : Type} {S : System R} {x r y : R} {t i j w : ℕ}

/-- A repeated rung on consecutive levels is already a simple square. -/
theorem square (a : S.link i x y) (b : S.link (i+1) x y) : Cycle S.graph 4 := by
  obtain ⟨xi,yi,xy⟩ := S.ends a
  obtain ⟨xj,yj,_⟩ := S.ends b
  refine ⟨by omega,(i,x),[(i,y),(i+1,y),(i+1,x)],?_,?_,rfl⟩
  · exact ⟨.inl ⟨rfl,a⟩,.inr ⟨rfl,yi,yj,.inl rfl⟩,.inl ⟨rfl,S.flip b⟩,
      .inr ⟨rfl,xj,xi,.inr rfl⟩⟩
  · simp [xy,xy.symm]

/-- One out-and-back crossing exists in every complete block of 2w levels
unless there is a square. The returned partner is distinct from the root. -/
theorem pocket {U : Finset R} (hr : r ∈ U) (card : U.card = w)
    (cover : ∀ k, t < k → k ≤ t + 2*w → ∃ z ∈ U, S.link k x z)
    (av : ¬ Cycle S.graph 4) :
    ∃ a b z, t ≤ a ∧ a < b ∧ b < t+2*w ∧ z ≠ r ∧
      S.link (a+1) x z ∧ S.link (b+1) x z := by
  classical
  have cand (k : ℕ) : ∃ l z, k < w →
      (t+2*k ≤ l ∧ l ≤ t+2*k+1 ∧ z ∈ U.erase r ∧ S.link (l+1) x z) := by
    by_cases hk : k < w
    · obtain ⟨p,hp,e⟩ := cover (t+2*k+1) (by omega) (by omega)
      by_cases h : p = r
      · obtain ⟨q,hq,f⟩ := cover (t+2*k+1+1) (by omega) (by omega)
        have neq : q ≠ r := by
          intro hq
          subst p
          subst q
          exact av (square e f)
        exact ⟨_,q,fun _ => ⟨by omega,le_rfl,mem_erase.mpr ⟨neq,hq⟩,f⟩⟩
      · exact ⟨_,p,fun _ => ⟨le_rfl,by omega,mem_erase.mpr ⟨h,hp⟩,e⟩⟩
    · exact ⟨t,r,fun z => (hk z).elim⟩
  choose l z hz using cand
  have lt : (U.erase r).card < (range w).card := by
    rw [card_range]
    have := card_erase_add_one hr
    omega
  have maps : Set.MapsTo z ↑(range w) ↑(U.erase r) :=
    fun _ h => (hz _ (mem_range.mp h)).2.2.1
  obtain ⟨p,hp,q,hq,dif,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to lt maps
  obtain ⟨lp,up,mp,ep⟩ := hz p (mem_range.mp hp)
  obtain ⟨lq,uq,mq,eq'⟩ := hz q (mem_range.mp hq)
  rw [← eq] at eq'
  have n := (mem_erase.mp mp).1
  have := mem_range.mp hp
  have := mem_range.mp hq
  rcases lt_or_gt_of_ne dif with lt|gt
  · exact ⟨l p,l q,z p,by omega,by omega,by omega,n,ep,eq'⟩
  · exact ⟨l q,l p,z p,by omega,by omega,by omega,n,eq',ep⟩

/-- Every even number from zero through twice the number of blocks can
be spent before the main trip starts. -/
theorem fill {U : Finset R} (hr : r ∈ U) (card : U.card = w)
    (start : S.on 0 x) (nr : x ≠ r)
    (av : ¬ Cycle S.graph 4) (m : ℕ)
    (cover : ∀ k, 0 < k → k ≤ 2*w*m → ∃ z ∈ U, S.link k x z)
    (last : S.on (2*w*m) x) (v : ℕ) (hv : v ≤ m) :
    Trip S r 0 x (2*w*m) x (2*v) := by
  induction m generalizing v with
  | zero =>
    rw [show v=0 by omega, Nat.mul_zero,Nat.mul_zero]
    exact .first start nr
  | succ m ih =>
    rw [Nat.mul_succ] at cover last ⊢
    let t := 2*w*m
    have cur : S.on t x := S.interval (by omega) (by unfold t; omega) start last
    have prior := ih (fun k a b => cover k a (by omega)) cur
    by_cases h : v ≤ m
    · exact (prior v h).straight (by omega) last
    obtain ⟨a,b,z,ta,ab,bt,n,e,f⟩ :=
      pocket (t:=t) (x:=x) hr card (fun k i j => cover k (by omega) j) av
    have ya : S.on a x := S.interval (by omega) (by omega) start (S.ends e).1
    have p := ((prior m le_rfl).straight ta ya).use e n
    have yb : S.on b z := S.interval (by omega) (by omega) (S.ends e).2.1 (S.ends f).2.1
    have q := (p.straight (by omega) yb).use (S.flip f) nr
    rw [show 2*v = 2*m+1+1 by omega]
    exact q.straight bt last

/-- Graph-level conclusion. The hypothesis on the middle trip uses an
upper bound and parity, not a particular prescribed number of switches. -/
theorem dyadic_close {U : Finset R} (hr : r ∈ U) (card : U.card = w)
    (e : S.link 0 r x) (f : S.link (t+1) y r)
    (cover : ∀ k, 0 < k → k ≤ 2*w*w → ∃ z ∈ U, S.link k x z)
    (last : S.on (2*w*w) x) {k : ℕ} (scale : t+2+w = 2^k)
    (trip : Trip S r (2*w*w) x t y (2*i)) (hi : i ≤ w) :
    ∃ j, 2 ≤ j ∧ Cycle S.graph (2^j) := by
  by_cases sq : Cycle S.graph 4
  · exact ⟨2,le_rfl,sq⟩
  obtain ⟨_,sx,ne⟩ := S.ends e
  have p := fill hr card sx ne.symm sq w cover last (w-i) (by omega)
  have ans := close e f (p.follow trip)
  have kp : k ≠ 0 := by intro h; rw [h,Nat.pow_zero] at scale; omega
  refine ⟨k+1,by omega,?_⟩
  rw [Nat.pow_succ,← scale, show (t+2+w)*2 = 2*(t+2)+(2*(w-i)+2*i) by omega]
  exact ans
end Rail
