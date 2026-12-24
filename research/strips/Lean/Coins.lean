import Scale

namespace EG

variable {V : Type} {G : V → V → Prop} {x y : V} {a b D T m n r q i : ℕ} {bag : List V}

/-- T-ears are alternative paths to individual edges. D-ears may
replace entire arcs. All possible internal vertices are recorded. -/
inductive Mixed (G : V → V → Prop) (T D : ℕ) :
    V → V → List V → ℕ → ℕ → ℕ → Prop where
  | ordinary {x y bag n q} (p : Detours G T x y bag n q) :
      Mixed G T D x y bag n q 0
  | residue {x y short long} (p : Walk G x short y) (u : Walk G x long y)
      (diff : long.length = short.length + D) :
      Mixed G T D x y (short ++ long) (short.length+1) 0 1
  | append {x y z a b n m q t r s}
      (p : Mixed G T D x y a n q r) (u : Mixed G T D y z b m t s) :
      Mixed G T D x z (a++y::b) (n+m) (q+t) (r+s)

theorem plain (p : Walk G x bag y) : Detours G T x y bag (bag.length+1) 0 := by
  induction bag generalizing x with
  | nil => exact .edge p
  | cons z zs ih =>
    obtain ⟨e,w⟩ := p
    have a : Detours G T x z [] 1 0 := .edge e
    simpa [Nat.add_comm] using a.append (ih w)

theorem Mixed.adjust (p : Mixed G T D x y bag n q r) (le : i ≤ r) :
    ∃ l, l.Sublist bag ∧ Detours G T x y l (n+D*i) q := by
  induction p generalizing i with
  | ordinary u =>
    rw [show i=0 by omega,Nat.mul_zero,Nat.add_zero]
    exact ⟨_,.refl _,u⟩
  | @residue x y short long w u diff =>
    by_cases zero : i = 0
    · rw [zero,Nat.mul_zero,Nat.add_zero]
      exact ⟨_,List.sublist_append_left _ _,plain w⟩
    · rw [show i=1 by omega,Nat.mul_one,show short.length+1+D=long.length+1 by omega]
      exact ⟨_,List.sublist_append_right _ _,plain u⟩
  | @append x y z a b n m q t r s p u ih jh =>
    let k := min i r
    obtain ⟨l,sl,f⟩ := ih (i:=k) (by unfold k; omega)
    obtain ⟨j,sj,g⟩ := jh (i:=i-k) (by unfold k; omega)
    have eq : D*i = D*k + D*(i-k) := by
      rw [← Nat.mul_add,Nat.add_sub_of_le (show k ≤ i by unfold k; omega)]
    rw [show n+m+D*i = (n+D*k)+(m+D*(i-k)) by omega]
    exact ⟨_,sl.append (sj.cons₂ _),f.append g⟩

theorem odd_repair (a n : ℕ) (odd : D%2=1) :
    ∃ i s, i < 2^a ∧ n+D*i = 2^a*s := by
  induction a generalizing n with
  | zero => exact ⟨0,n,by simp,by simp⟩
  | succ a ih =>
    obtain ⟨b,k,small,eq⟩ : ∃ b k, b ≤ 1 ∧ n+D*b=2*k := by
      by_cases even : n%2=0
      · exact ⟨0,n/2,by omega,by rw [Nat.mul_zero]; omega⟩
      · exact ⟨1,(n+D)/2,by omega,by rw [Nat.mul_one]; omega⟩
    obtain ⟨j,s,jl,js⟩ := ih k
    refine ⟨b+2*j,s,by rw [pow_succ]; omega,?_⟩
    calc
      _ = n + D*b + 2*(D*j) := by ring
      _ = 2 * (k + D*j) := by rw [eq]; ring
      _ = _ := by rw [js,pow_succ]; ring

/-- Two-scale criterion. Pay first for a residue, then invoke the
earlier uniform detour theorem with unchanged simplicity guarantees. -/
theorem mixed_power {d : ℕ} (p : Mixed G (2^(a+b)) (2^b*d) x x bag (2^b*n) q r)
    (nd : (x::bag).Nodup) (len : 3 ≤ 2^b*n) (odd : d%2=1)
    (repairs : 2^a ≤ r+1) (room : n+d*(2^a-1) ≤ 2^a*(q+1)) :
    ∃ k, 2 ≤ k ∧ Cycle G (2^k) := by
  obtain ⟨i,s,il,eq⟩ := odd_repair a n odd
  obtain ⟨l,sl,f⟩ := p.adjust (i:=i) (by omega)
  have replace : 2^b*n + 2^b*d*i = 2^(a+b)*s := by
    rw [mul_assoc,← Nat.mul_add,eq,pow_add]
    ring
  rw [replace] at f
  have up := Nat.mul_le_mul_left d (show i ≤ 2^a-1 by omega)
  have le : 2^a*s ≤ 2^a*(q+1) := by omega
  have low : s ≤ q+1 := Nat.le_of_mul_le_mul_left le (by positivity)
  exact detour_power f ((sl.cons₂ _).nodup nd) (by omega) low

end EG
