import Packing

namespace EG
variable {V : Type} {G : V → V → Prop} {x y z : V} {bag : List V}
variable {D n q i : ℕ}

/-- A base walk of n edges with q edges equipped with an alternative
of length D+1. The list contains all possible internal vertices in order.
This is an edge-by-edge certificate, with no prescribed power as input. -/
inductive Detours (G : V → V → Prop) (D : ℕ) :
    V → V → List V → ℕ → ℕ → Prop where
  | edge {x y} (direct : G x y) : Detours G D x y [] 1 0
  | ear {x y a} (direct : G x y) (long : Walk G x a y) (size : a.length = D) :
      Detours G D x y a 1 1
  | append {x y z a b n m q r}
      (p : Detours G D x y a n q) (t : Detours G D y z b m r) :
      Detours G D x z (a ++ y :: b) (n+m) (q+r)

theorem detour_path (p : Detours G D x y bag n q) (le : i ≤ q) :
    ∃ a, a.Sublist bag ∧ Walk G x a y ∧ a.length+1 = n + D*i := by
  induction p generalizing i with
  | edge e =>
    have hi : i = 0 := by omega
    exact ⟨[], .refl _,e, by simp [hi]⟩
  | ear e t sz =>
    by_cases h : i = 0
    · exact ⟨[], List.nil_sublist _,e,by simp [h]⟩
    · have hi : i = 1 := by omega
      exact ⟨_,.refl _,t,by rw [sz,hi,Nat.mul_one,Nat.add_comm]⟩
  | @append u v w a b l m j r p t ih jh =>
    let k := min i j
    obtain ⟨as,ha,wa,la⟩ := ih (i:=k) (by unfold k; omega)
    obtain ⟨bs,hb,wb,lb⟩ := jh (i:=i-k) (by unfold k; omega)
    have split : D*i = D*k+D*(i-k) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (show k ≤ i by unfold k; omega)]
    refine ⟨as ++ v :: bs, ha.append (hb.cons₂ _), glue wa wb,?_⟩
    simp only [List.length_append,List.length_cons]
    omega

theorem detour_cycle (p : Detours G D x x bag n q)
    (nd : (x :: bag).Nodup) (len : 3 ≤ n) (le : i ≤ q) :
    Cycle G (n+D*i) := by
  obtain ⟨a,h,w,sz⟩ := detour_path p le
  exact ⟨by omega,x,a,w,(h.cons₂ _).nodup nd,sz⟩

theorem detour_target {a s k : ℕ} (p : Detours G (2^a) x x bag (2^a*s) q)
    (nd : (x :: bag).Nodup) (len : 3 ≤ 2^a*s)
    (l : s ≤ 2^k) (u : 2^k ≤ s+q) : Cycle G (2^(a+k)) := by
  have goal := detour_cycle p nd len (i:=2^k-s) (by omega)
  rw [← Nat.mul_add, Nat.add_sub_of_le l, ← pow_add] at goal
  exact goal

/-- Applies in particular to cubic graphs, with no density assumption.
The increment 2^a and the base length are arbitrarily large. -/
theorem detour_power {a s : ℕ} (p : Detours G (2^a) x x bag (2^a*s) q)
    (nd : (x :: bag).Nodup) (len : 3 ≤ 2^a*s)
    (enough : s ≤ q+1) : ∃ j : ℕ, 2 ≤ j ∧ Cycle G (2^j) := by
  have ex : ∃ k : ℕ, s ≤ 2^k := ⟨s,Nat.lt_two_pow_self.le⟩
  let k := Nat.find ex
  have l : s ≤ 2^k := Nat.find_spec ex
  have pos : 0 < s := by
    by_contra! he
    rw [show s=0 by omega, Nat.mul_zero] at len
    omega
  have u : 2^k ≤ s+q := by
    by_cases h : k = 0
    · rw [h,pow_zero]
      omega
    · have prev : ¬ s ≤ 2^(k-1) := Nat.find_min ex (show k-1 < k by omega)
      have e : 2^k = 2^(k-1)*2 := by
        conv => lhs; arg 2; rw [show k = k-1+1 by omega]
        rw [pow_succ]
      omega
  have cyc := detour_target p nd len l u
  refine ⟨a+k,?_,cyc⟩
  by_contra! small
  have := Nat.pow_le_pow_right (n:=2) (by omega) (show a+k ≤ 1 by omega)
  have := cyc.1
  omega

end EG
