import Growth
import Cuts
namespace Rail
open Finset

theorem lower8 {w H : ℕ} (pw : 3 ≤ w) (lo : w^8 ≤ H) :
    6561 ≤ H ∧ 729*w^2 ≤ H ∧ 2*w ≤ w^2 := by
  have a := Nat.pow_le_pow_left pw 8
  have b := Nat.mul_le_mul_right (w^2) (Nat.pow_le_pow_left pw 6)
  rw [← pow_add] at b
  have c := Nat.mul_le_mul_right w pw
  norm_num at a b
  rw [sq] at b ⊢
  omega

/-- Choose the dyadic size after two boundary tests. The interior is
large enough for both rounds of the window argument, including rounding. -/
theorem choose_scale {H w L J : ℕ} (pw : 3 ≤ w) (lo : w^8 ≤ H)
    (bd : 65536*L ≤ 6561*H+65536) (ceil : 91*J ≤ H+90) :
    ∃ k N T : ℕ, N+w = 2^k ∧ N+2*L ≤ H ∧ N = T+2+2*w*w ∧ 35*J ≤ T := by
  obtain ⟨high,big,small⟩ := lower8 pw lo
  let t := H-2*L+w
  have pos : 1 ≤ t := by unfold t; omega
  have ex : ∃ j : ℕ, t < 2^j := ⟨t,Nat.lt_two_pow_self⟩
  let a := Nat.find ex
  have gt : t < 2^a := Nat.find_spec ex
  have nz : a ≠ 0 := by intro e; rw [e,pow_zero] at gt; omega
  have ub : 2^(a-1) ≤ t := not_lt.mp (Nat.find_min ex (show a-1<a by omega))
  rw [show 2^a = 2^(a-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]] at gt
  let N := 2^(a-1)-w
  refine ⟨a-1,N,N-2-2*w*w,?_⟩
  rw [mul_assoc 2 w w, ← sq]
  unfold N t at *
  omega

theorem middle_window {H w K J : ℕ} (pw : 3 ≤ w) (lo : 4096*w^8 ≤ H)
    (ceil : H ≤ 91*J) (floor : J ≤ 12*K+11) : H ≤ 1100*K := by
  have h := Nat.pow_le_pow_left pw 8
  norm_num at h
  omega

/-- If the single-colour interval is short, the other two intervals
have enough disjoint windows without ever crossing a phase boundary. -/
theorem count_windows {a b d J : ℕ} (pos : 0<J)
    (length : 35*J ≤ a+b+d) (short : d<J) :
    32 ≤ a/J + b/J := by
  by_contra! h
  have lt := Nat.mul_le_mul_left J (show a/J + b/J ≤ 31 by omega)
  rw [Nat.mul_add,Nat.mul_comm J 31] at lt
  have s := Nat.mod_add_div a J
  have t := Nat.mod_add_div b J
  have u := Nat.mod_lt a pos
  have v := Nat.mod_lt b pos
  omega

/-- Relative timing defects. Each cyclic window has width at most its
initial population plus the defects entering its other levels. -/
theorem phase_bound {B : ℕ → ℕ → ℕ → Prop} (d : Descent B)
    {c h n e t L : ℕ} (hc : c=1 ∨ c=4096) (size : c*t^8 ≤ L)
    (W A F : ℕ → ℕ) (bad : ∀ i < h, B c (W i) L)
    (fit : ∀ i < h, W i ≤ A i + F i)
    (pop : ∑ i ∈ range h, A i = n)
    (cost : ∑ i ∈ range h, F i ≤ (L-1)*e) :
    h*(t+1) ≤ n+(L-1)*e := by
  have low : ∑ _i ∈ range h, (t+1) ≤ ∑ i ∈ range h, (A i + F i) := by
    apply sum_le_sum
    intro i hi
    have j := mem_range.mp hi
    have p := polynomial d hc (bad i j)
    have f := fit i j
    by_contra! hn
    have ub := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (show W i ≤ t by omega) 8)
    omega
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib,pop] at low
  omega

end Rail
