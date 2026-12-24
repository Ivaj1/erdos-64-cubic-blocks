import Endpoint
import Packing
namespace EG
open Finset

/-- A dyadic buffer just large enough for the two end blocks. -/
theorem choose_buffer {B : ℕ} (hb : 0 < B) (b : ℕ) :
    ∃ a : ℕ, 8*B+b ≤ 2*2^a ∧ 2^a < 8*B+b := by
  have ex : ∃ a : ℕ, 8*B+b ≤ 2*2^a :=
    ⟨8*B+b,by have h := Nat.lt_two_pow_self (n:=8*B+b); omega⟩
  let a := Nat.find ex
  refine ⟨a,Nat.find_spec ex,?_⟩
  by_cases h : a = 0
  · rw [h,pow_zero]
    omega
  have prev : ¬(8*B+b ≤ 2*2^(a-1)) :=
    Nat.find_min ex (show a-1 < a by omega)
  have e : 2^a = 2*2^(a-1) := by
    conv => lhs; arg 2; rw [show a = a-1+1 by omega]
    rw [pow_succ,Nat.mul_comm]
  omega

/-- One common scale suffices for all pairs. -/
theorem choose_scale {d : ℕ} (hd : 0 < d) :
    ∃ m : ℕ, 11*d ≤ 2*3^m ∧ 2*3^m ≤ 33*d := by
  have ex : ∃ m : ℕ, 11*d ≤ 2*3^m :=
    ⟨11*d,by have h := Nat.lt_pow_self (n:=11*d) (a:=3) (by omega); omega⟩
  let m := Nat.find ex
  refine ⟨m,Nat.find_spec ex,?_⟩
  by_cases h : m = 0
  · rw [h,pow_zero]
    omega
  have prev : ¬(11*d ≤ 2*3^(m-1)) := Nat.find_min ex (show m-1 < m by omega)
  have e : 3^m = 3^(m-1)*3 := by
    conv => lhs; arg 2; rw [show m = m-1+1 by omega]
    rw [pow_succ]
  omega

theorem tight_count {n d h A : ℕ} (pos : 0 < d) (size : n = 3*h+d)
    (mass : 99*h ≤ 100*A)
    (upper : ∀ m : ℕ, 3^m*A ≤ 4*d*h + 40*d^3*16^m) : IntegerBound n d := by
  obtain ⟨m,lower,cap⟩ := choose_scale pos
  have u := upper m
  have v := Nat.mul_le_mul_left (3^m) mass
  have small : d ≤ d^2*16^m := by
    have hx : 1 ≤ 16^m := Nat.pow_pos (by omega)
    calc
      _ = d*1*1 := by ring
      _ ≤ d*d*16^m := Nat.mul_le_mul (Nat.mul_le_mul_left d pos) hx
      _ = _ := by ring
  by_cases z : 3^m ≤ 10*d
  · have a := Nat.mul_le_mul_right h lower
    have hh : d*h ≤ d*(28*d^2*16^m) := by linarith only [a,u,v,Nat.zero_le (d^3*16^m)]
    have ht := Nat.le_of_mul_le_mul_left hh pos
    exact ⟨m,Or.inl ⟨z,by linarith only [size,ht,small]⟩⟩
  · have a := Nat.mul_le_mul_right h (le_of_not_ge z)
    have hh : d*h ≤ d*(7*d^2*16^m) := by linarith only [a,u,v,Nat.zero_le (d^3*16^m)]
    have ht := Nat.le_of_mul_le_mul_left hh pos
    exact ⟨m,Or.inr ⟨cap,by linarith only [size,ht,small]⟩⟩

theorem short_count {n d : ℕ} (pos : 0 < d) (h : n ≤ 601*d) : IntegerBound n d := by
  have z : d ≤ d^2 := by nlinarith
  exact ⟨2,Or.inl ⟨by norm_num; omega,by norm_num; linarith⟩⟩

/-- Sum the exact discrete packing bound over all same-colour pairs. -/
theorem pack_sum {V : Type} {G : V → V → Prop} (avoid : Avoids G)
    {d h B b : ℕ} (hb : 0 < B) (cost : 8*B+b ≤ 20*d)
    {I : Finset ℕ} {W : ℕ → ℕ} {E : ℕ → Finset ℕ}
    (num : I.card ≤ 2*d^2) (width : ∑ i ∈ I, W i ≤ 4*d*h)
    (small : ∀ i ∈ I, ∀ x ∈ E i, x < W i)
    (meet : ∀ i ∈ I, ∀ x ∈ E i, ∀ y ∈ E i, x < y → Encounter G B b x y)
    (m : ℕ) : 3^m * ∑ i ∈ I, (E i).card ≤ 4*d*h + 40*d^3*16^m := by
  obtain ⟨a,buf,lt⟩ := choose_buffer hb b
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ I, (W i + 2^a*16^m) :=
      sum_le_sum fun i hi => marks_bound avoid buf (small i hi) (meet i hi) m
    _ = (∑ i ∈ I, W i) + I.card * (2^a*16^m) := by
      rw [sum_add_distrib,sum_const,smul_eq_mul]
    _ ≤ 4*d*h + 2*d^2 * (20*d*16^m) :=
      Nat.add_le_add width (Nat.mul_le_mul num (Nat.mul_le_mul_right _ (by omega)))
    _ = _ := by ring

end EG
