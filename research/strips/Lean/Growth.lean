import Reach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Rail
open Finset
/-- Width, charges for nonroot crossings, root changes and appearances. -/
structure Split (w : ℕ) where
  A : ℕ → ℕ
  B : ℕ → ℕ
  V : ℕ → ℕ
  Z : ℕ → ℕ
  U : ℕ → ℕ
  width : ∀ i < 32, A i + B i ≤ w + V i + Z i
  root : ∀ i < 32, 2 * Z i ≤ 2 * V i + U i
  moves : (∑ i ∈ range 32, V i) ≤ 2*w
  births : 2 * (∑ i ∈ range 32, U i) ≤ w

theorem smaller {w : ℕ} (p : Split w) :
    ∃ i < 32, 256 * min (p.A i) (p.B i) ≤ 145*w := by
  have bound : 2 * (∑ i ∈ range 32, p.Z i) ≤
      2 * (∑ i ∈ range 32, p.V i) + ∑ i ∈ range 32, p.U i := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum (fun i hi => p.root i (mem_range.mp hi))
  have := p.moves
  have := p.births
  by_contra! h
  have low : 32*(17*w+1) ≤ 128 * ((∑ i ∈ range 32, p.V i) + ∑ i ∈ range 32, p.Z i) := by
    rw [← sum_add_distrib, mul_sum]
    have eq : 32*(17*w+1) = ∑ _i ∈ range 32, (17*w+1) := by
      rw [sum_const,card_range,smul_eq_mul]
    rw [eq]
    exact sum_le_sum (fun i hi => by
      have := p.width i (mem_range.mp hi)
      have := h i (mem_range.mp hi)
      omega)
  omega

structure Single (w : ℕ) where
  D : ℕ → ℕ
  W : ℕ → ℕ
  width : ∀ i < 12, W i ≤ w + D i
  changes : (∑ i ∈ range 12, D i) ≤ 2*w

theorem narrow {w : ℕ} (p : Single w) : ∃ i < 12, 6 * p.W i ≤ 7*w := by
  have := p.changes
  by_contra! h
  have low : 12*(w+1) ≤ 6 * ∑ i ∈ range 12, p.D i := by
    rw [mul_sum]
    have eq : 12*(w+1) = ∑ _i ∈ range 12, (w+1) := by
      rw [sum_const,card_range,smul_eq_mul]
    rw [eq]
    exact sum_le_sum (fun i hi => by
      have := p.width i (mem_range.mp hi)
      have := h i (mem_range.mp hi)
      omega)
  omega

theorem factor32 {u w : ℕ} (h : 256*u ≤ 145*w) : 91*u^8 ≤ w^8 := by
  have p := Nat.pow_le_pow_left h 8
  rw [mul_pow,mul_pow] at p
  norm_num at p
  omega

theorem factor12 {u w : ℕ} (h : 6*u ≤ 7*w) : 1100*u^8 ≤ 4096*w^8 := by
  have p := Nat.pow_le_pow_left h 8
  rw [mul_pow,mul_pow] at p
  norm_num at p
  omega

/-- A numerical description of the subinstances needed by the induction.
B c w H means a putative bad input of type c, width w and height H. -/
def Descent (B : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ c w H, (c=1 ∨ c=4096) → B c w H → c*w^8 ≤ H →
    3 ≤ w ∧
    ((∃ u h, 4*u ≤ 3*w ∧ c*u^8 ≤ h ∧ B c u h) ∨
     (∃ (p : Split w) (J : ℕ), H ≤ 91*J ∧
        ∀ i < 32, B c (p.A i) J ∧ B c (p.B i) J) ∨
     (c=4096 ∧ ∃ (p : Single w) (K : ℕ), H ≤ 1100*K ∧
        ∀ i < 12, B 1 (p.W i) K))

theorem polynomial {B : ℕ → ℕ → ℕ → Prop} (d : Descent B)
    {c w H : ℕ} (hc : c=1 ∨ c=4096) (h : B c w H) : H < c*w^8 := by
  have step (c : ℕ) (type : c=1 ∨ c=4096)
      (bip : c=4096 → ∀ w H, B 1 w H → H < 1*w^8) :
      ∀ w H, B c w H → H < c*w^8 := by
    intro w
    induction w using Nat.strong_induction_on with
    | h w ih =>
      intro H bad
      by_contra! lb
      obtain ⟨pw,bd|sp|sg⟩ := d c w H type bad lb
      · obtain ⟨u,t,a,b,f⟩ := bd
        have := ih u (by omega) t f
        omega
      · obtain ⟨p,J,hJ,sub⟩ := sp
        obtain ⟨i,hi,wi⟩ := smaller p
        have bad' : B c (min (p.A i) (p.B i)) J := by
          rcases le_total (p.A i) (p.B i) with l|l
          · rw [min_eq_left l]; exact (sub i hi).1
          · rw [min_eq_right l]; exact (sub i hi).2
        have lt := ih (min (p.A i) (p.B i)) (by omega) J bad'
        have ms := Nat.mul_le_mul_left c (factor32 wi)
        rw [← mul_assoc,mul_comm c 91,mul_assoc] at ms
        omega
      · obtain ⟨eq,p,K,hK,sub⟩ := sg
        obtain ⟨i,hi,wi⟩ := narrow p
        have lt := bip eq _ _ (sub i hi)
        have ms := factor12 wi
        subst c
        omega
  have small := step 1 (.inl rfl) (fun u => (by omega : False).elim)
  exact step c hc (fun _ => small) w H h

theorem order_bound {B : ℕ → ℕ → ℕ → Prop} (d : Descent B)
    {c w H n : ℕ} (hc : c=1 ∨ c=4096) (h : B c w H)
    (pw : 0 < w) (vol : n ≤ w*H) : n < c*w^9 := by
  have lt := Nat.mul_lt_mul_of_pos_left (polynomial d hc h) pw
  apply lt_of_le_of_lt vol
  convert lt using 1
  ring

end Rail
