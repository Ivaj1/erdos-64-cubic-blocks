import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace EG
noncomputable def exponent : ℝ := Real.logb 3 16
noncomputable def eta : ℝ := (2+exponent)⁻¹

theorem exp_pos : 0 < exponent := Real.logb_pos (by norm_num) (by norm_num)

theorem exp_small : exponent ≤ 3 := by
  apply le_of_lt
  apply (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ) < 3)
      (by norm_num : (0:ℝ) < 16)).mpr
  norm_num

theorem power_switch (m : ℕ) : (16:ℝ)^m = ((3:ℝ)^m)^exponent := by
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm (m:ℝ),
    Real.rpow_mul_natCast (by norm_num)]
  unfold exponent
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]

/-- The base-16 cost for the upper branch of the discrete scale. -/
theorem margin : (22:ℝ) * ((33:ℝ)/20)^exponent ≤ 100 := by
  have h := Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1:ℝ) ≤ 33/20) exp_small
  calc
    _ ≤ 22 * ((33:ℝ)/20)^(3:ℝ) := by gcongr
    _ ≤ 100 := by norm_num

def IntegerBound (n d : ℕ) : Prop :=
  ∃ m : ℕ, (3^m ≤ 10*d ∧ n ≤ 100*d^2*16^m) ∨
    (2*3^m ≤ 33*d ∧ n ≤ 22*d^2*16^m)

theorem real_endpoint {n d : ℕ} (h : IntegerBound n d) (pos : 0 < d) :
    (n:ℝ) ≤ (10*(d:ℝ)) ^ (2+exponent) := by
  obtain ⟨m,or⟩ := h
  have hpos : 0 < (d:ℝ) := by exact_mod_cast pos
  rw [Real.rpow_add (by positivity),Real.rpow_two]
  rcases or with ⟨p,q⟩|⟨p,q⟩
  · have p' : (3:ℝ)^m ≤ 10*d := by exact_mod_cast p
    have q' : (n:ℝ) ≤ 100*(d:ℝ)^2*16^m := by exact_mod_cast q
    rw [power_switch] at q'
    apply q'.trans
    rw [show (10*(d:ℝ))^2 = 100*(d:ℝ)^2 by ring]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) p' exp_pos.le)
      (by positivity)
  · have p' : 2*(3:ℝ)^m ≤ 33*d := by exact_mod_cast p
    have q' : (n:ℝ) ≤ 22*(d:ℝ)^2*16^m := by exact_mod_cast q
    have z : (3:ℝ)^m ≤ (33/20)*(10*(d:ℝ)) := by linarith
    have hh := Real.rpow_le_rpow (by positivity) z exp_pos.le
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hh
    rw [power_switch] at q'
    calc
      _ ≤ _ := q'
      _ ≤ 22*(d:ℝ)^2*((33/20:ℝ)^exponent * (10*(d:ℝ))^exponent) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = (22*((33:ℝ)/20)^exponent)*((d:ℝ)^2*(10*d)^exponent) := by ring
      _ ≤ 100*((d:ℝ)^2*(10*d)^exponent) :=
        mul_le_mul_of_nonneg_right margin (by positivity)
      _ = _ := by ring

theorem excess {n d l : ℕ} (h : IntegerBound n d) (pos : 0 < d)
    (bal : 3*l = 2*n+d) : (2:ℝ)*n/3 + (n:ℝ)^eta/30 ≤ (l:ℝ) := by
  have balance : 3*(l:ℝ) = 2*n+d := by exact_mod_cast bal
  have hp : 0 < 2 + exponent := by linarith [exp_pos]
  have hx := Real.rpow_le_rpow (by positivity) (real_endpoint h pos) (inv_nonneg.mpr hp.le)
  rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hp.ne', Real.rpow_one] at hx
  unfold eta
  linarith

end EG
