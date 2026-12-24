import Counting
namespace EG
open Finset

/-- A numerical deletion trace. At size four the six possible edge
indicators ab, ac, ad, bc, bd, cd obey three no-square constraints.
Only the number of deleted edges is needed at later steps. -/
inductive Trace : ℕ → ℕ → Prop where
  | one : Trace 1 0
  | two {e} (cap : e ≤ 1) : Trace 2 e
  | three {e} (cap : e ≤ 3) : Trace 3 e
  | four {a b c d e f : ℕ}
      (sq₁ : a+d+f+c ≤ 3) (sq₂ : a+e+f+b ≤ 3) (sq₃ : b+d+e+c ≤ 3) :
      Trace 4 (a+b+c+d+e+f)
  | step {m e j} (size : 4 ≤ m) (prev : Trace m e) (cap : j ≤ 2) :
      Trace (m+1) (e+j)

theorem sparse {m e : ℕ} (t : Trace m e) :
    (2 ≤ m → e+3 ≤ 2*m) ∧ (4 ≤ m → e+4 ≤ 2*m) := by
  induction t with
  | step size prev cap ih =>
    have hh := ih.2 size
    constructor <;> intro <;> omega
  | _ => constructor <;> intro <;> omega

/-- One component of one consecutive block. Its two weights are total
red and blue path weights. p and q count the paths it meets. -/
structure Row where
  m : ℕ
  p : ℕ
  q : ℕ
  wr : ℕ
  wb : ℕ
  e : ℕ
  red : 1 ≤ p
  blue : 1 ≤ q
  weightR : m ≤ wr
  weightB : m ≤ wb
  parts : e + (p+q) = 2*m
  trace : Trace m e

def Row.value (r : Row) := r.wr*(r.p-1) + r.wb*(r.q-1)

theorem charge (r : Row) : 2*r.m ≤ r.value + (r.p+r.q) := by
  have p := r.red
  have q := r.blue
  have e := r.parts
  have t := sparse r.trace
  have first : r.m*(r.p+r.q-2) ≤ r.value := by
    rw [show r.p+r.q-2 = (r.p-1)+(r.q-1) by omega, mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ r.weightR)
      (Nat.mul_le_mul_right _ r.weightB)
  rcases (show r.p+r.q = 2 ∨ r.p+r.q = 3 ∨ 4 ≤ r.p+r.q by omega) with h|h|h
  · have : r.m ≤ 1 := by omega
    omega
  · have : r.m ≤ 3 := by omega
    rw [show r.p+r.q-2=1 by omega,mul_one] at first
    omega
  · have hh := Nat.mul_le_mul_left r.m (show 2 ≤ r.p+r.q-2 by omega)
    omega

structure Block (K : ℕ) where
  rows : Finset ℕ
  data : ℕ → Row
  budget : ∑ i ∈ rows, ((data i).p + (data i).q) ≤ K

variable {K : ℕ}
def Block.size (D : Block K) := ∑ i ∈ D.rows, (D.data i).m
def Block.value (D : Block K) := ∑ i ∈ D.rows, (D.data i).value

theorem block_charge (D : Block K) : 2*D.size ≤ D.value+K := by
  unfold Block.size Block.value
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ D.rows, ((D.data i).value + ((D.data i).p+(D.data i).q)) :=
        sum_le_sum fun i _ => charge (D.data i)
    _ ≤ _ := by rw [sum_add_distrib]; exact Nat.add_le_add_left D.budget _

theorem mass_lower {h B A : ℕ} (kb : K ≤ B) (big : 100*B ≤ h)
    {L : Finset ℕ} (D : ℕ → Block K)
    (size : ∑ i ∈ L, (D i).size = h)
    (cap : L.card*B ≤ h+B)
    (total : A = ∑ i ∈ L, (D i).value) : 99*h ≤ 100*A := by
  have q : 2*h ≤ A+L.card*K := by
    rw [← size, mul_sum,total]
    calc
      _ ≤ ∑ i ∈ L, ((D i).value + K) := sum_le_sum fun i _ => block_charge (D i)
      _ = _ := by rw [sum_add_distrib,sum_const,smul_eq_mul]
  have pk := Nat.mul_le_mul_left L.card kb
  omega

/-- Indegrees are counted *before* removing excess incoming edges.
The number of paths after the alternating colouring is K. -/
structure Trimming (h K B a₁ : ℕ) where
  indeg : ℕ → ℕ
  outdeg : ℕ → ℕ
  lost : ℕ → ℕ
  outcap : ∀ i ∈ range h, outdeg i ≤ 2
  original : ∀ i ∈ range h, 4 ≤ indeg i + outdeg i + lost i
  losses : ∑ i ∈ range h, lost i = a₁
  deficit : B = ∑ i ∈ range h, (4 - (indeg i + outdeg i))
  paths : K + ∑ i ∈ range h, min (indeg i) 2 = 2*h

theorem trimmed {h B a₁ : ℕ} (T : Trimming h K B a₁) : K ≤ B ∧ B ≤ a₁ := by
  have first : 2*h ≤ B + ∑ i ∈ range h, min (T.indeg i) 2 := by
    conv => rhs; lhs; rw [T.deficit]
    rw [← sum_add_distrib]
    calc
      2*h = ∑ _i ∈ range h, (2:ℕ) := by rw [sum_const,card_range,smul_eq_mul,mul_comm]
      _ ≤ _ := sum_le_sum fun i hi => by have := T.outcap i hi; omega
  have last := T.paths
  refine ⟨by omega,?_⟩
  conv => lhs; rw [T.deficit]
  conv => rhs; rw [← T.losses]
  exact sum_le_sum fun i hi => by have := T.original i hi; omega

/-- Incidence accounting for the two families of paths. -/
structure Totals (h K pairs width : ℕ) where
  r : ℕ
  t : ℕ
  w : ℕ
  z : ℕ
  red : w ≤ 2*h
  blue : z ≤ 2*h
  paths : r+t = K
  howmany : 2*pairs = r*(r-1)+t*(t-1)
  span : width = (r-1)*w + (t-1)*z

theorem pairs_upper {h pairs width d : ℕ} (T : Totals h K pairs width)
    (bd : K ≤ 2*d) : pairs ≤ 2*d^2 ∧ width ≤ 4*d*h := by
  have z : T.r+T.t ≤ 2*d := T.paths.le.trans bd
  constructor
  · have q := Nat.mul_le_mul z z
    have e := Nat.mul_le_mul_left T.r (Nat.sub_le T.r 1)
    have f := Nat.mul_le_mul_left T.t (Nat.sub_le T.t 1)
    linarith only [T.howmany,q,e,f,Nat.zero_le (T.r*T.t)]
  · rw [T.span]
    calc
      _ ≤ T.r*(2*h)+T.t*(2*h) := Nat.add_le_add
        (Nat.mul_le_mul (Nat.sub_le _ _) T.red) (Nat.mul_le_mul (Nat.sub_le _ _) T.blue)
      _ = (T.r+T.t)*(2*h) := by ring
      _ ≤ 2*d*(2*h) := Nat.mul_le_mul_right _ z
      _ = _ := by ring

end EG
