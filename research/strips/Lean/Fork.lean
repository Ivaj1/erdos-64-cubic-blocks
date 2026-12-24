import Coins
namespace Seam
open EG Finset

/-- Two paths in the graph with split slots. The short terminal paths
and the two sets of internal vertices must fit without collisions. -/
theorem join {V : Type} {G : V → V → Prop} {x y z t a b c d : V}
    {u v : List V} {k N : ℕ} (pow : N = 2^k)
    (lower : Walk G x [a,b,c] y) (upper : Walk G z [d] t)
    (p : Walk G y u z) (q : Walk G t v x)
    (lu : u.length+4=2*N) (lv : v.length+4=2*N)
    (nd : (x :: a :: b :: c :: y :: (u ++ z :: d :: t :: v)).Nodup) :
    Cycle G (2^(k+2)) := by
  have w := glue lower (glue p (glue upper q))
  have pos : 2 ≤ N := by omega
  rw [pow_add,← pow]
  refine ⟨by norm_num; omega,x,_,w,nd,?_⟩
  simp
  omega

/-- Once the separator has been removed, any edge from the reachable
set to the other side must end in the separator. -/
inductive Arrive {V : Type} (D : V → V → Prop) (A K : V → Prop) : V → Prop where
  | start (x) (hx : A x) (ok : ¬K x) : Arrive D A K x
  | step {x y} (p : Arrive D A K x) (e : D x y) (ok : ¬ K y) : Arrive D A K y

theorem crossing {V : Type} {D : V → V → Prop} {A K : V → Prop} {x y : V}
    (p : Arrive D A K x) (e : D x y) (neg : ¬Arrive D A K y) :
    K y := by
  by_contra n
  exact neg (p.step e n)

/-- Conservation at the reachable vertices. The two accounts count
their internal arcs, crossing arcs and missing incoming/outgoing ports. -/
theorem cross_cost {s internal forward back missingIn missingOut Q : ℕ}
    (a : internal+forward+missingOut = 2*s)
    (b : internal+back+missingIn = 2*s)
    (small : forward ≤ 2) (budget : missingOut ≤ Q) :
    forward + back ≤ Q+4 := by omega

theorem subcost {n s t m a b x q u v : ℕ}
    (vertices : s+t=n) (arcs : a+b+x=m)
    (whole : q+m=2*n) (left : u+a=2*s) (right : v+b=2*t) :
    u+v=q+x := by omega

/-- The vertical paths crossing the middle are more numerous than half
of any single layer. I is the total incoming loss past the initial
window. O bounds the outgoing loss before the final window. -/
theorem persistent {P X w Q I O O₀ f : ℕ}
    (left : 4*I < Q) (right : 4*O < Q)
    (start : Q ≤ 2*X + I + O₀) (loss : 2*f + O₀ ≤ O)
    (tracks : X ≤ P+f) (size : 2*w ≤ Q) : w < 2*P := by omega

/-- There is room to slide the dyadic sequence, so as to find
unimpaired first and last seams. -/
theorem schedule {Q H L J : ℕ} (q : 4 ≤ Q) (bound : Q^7 ≤ H)
    (ceil : 16384*L ≤ 2187*H+16384) (win : 40*J ≤ H+39) :
    ∃ k N, N = 2^k ∧ 12*J+1 ≤ N ∧ N+2*L+2*Q+1 ≤ H := by
  have h1 := Nat.pow_le_pow_left q 7
  have h2 := Nat.mul_le_mul_right Q (Nat.pow_le_pow_left q 6)
  rw [← pow_succ] at h2
  norm_num at h1 h2
  let T := H-2*L-2*Q-1
  have pos : 1 ≤ T := by unfold T; omega
  have ex : ∃ n, T < 2^n := ⟨T,Nat.lt_two_pow_self⟩
  let a := Nat.find ex
  have hi : T < 2^a := Nat.find_spec ex
  have nz : a ≠ 0 := by intro h; rw [h,pow_zero] at hi; omega
  have lo : 2^(a-1) ≤ T := not_lt.mp (Nat.find_min ex (show a-1 < a by omega))
  rw [show 2^a = 2^(a-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]] at hi
  exact ⟨a-1,2^(a-1),rfl,by unfold T at *; omega,by unfold T at *; omega⟩

/-- At most Q bad seam positions exclude at most 2Q shifts. -/
theorem slide {Q N : ℕ} (bad : Finset ℕ) (budget : bad.card ≤ Q) :
    ∃ i ≤ 2*Q, i ∉ bad ∧ i+N ∉ bad := by
  let ban := bad ∪ bad.image (fun n => n-N)
  have hb := card_union_le bad (bad.image (fun n => n-N))
  have hi : (bad.image (fun n => n-N)).card ≤ bad.card := card_image_le
  have small : ban.card ≤ 2*Q := by unfold ban; omega
  by_contra! neg
  have sub : range (2*Q+1) ⊆ ban := by
    intro i hi
    have il := mem_range.mp hi
    by_cases h : i ∈ bad
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_image.mpr ⟨i+N,neg i (by omega) h,by omega⟩)
  have ctr := card_le_card sub
  rw [card_range] at ctr
  omega

structure Cuts (Q : ℕ) where
  A : ℕ → ℕ
  B : ℕ → ℕ
  X : ℕ → ℕ
  width : ∀ i < 12, A i + B i ≤ Q + X i
  charge : (∑ i ∈ range 12, X i) ≤ Q+4

theorem cheaper {Q : ℕ} (q : 4 ≤ Q) (p : Cuts Q) :
    ∃ i < 12, 12 * min (p.A i) (p.B i) ≤ 7*Q := by
  have := p.charge
  by_contra! neg
  have low : 12*(Q+1) ≤ 6*(∑ i ∈ range 12,p.X i) := by
    rw [mul_sum]
    have eq : 12*(Q+1) = ∑ _i ∈ range 12,(Q+1) := by
      rw [sum_const,card_range,smul_eq_mul]
    rw [eq]
    exact sum_le_sum (fun i hi => by
      have := p.width i (mem_range.mp hi)
      have := neg i (mem_range.mp hi)
      omega)
  omega

def Descent (B : ℕ → ℕ → Prop) : Prop :=
  ∀ Q H, B Q H → Q^7 ≤ H → 4 ≤ Q ∧
  ((∃ u t, 4*u ≤ 3*Q ∧ u^7 ≤ t ∧ B u t) ∨
    (∃ (p : Cuts Q) (J : ℕ), H ≤ 40*J ∧
      ∀ i < 12, B (p.A i) J ∧ B (p.B i) J))

theorem polynomial {B : ℕ → ℕ → Prop} (d : Descent B)
    (Q H : ℕ) (bad : B Q H) : H < Q^7 := by
  induction Q using Nat.strong_induction_on generalizing H with
  | h Q ih =>
    by_contra! lb
    obtain ⟨q,bd|cut⟩ := d Q H bad lb
    · obtain ⟨u,t,s,b,p⟩ := bd
      have := ih u (by omega) t p
      omega
    obtain ⟨p,J,l,b⟩ := cut
    obtain ⟨i,hi,wi⟩ := cheaper q p
    let u := min (p.A i) (p.B i)
    have ex : B u J := by
      rcases le_total (p.A i) (p.B i) with a|a
      · unfold u; rw [min_eq_left a]; exact (b i hi).1
      · unfold u; rw [min_eq_right a]; exact (b i hi).2
    have h : 12*u ≤ 7*Q := wi
    have prev := ih u (by omega) J ex
    have factor := Nat.pow_le_pow_left h 7
    rw [mul_pow,mul_pow] at factor
    norm_num at factor
    omega
end Seam
