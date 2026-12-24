import Bands
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace EG
open Finset

def Sep (S : ℕ) (D : Finset ℕ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x < y → Band S x y

def digit (q : ℕ) (p : ℕ × ℕ) : ℕ := p.1 * 7 * q + p.2

private theorem digit_lt {S q i j x y : ℕ}
    (pos : 0 < S) (hx : x+S ≤ q) (ij : i < j) :
    digit q (i,x) < digit q (j,y) := by
  have h := Nat.mul_le_mul_right q (Nat.mul_le_mul_right 7 (show i+1 ≤ j by omega))
  simp only [Nat.add_mul,Nat.one_mul] at h
  simp only [digit]
  omega

private theorem shift {S x y c : ℕ} (h : Band S x y) : Band S (c+x) (c+y) := by
  obtain ⟨k,hk,l,r⟩ := h
  exact ⟨k,hk,by omega,by omega⟩

/-- The first unequal high digit gives precisely one of the forbidden bands.
This construction works for arbitrary m, including the empty word. -/
theorem codes (a m : ℕ) :
    ∃ D : Finset ℕ, D.card = 3^m ∧
      (∀ x ∈ D, x+2^a ≤ 2^a*16^m) ∧ Sep (2^a) D := by
  induction m with
  | zero =>
    refine ⟨{0},by simp,by simp,?_⟩
    simp [Sep]
  | succ m ih =>
    obtain ⟨D,card,bound,sep⟩ := ih
    let S := 2^a
    let q := S*16^m
    have sq : 0 < S := Nat.pow_pos (by omega)
    have ident : 2^a*16^(m+1) = 16*q := by
      unfold q S
      ring
    have hq : 2^(a+4*m) = q := by
      rw [pow_add,pow_mul]
      rfl
    let J := (range 3) ×ˢ D
    have inj : Set.InjOn (digit q) ↑J := by
      rintro ⟨i,x⟩ hi ⟨j,y⟩ hj eq
      have hx : x+S ≤ q := bound x (mem_product.mp hi).2
      have hy : y+S ≤ q := bound y (mem_product.mp hj).2
      rcases lt_trichotomy i j with ij|ij|ji
      · exact ((digit_lt sq hx (y:=y) ij).ne eq).elim
      · subst j
        simp [digit] at eq
        simp [eq]
      · exact ((digit_lt sq hy (y:=x) ji).ne eq.symm).elim
    refine ⟨J.image (digit q),?_,?_,?_⟩
    · rw [card_image_of_injOn inj,card_product,card_range,card,pow_succ,mul_comm]
    · intro x hx
      obtain ⟨⟨i,t⟩,hi,rfl⟩ := mem_image.mp hx
      have ii : i < 3 := mem_range.mp (mem_product.mp hi).1
      have ht : t+S ≤ q := bound t (mem_product.mp hi).2
      have z := Nat.mul_le_mul_right q (show i*7 ≤ 14 by omega)
      rw [ident]
      change i*7*q+t+S ≤ 16*q
      omega
    · intro x hx y hy xy
      obtain ⟨⟨i,t⟩,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨⟨j,v⟩,hj,rfl⟩ := mem_image.mp hy
      have ii : i < 3 := mem_range.mp (mem_product.mp hi).1
      have jj : j < 3 := mem_range.mp (mem_product.mp hj).1
      have it : t ∈ D := (mem_product.mp hi).2
      have jv : v ∈ D := (mem_product.mp hj).2
      have ht : t+2^a ≤ q := bound t it
      have hv : v+2^a ≤ q := bound v jv
      have le : i ≤ j := by
        by_contra! z
        exact (digit_lt sq hv (y:=t) z).not_ge xy.le
      rcases (show j=i ∨ j=i+1 ∨ j=i+2 by omega) with rfl|rfl|rfl
      · simp only [digit, Nat.add_lt_add_iff_left] at xy
        exact shift (c:=j*7*q) (sep t it v jv xy)
      · have h8 : 2^(a+4*m+3) = 8*q := by rw [pow_add,hq]; ring
        refine ⟨a+4*m+3, by omega, ?_, ?_⟩ <;> rw [h8] <;>
          simp only [digit,Nat.add_mul,Nat.one_mul] <;> omega
      · have h16 : 2^(a+4*m+4) = 16*q := by rw [pow_add,hq]; ring
        refine ⟨a+4*m+4, by omega, ?_, ?_⟩ <;> rw [h16] <;>
          simp only [digit,Nat.add_mul] <;> omega

/-- An exact finite form of the packing inequality; no measure theory. -/
theorem pack {S W : ℕ} {E D : Finset ℕ} (endpt : ∀ t ∈ E, t < W)
    (free : ∀ x ∈ E, ∀ y ∈ E, x < y → ¬ Band S x y)
    {T : ℕ} (dm : ∀ x ∈ D, x+S ≤ T) (sep : Sep S D) :
    D.card * E.card ≤ W + T := by
  have aux : ∀ i ∈ D, ∀ j ∈ D, ∀ x ∈ E, ∀ y ∈ E,
      i + x = j + y → i < j → False := by
    intro i hi j hj x hx y hy eq lt
    obtain ⟨k,hk,l,r⟩ := sep i hi j hj lt
    exact free y hy x hx (by omega) ⟨k,hk,by omega,by omega⟩
  rw [← card_product, ← card_range (W+T)]
  apply card_le_card_of_injOn (fun p => p.1 + p.2)
  · rintro ⟨i,x⟩ h
    obtain ⟨hi,hx⟩ := mem_product.mp h
    have a := dm i hi
    have b := endpt x hx
    exact mem_range.mpr (show i+x < W+T by omega)
  · rintro ⟨i,x⟩ h ⟨j,y⟩ g eq
    obtain ⟨hi,hx⟩ := mem_product.mp h
    obtain ⟨hj,hy⟩ := mem_product.mp g
    change i+x=j+y at eq
    have nij : ¬ i < j := aux i hi j hj x hx y hy eq
    have nji : ¬ j < i := aux j hj i hi y hy x hx eq.symm
    exact Prod.ext (show i=j by omega) (show x=y by omega)

theorem marks_bound {V : Type} {G : V → V → Prop} {W B b a : ℕ}
    (avoid : Avoids G) (buffer : 8*B + b ≤ 2*2^a)
    {E : Finset ℕ} (small : ∀ t ∈ E, t < W)
    (meet : ∀ x ∈ E, ∀ y ∈ E, x < y → Encounter G B b x y)
    (m : ℕ) : 3^m * E.card ≤ W + 2^a*16^m := by
  obtain ⟨D,cd,bd,sep⟩ := codes a m
  rw [← cd]
  exact pack small (fun x hx y hy lt => distance_exclusion avoid buffer (meet x hx y hy lt)) bd sep

end EG
