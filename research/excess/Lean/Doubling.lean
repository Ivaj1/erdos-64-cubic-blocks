import Bands
namespace EG
variable {V : Type} {G M : V → V → Prop} {x y : V} {xs : List V}

/-- The once-subdivided graph on the same ambient vertex type.
No midpoint is an active original vertex. Equality of two midpoints
requires equality of the unordered original edges. -/
structure Once (G M : V → V → Prop) where
  mid : V → V → V
  step : ∀ {a b}, M a b → G a (mid a b) ∧ G (mid a b) b
  foreign : ∀ {a b c d}, M a b → M c d → mid a b ≠ c
  unique : ∀ {a b c d}, M a b → M c d → mid a b = mid c d →
    (a=c ∧ b=d) ∨ (a=d ∧ b=c)

namespace Once
private theorem nmem {a v : V} {vs : List V} : a ∉ v :: vs ↔ a ≠ v ∧ a ∉ vs := by simp
variable (T : Once G M)
def expand (x : V) : List V → V → List V
  | [], y => [T.mid x y]
  | v :: vs, y => T.mid x v :: v :: expand v vs y

theorem steps (p : Walk M x xs y) : Walk G x (T.expand x xs y) y := by
  induction xs generalizing x with
  | nil =>
    rw [Walk] at p
    exact T.step p
  | cons a as ih =>
    rw [Walk] at p
    exact ⟨(T.step p.1).1,(T.step p.1).2,ih p.2⟩

theorem twice (x : V) (xs : List V) (y : V) :
    (T.expand x xs y).length + 1 = 2*(xs.length+1) := by
  induction xs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    simp only [expand,List.length_cons]
    have := ih v
    omega

theorem origin (p : Walk M x xs y) {z : V} (hz : z ∈ x :: T.expand x xs y) :
    ∃ a ∈ x :: xs, ∃ b, M a b ∧ (z=a ∨ z=T.mid a b) := by
  induction xs generalizing x with
  | nil =>
    simp only [expand,List.mem_cons,List.not_mem_nil,or_false] at hz
    exact ⟨x,by simp,y,p,hz⟩
  | cons v vs ih =>
    rw [Walk] at p
    rw [expand,List.mem_cons,List.mem_cons] at hz
    rcases hz with h|h|h
    · exact ⟨x,by simp,v,p.1,Or.inl h⟩
    · exact ⟨x,by simp,v,p.1,Or.inr h⟩
    · obtain ⟨a,ha,b,bh,he⟩ := ih p.2 h
      exact ⟨a,List.mem_cons_of_mem x ha,b,bh,he⟩

theorem fresh_mid {u v : V} (uv : M u v) (p : Walk M x xs y)
    (hu : u ∉ x :: xs) (hv : v ∉ x :: xs) :
    T.mid u v ∉ x :: T.expand x xs y := by
  intro hit
  obtain ⟨a,ha,b,ab,e|e⟩ := T.origin p hit
  · exact T.foreign uv ab e
  · rcases T.unique uv ab e with h|h
    · exact hu (h.1.symm ▸ ha)
    · exact hv (h.2.symm ▸ ha)

theorem simple (p : Walk M x xs y) (nd : (x :: xs).Nodup)
    (endpt : y ∉ xs) (short : xs.length = 1 → x ≠ y) :
    (x :: T.expand x xs y).Nodup := by
  induction xs generalizing x with
  | nil =>
    rw [Walk] at p
    simp [expand,(T.foreign p p).symm]
  | cons v vs ih =>
    rw [Walk] at p
    obtain ⟨xout,simple⟩ := List.nodup_cons.mp nd
    obtain ⟨yv,yout⟩ := nmem.mp endpt
    have tail := ih p.2 simple yout (fun _ => Ne.symm yv)
    have ax : x ∉ v :: T.expand v vs y := by
      intro hit
      obtain ⟨a,ha,b,ab,e|e⟩ := T.origin p.2 hit
      · exact xout (e.symm ▸ ha)
      · exact T.foreign ab p.1 e.symm
    have mx : T.mid x v ∉ v :: T.expand v vs y := by
      cases vs with
      | nil =>
        have eq := short rfl
        have vy : M v y := p.2
        simp only [expand,List.mem_cons,List.not_mem_nil,or_false]
        rintro (e|e)
        · exact T.foreign p.1 vy e
        · rcases T.unique p.1 vy e with h|h
          · exact xout (by simp [h.1])
          · exact eq h.1
      | cons w ws =>
        have vw : M v w := p.2.1
        have xaway : x ∉ w :: ws := (nmem.mp xout).2
        have vaway := (List.nodup_cons.mp simple).1
        rw [expand,List.mem_cons,List.mem_cons]
        rintro (e|e|e)
        · exact T.foreign p.1 vw e
        · rcases T.unique p.1 vw e with h|h
          · exact xout (by simp [h.1])
          · exact xaway (by simp [h.1])
        · exact T.fresh_mid p.1 p.2.2 xaway vaway e
    rw [expand]
    exact List.nodup_cons.mpr
      ⟨nmem.mpr ⟨(T.foreign p.1 p.1).symm,ax⟩,
        List.nodup_cons.mpr ⟨mx,tail⟩⟩

include T in
theorem lift {n : Nat} (p : Cycle M n) : Cycle G (2*n) := by
  obtain ⟨len,x,xs,path,nd,eq⟩ := p
  exact ⟨by omega,x,T.expand x xs x,T.steps path,
    T.simple path nd (List.nodup_cons.mp nd).1 (by omega), by rw [T.twice,eq]⟩

include T in
theorem transfer (h : Avoids G) : Avoids M := by
  intro k hk cyc
  apply h (k+1) (by omega)
  rw [Nat.pow_succ,Nat.mul_comm]
  exact T.lift cyc

end Once
end EG
