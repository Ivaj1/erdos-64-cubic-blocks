import Detours

namespace Rail
open EG
variable {R : Type}

/-- An edge in level i of a matching. All other vertices are active on
intervals. Only active sites support vertical steps. -/
structure System (R : Type) where
  on : ℕ → R → Prop
  link : ℕ → R → R → Prop
  ends : ∀ {i x y}, link i x y → on i x ∧ on i y ∧ x ≠ y
  flip : ∀ {i x y}, link i x y → link i y x
  unique : ∀ {i x y z}, link i x y → link i x z → y=z
  interval : ∀ {i j k x}, i ≤ j → j ≤ k → on i x → on k x → on j x

variable {S : System R} {r x y z : R} {s t u c d : ℕ}

/-- Physical graph. Inactive sites are isolated. -/
def System.graph (S : System R) (p q : ℕ × R) : Prop :=
  (p.1 = q.1 ∧ S.link p.1 p.2 q.2) ∨
  (p.2 = q.2 ∧ S.on p.1 p.2 ∧ S.on q.1 q.2 ∧ (p.1+1=q.1 ∨ q.1+1=p.1))

/-- Move on all layers strictly after s, through t. The label r is
reserved for the return path and cannot be used by this traveller. -/
inductive Trip (S : System R) (r : R) (s : ℕ) (x : R) : ℕ → R → ℕ → Prop where
  | first (a : S.on s x) (b : x ≠ r) : Trip S r s x s x 0
  | wait {t y c} (p : Trip S r s x t y c) (a : S.on (t+1) y) :
      Trip S r s x (t+1) y c
  | use {t y z c} (p : Trip S r s x t y c) (e : S.link (t+1) y z) (b : z ≠ r) :
      Trip S r s x (t+1) z (c+1)

theorem Trip.last (p : Trip S r s x t y c) : s ≤ t ∧ S.on t y ∧ y ≠ r := by
  induction p with
  | first a b => exact ⟨le_rfl,a,b⟩
  | wait _ a ih => exact ⟨by omega,a,ih.2.2⟩
  | use _ h b ih => exact ⟨by omega,(S.ends h).2.1,b⟩

theorem Trip.follow (p : Trip S r s x t y c) (q : Trip S r t y u z d) :
    Trip S r s x u z (c+d) := by
  induction q with
  | first => exact p
  | wait _ a ih => exact .wait ih a
  | use _ e b ih => exact .use ih e b

theorem Trip.straight (p : Trip S r s x t y c) (tu : t ≤ u) (hu : S.on u y) :
    Trip S r s x u y c := by
  induction u,tu using Nat.le_induction with
  | base => exact p
  | succ j prev ih =>
    exact .wait (ih (S.interval prev (by omega) p.last.2.1 hu)) hu

/-- Build the outward walk starting with the bottom rung. -/
theorem outward (e : S.link 0 r x) (p : Trip S r 0 x t y c) :
    ∃ a, Walk S.graph (0,r) a (t,y) ∧ a.length=t+c ∧
      (a++[(t,y)]).Nodup ∧ ∀ v ∈ a++[(t,y)], v.1 ≤ t ∧ v.2 ≠ r := by
  induction p with
  | first a b => exact ⟨[],.inl ⟨rfl,e⟩,rfl,by simp,by simp [b]⟩
  | @wait j k m q h ih =>
    obtain ⟨a,w,l,nd,b⟩ := ih
    have v : S.graph (j,k) (j+1,k) := .inr ⟨rfl,q.last.2.1,h,.inl rfl⟩
    refine ⟨a++[(j,k)], glue w (b:=[]) v,by simp; omega,?_,?_⟩
    · apply List.nodup_append.mpr
      refine ⟨nd,by simp,?_⟩
      intro f hf g hg eq
      have hl := (b f hf).1
      simp only [List.mem_singleton] at hg
      rw [eq,hg] at hl
      omega
    · intro f hf
      rcases List.mem_append.mp hf with hf|hf
      · exact ⟨(b f hf).1.trans (by omega),(b f hf).2⟩
      · rw [List.mem_singleton.mp hf]
        exact ⟨le_rfl,q.last.2.2⟩
  | @use j k z m q h no ih =>
    obtain ⟨a,w,l,nd,b⟩ := ih
    have v : S.graph (j,k) (j+1,k) := .inr ⟨rfl,q.last.2.1,(S.ends h).1,.inl rfl⟩
    have f : Walk S.graph (j,k) [(j+1,k)] (j+1,z) := ⟨v,.inl ⟨rfl,h⟩⟩
    refine ⟨a++[(j,k),(j+1,k)], glue w f,by simp; omega,?_,?_⟩
    · rw [List.append_assoc]
      change (a ++ [(j,k),(j+1,k),(j+1,z)]).Nodup
      rw [show a ++ [(j,k),(j+1,k),(j+1,z)] =
        (a++[(j,k)])++[(j+1,k),(j+1,z)] by simp]
      refine List.nodup_append.mpr ⟨nd,by simp [(S.ends h).2.2],?_⟩
      intro i hi u hu eq
      have hl := (b i hi).1
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with g|g <;> rw [eq,g] at hl <;> omega
    · intro i hi
      have hh : i ∈ (a++[(j,k)])++[(j+1,k),(j+1,z)] := by simpa using hi
      rcases List.mem_append.mp hh with h0|h0
      · exact ⟨(b i h0).1.trans (by omega),(b i h0).2⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h0
        rcases h0 with h0|h0
        · rw [h0]; exact ⟨le_rfl,q.last.2.2⟩
        · rw [h0]; exact ⟨le_rfl,no⟩

theorem home (base : S.on 0 r) (top : S.on (t+1) r) :
    ∃ a, Walk S.graph (t+1,r) a (0,r) ∧ a.length=t ∧
        a.Nodup ∧ ∀ i ∈ a, 0 < i.1 ∧ i.1 ≤ t ∧ i.2 = r := by
  induction t with
  | zero => exact ⟨[],.inr ⟨rfl,top,base,.inr rfl⟩,rfl,by simp,by simp⟩
  | succ i ih =>
    have u : S.on (i+1) r := S.interval (by omega) (by omega) base top
    obtain ⟨a,w,l,nd,b⟩ := ih u
    refine ⟨(i+1,r)::a,⟨.inr ⟨rfl,top,u,.inr rfl⟩,w⟩,by simp [l],?_,?_⟩
    · exact List.nodup_cons.mpr ⟨fun h => (Nat.not_succ_le_self i) (b _ h).2.1,nd⟩
    · intro v hv
      rcases List.mem_cons.mp hv with h|h
      · rw [h]; exact ⟨by simp,le_rfl,rfl⟩
      · exact ⟨(b v h).1,(b v h).2.1.trans (by omega),(b v h).2.2⟩

theorem close (e : S.link 0 r x) (f : S.link (t+1) y r)
    (p : Trip S r 0 x t y c) : Cycle S.graph (2*(t+2)+c) := by
  have q := p.wait (S.ends f).1
  obtain ⟨a,w,l,nd,b⟩ := outward e q
  obtain ⟨d,v,j,m,g⟩ := home (S.ends e).1 (S.ends f).2.1
  have up : Walk S.graph (0,r) (a++[(t+1,y)]) (t+1,r) :=
    glue w (b:=[]) (.inl ⟨rfl,f⟩)
  refine ⟨by omega,(0,r),_,glue up v,?_,by simp [l,j]; omega⟩
  have bot : (0,r) ∉ a++[(t+1,y)] := fun h => (b _ h).2 rfl
  have dn : ((t+1,r)::d).Nodup :=
    List.nodup_cons.mpr ⟨fun h => Nat.not_succ_le_self t (g _ h).2.1,m⟩
  have all : ∀ z ∈ (t+1,r)::d, 0 < z.1 ∧ z.2=r := by
    intro z hz
    rcases List.mem_cons.mp hz with h|h
    · rw [h]; exact ⟨by simp,rfl⟩
    · exact ⟨(g _ h).1,(g _ h).2.2⟩
  refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨nd,dn,?_⟩⟩
  · intro hh
    rcases List.mem_append.mp hh with h|h
    · exact bot h
    · exact (Nat.lt_irrefl 0) (all _ h).1
  · intro i hi z hz eq
    have zi := (b i hi).2
    rw [eq] at zi
    exact zi (all z hz).2

end Rail
