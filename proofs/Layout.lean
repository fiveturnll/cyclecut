import Windows
namespace TwoWindows
open K
variable {v m : Nat}
def size (v m : Nat) : Int := (v:Int)+3*m
def rank : Fin v ⊕ Fin m → Int
| .inl i => (i.val:Int)
| .inr j => (v:Int)+j.val

theorem rankInj (i j : Fin v ⊕ Fin m) (e : rank i = rank j) : i=j := by
  cases i <;> cases j <;> simp_all [rank,Fin.ext_iff] <;> omega

def clock (i : Fin v ⊕ Fin m) := (4*size v m)*(rank i+1)
theorem spacing (hn : 4 ≤ size v m) (i j : Fin v ⊕ Fin m) (ne : i ≠ j) :
    clock i+4*size v m ≤ clock j ∨ clock j+4*size v m ≤ clock i := by
  have d : rank i ≠ rank j := fun h => ne (rankInj i j h)
  have z : 0 ≤ 4*size v m := by omega
  unfold clock
  by_cases a : rank i < rank j
  · left
    have t := Int.mul_le_mul_of_nonneg_left (show rank i+1+1 ≤ rank j+1 by omega) z
    rw [Int.mul_add _ (rank i+1),Int.mul_one] at t
    exact t
  · right
    have t := Int.mul_le_mul_of_nonneg_left (show rank j+1+1 ≤ rank i+1 by omega) z
    rw [Int.mul_add _ (rank j+1),Int.mul_one] at t
    exact t

def location (d : Fin m) (k : K) (v : Nat) : Int := (v:Int)+3*d.val+idx k

def concrete (hn : 4 ≤ size v m) (var : Fin m → K → Fin v) (sign : Fin m → K → Bool) :
    Instance (Fin v) (Fin m) where
  n := size v m
  hn := hn
  var := var
  sign := sign
  base := clock
  sep := spacing hn
  pos := fun d k => location d k v
  order := by intros; unfold location; omega

theorem indexRange (k : K) : 0 ≤ idx k ∧ idx k ≤ 2 := by cases k <;> decide
theorem locationRange (d : Fin m) (k : K) (v : Nat) :
    (v:Int) ≤ location d k v ∧ location d k v < size v m := by
  have := indexRange k
  unfold location size
  omega
theorem locationInj (d e : Fin m) (i j : K) (v : Nat)
    (h : location d i v = location e j v) : d=e ∧ i=j := by
  have := indexRange i
  have := indexRange j
  unfold location at h
  have t : d=e := Fin.ext (by omega)
  refine ⟨t,?_⟩
  cases i <;> cases j <;> simp_all [idx] <;> omega

theorem startBound (hn : 4 ≤ size v m) (i : Fin v ⊕ Fin m) :
    4*size v m ≤ clock i := by
  have h : 0 ≤ rank i := by cases i <;> simp [rank] <;> omega
  have t := Int.mul_le_mul_of_nonneg_left (show 1 ≤ rank i+1 by omega)
    (show 0 ≤ 4*size v m by omega)
  simpa [clock] using t

-- Clock times, with actual forward and wrap-around travel inequalities.
def travel (n p q t u : Int) := t+(q-p) ≤ u ∨ u+(n-q+p) ≤ t

def Timed (F : Instance (Fin v) (Fin m)) :=
  ∃ (t : Fin v → Int) (u : Fin m → K → Int),
    (∀ i, (i.val:Int) ≤ t i ∧ guardOK F i (t i-i.val)) ∧
    (∀ d k, F.pos d k ≤ u d k ∧
       (litOK F d k (u d k-F.pos d k) ∨ backOK F d k (u d k-F.pos d k))) ∧
    (∀ i j, i.val < j.val → travel F.n i.val j.val (t i) (t j)) ∧
    (∀ i d k, travel F.n i.val (F.pos d k) (t i) (u d k)) ∧
    (∀ d e i j, F.pos d i < F.pos e j →
      travel F.n (F.pos d i) (F.pos e j) (u d i) (u e j))

theorem guardBand (F : Instance (Fin v) (Fin m)) (i : Fin v) (x : Int)
    (h : guardOK F i x) : Band F (.inl i) x := by
  obtain ⟨b,e⟩ := h
  have := F.hn
  unfold Band
  cases b <;> simp [inside,guardStart] at e <;> omega

theorem timedIff (F : Instance (Fin v) (Fin m)) (start : ∀ i, 4*F.n ≤ F.base i) :
    Timed F ↔ Sat F := by
  rw [← equivalence]
  constructor
  · rintro ⟨t,u,h,k,_,p,q⟩
    refine ⟨fun i => t i-i.val,fun d i => u d i-F.pos d i,
      fun i => (h i).2,fun d i => (k d i).2,?_,?_,?_⟩
    · intro i j ne
      exact apart F (by simpa using ne) (guardBand F i _ (h i).2) (guardBand F j _ (h j).2)
    · exact fun i d slot => (phaseLaw _ _ _ _ _).mp (p i d slot)
    · exact fun d e i j z => (phaseLaw _ _ _ _ _).mp (q d e i j z)
  · rintro ⟨g,o,h,k,l,p,q⟩
    have hn := F.hn
    refine ⟨fun i => g i+i.val,fun d i => o d i+F.pos d i,?_,?_,?_,?_,?_⟩
    · intro i
      have b := guardBand F i _ (h i)
      have := start (.inl i)
      unfold Band at b
      exact ⟨by dsimp only; omega,by simpa using h i⟩
    · intro d i
      refine ⟨?_,by simpa using k d i⟩
      dsimp only
      rcases k d i with a|a
      · have := start (.inl (F.var d i))
        unfold litOK inside literalStart at a
        split at a <;> omega
      · have := start (.inr d)
        cases i <;> simp [backOK,inside,localStart] at a <;> omega
    · intro i j lt
      apply (phaseLaw _ _ _ _ _).mpr
      simpa using l i j (by intro e; subst j; omega)
    · intro i d slot
      apply (phaseLaw _ _ _ _ _).mpr
      simpa using p i d slot
    · intro d e i j z
      apply (phaseLaw _ _ _ _ _).mpr
      simpa using q d e i j z

theorem concreteIff (hn : 4 ≤ size v m) (var : Fin m → K → Fin v)
    (sign : Fin m → K → Bool) :
    Timed (concrete hn var sign) ↔
    ∃ bits : Fin v → Bool, ∀ d, ∃ i, bits (var d i) = sign d i :=
  timedIff (concrete hn var sign) (startBound hn)

#print axioms concreteIff
#print axioms locationRange
#print axioms locationInj
end TwoWindows
