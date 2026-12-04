import Std
namespace TwoWindows
-- Phases are service time minus clockwise position on a unit directed cycle.
-- For distinct p<q, two services are compatible exactly under 'ok'.
def ok (n a b : Int) := a ≤ b ∨ b+n ≤ a
theorem phaseLaw (n p q t u : Int) :
    (t+(q-p) ≤ u ∨ u+(n-q+p) ≤ t) ↔ ok n (t-p) (u-q) := by
  unfold ok
  omega

inductive K where | a | c | b deriving DecidableEq, Repr
open K
def idx : K → Int | a => 0 | c => 1 | b => 2
def inside (t x : Int) := t ≤ x ∧ x ≤ t+1
def localStart (n : Int) : K → Int
| a => 0
| c => n-2
| b => -1

theorem noTriple (n s x y z : Int) (hn : 4 ≤ n)
    (u : inside (s+localStart n a) x) (v : inside (s+localStart n c) y)
    (w : inside (s+localStart n b) z) (p : ok n x z) (q : ok n y z) : False := by
  simp only [localStart,inside,ok] at *
  omega

-- Omit the chosen true literal. The remaining two use a compatible pair.
def fallback (n : Int) (skipK k : K) : Int :=
  match k with
  | a => 0
  | c => n-1
  | b => if skipK = a then -1 else 0

theorem localAllowed (n s : Int) (skipK k : K) :
    inside (s+localStart n k) (s+fallback n skipK k) := by
  cases skipK <;> cases k <;> simp [localStart,fallback,inside] <;> omega

theorem localPair (n s : Int) (_hn : 4 ≤ n) (skipK i j : K)
    (hi : i ≠ skipK) (hj : j ≠ skipK) (lt : idx i < idx j) :
    ok n (s+fallback n skipK i) (s+fallback n skipK j) := by
  cases skipK <;> cases i <;> cases j <;>
    simp_all [idx,ok,fallback] <;> omega

def guardStart (n : Int) (bit : Bool) := if bit then 0 else n-2
def literalStart (bit : Bool) : Int := if bit then 0 else -2
def guardPick (n : Int) (bit : Bool) := if bit then 0 else n-1
def literalPick (bit : Bool) : Int := if bit then 0 else -1

theorem excludes (n s x y : Int) (hn : 4 ≤ n) (u v : Bool)
    (h : inside (s+guardStart n u) x) (k : inside (s+literalStart v) y)
    (t : ok n x y) : u = v := by
  cases u <;> cases v <;> simp_all [inside,guardStart,literalStart,ok] <;> omega

variable {V C : Type}
structure Instance (V C : Type) where
  n : Int
  hn : 4 ≤ n
  var : C → K → V
  sign : C → K → Bool
  base : V ⊕ C → Int
  sep : ∀ i j, i ≠ j → base i + 4*n ≤ base j ∨ base j + 4*n ≤ base i
  pos : C → K → Int
  order : ∀ d i j, pos d i < pos d j ↔ idx i < idx j

def Sat (F : Instance V C) :=
  ∃ bits : V → Bool, ∀ d, ∃ i, bits (F.var d i) = F.sign d i

def guardOK (F : Instance V C) (v : V) (x : Int) :=
  ∃ bit, inside (F.base (.inl v)+guardStart F.n bit) x
def litOK (F : Instance V C) (d : C) (i : K) (x : Int) :=
  inside (F.base (.inl (F.var d i))+literalStart (F.sign d i)) x
def backOK (F : Instance V C) (d : C) (i : K) (x : Int) :=
  inside (F.base (.inr d)+localStart F.n i) x

-- All variable positions precede all occurrence positions. The guard pair
-- condition uses both orders because guard phases from different blocks
-- are always far enough apart, independent of their physical ordering.
def Feasible (F : Instance V C) :=
  ∃ (g : V → Int) (o : C → K → Int),
    (∀ v, guardOK F v (g v)) ∧
    (∀ d i, litOK F d i (o d i) ∨ backOK F d i (o d i)) ∧
    (∀ v w, v ≠ w → ok F.n (g v) (g w)) ∧
    (∀ v d i, ok F.n (g v) (o d i)) ∧
    (∀ d e i j, F.pos d i < F.pos e j → ok F.n (o d i) (o e j))

theorem sound (F : Instance V C) (h : Feasible F) : Sat F := by
  obtain ⟨g,o,gu,ou,_,go,oo⟩ := h
  let bits := fun v => Classical.choose (gu v)
  refine ⟨bits,fun d => ?_⟩
  apply Classical.byContradiction
  intro no
  have must : ∀ i, backOK F d i (o d i) := by
    intro i
    rcases ou d i with l|r
    · exact False.elim (no ⟨i,excludes F.n _ _ _ F.hn _ _
        (Classical.choose_spec (gu (F.var d i))) l (go _ d i)⟩)
    · exact r
  exact noTriple F.n _ _ _ _ F.hn (must a) (must c) (must b)
    (oo d d a b ((F.order d a b).mpr (by decide)))
    (oo d d c b ((F.order d c b).mpr (by decide)))

def Band (F : Instance V C) (s : V ⊕ C) (x : Int) :=
  F.base s-2 ≤ x ∧ x ≤ F.base s+F.n
theorem apart (F : Instance V C) {i j : V ⊕ C} {x y : Int}
    (ne : i ≠ j) (u : Band F i x) (v : Band F j y) : ok F.n x y := by
  have := F.sep i j ne
  have hn := F.hn
  unfold Band at *
  unfold ok
  omega

theorem complete (F : Instance V C) (h : Sat F) : Feasible F := by
  obtain ⟨bits,h⟩ := h
  let pick := fun d => Classical.choose (h d)
  have sat : ∀ d, bits (F.var d (pick d)) = F.sign d (pick d) :=
    fun d => Classical.choose_spec (h d)
  let g := fun v => F.base (.inl v)+guardPick F.n (bits v)
  let l := fun v => F.base (.inl v)+literalPick (bits v)
  let f := fun d i => F.base (.inr d)+fallback F.n (pick d) i
  let o := fun d i => if i = pick d then l (F.var d i) else f d i
  have hn := F.hn
  have gb : ∀ v, Band F (.inl v) (g v) := by
    intro v
    simp only [Band,g,guardPick]
    split <;> omega
  have lb : ∀ v, Band F (.inl v) (l v) := by
    intro v
    simp only [Band,l,literalPick]
    split <;> omega
  have fb : ∀ d i, Band F (.inr d) (f d i) := by
    intro d i
    cases i <;> simp [Band,f,fallback] <;> try split
    all_goals omega
  refine ⟨g,o,?_,?_,?_,?_,?_⟩
  · intro v
    refine ⟨bits v,?_⟩
    simp only [inside,g,guardPick,guardStart]
    split <;> omega
  · intro d i
    unfold o
    split
    · rename_i e
      subst i
      left
      simp only [litOK,l,sat,inside,literalStart,literalPick]
      split <;> omega
    · exact Or.inr (localAllowed _ _ _ _)
  · exact fun v w ne => apart F (by simpa using ne) (gb v) (gb w)
  · intro v d i
    unfold o
    split
    · by_cases e : v = F.var d i
      · rw [e]
        simp only [ok,g,l,guardPick,literalPick]
        split <;> omega
      · exact apart F (by simpa using e) (gb _) (lb _)
    · exact apart F (by simp) (gb _) (fb _ _)
  · intro d e i j lt
    unfold o
    split <;> split
    · by_cases eq : F.var d i = F.var e j
      · rw [eq]; exact Or.inl (Int.le_refl _)
      · exact apart F (by simpa using eq) (lb _) (lb _)
    · exact apart F (by simp) (lb _) (fb _ _)
    · exact apart F (by simp) (fb _ _) (lb _)
    · rename_i hi hj
      by_cases eq : d = e
      · subst e
        exact localPair _ _ hn _ _ _ hi hj ((F.order d i j).mp lt)
      · exact apart F (by simpa using eq) (fb _ _) (fb _ _)

theorem equivalence (F : Instance V C) : Feasible F ↔ Sat F :=
  ⟨sound F,complete F⟩
#print axioms equivalence
end TwoWindows
