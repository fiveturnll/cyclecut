import Layout
namespace TwoWindows
abbrev Event := Int × Int
def validPos (n : Int) (x : Event) := 0 ≤ x.1 ∧ x.1 < n
def dist (n p q : Int) := if p ≤ q then q-p else n+q-p
def leg (n : Int) (x y : Event) := x.2 + dist n x.1 y.1 ≤ y.2
def pair (n : Int) (x y : Event) := leg n x y ∨ leg n y x
def origin : Event := (0,0)
def path (n : Int) : Event → List Event → Prop
| _,[] => True
| x,y::ys => leg n x y ∧ path n y ys

theorem legTrans {n : Int} {x y z : Event} (a : validPos n x) (b : validPos n y)
    (c : validPos n z) (p : leg n x y) (q : leg n y z) : leg n x z := by
  unfold validPos at *
  unfold leg dist at *
  split at p <;> split at q <;> split <;> omega

theorem earlier {n : Int} {x y : Event} (a : validPos n x) (b : validPos n y)
    (h : pair n x y) (e : x.2 ≤ y.2) : leg n x y := by
  rcases h with t|t
  · exact t
  · unfold validPos at *
    unfold leg dist at *
    split at t <;> split <;> omega

theorem pathPairs {n : Int} {x : Event} {L : List Event}
    (a : validPos n x) (b : ∀ y ∈ L, validPos n y) (p : path n x L) :
    (∀ y ∈ L, leg n x y) ∧ (∀ y ∈ L, ∀ z ∈ L, pair n y z) := by
  induction L generalizing x with
  | nil => simp
  | cons y ys ih =>
    have vy := b y (by simp)
    have tail := fun z (u : z ∈ ys) => b z (List.mem_cons_of_mem _ u)
    obtain ⟨xy,t⟩ := p
    obtain ⟨r,s⟩ := ih vy tail t
    constructor
    · intro z u
      rcases List.mem_cons.mp u with e|v
      · exact e.symm ▸ xy
      · exact legTrans a vy (tail _ v) xy (r _ v)
    · intro z u w v
      rcases List.mem_cons.mp u with rfl|i <;> rcases List.mem_cons.mp v with rfl|j
      · left; simp [leg,dist]
      · exact Or.inl (r _ j)
      · exact Or.inr (r _ i)
      · exact s _ i _ j

def byTime (x y : Event) := decide (x.2 ≤ y.2)
theorem sortedPath {n : Int} {x : Event} {L : List Event}
    (b : ∀ y ∈ L, validPos n y) (p : ∀ y ∈ L, leg n x y)
    (q : ∀ y ∈ L, ∀ z ∈ L, pair n y z)
    (s : L.Pairwise (fun y z => byTime y z = true)) : path n x L := by
  induction L generalizing x with
  | nil => trivial
  | cons y ys ih =>
    obtain ⟨t,u⟩ := List.pairwise_cons.mp s
    have mem := fun z (v : z ∈ ys) => List.mem_cons_of_mem y v
    have hy : y ∈ y::ys := by simp
    exact ⟨p y hy,ih (fun z v => b z (mem z v))
      (fun z v => earlier (b _ hy) (b _ (mem z v)) (q _ hy _ (mem z v))
        (of_decide_eq_true (t z v)))
      (fun z v w l => q _ (mem z v) _ (mem w l)) u⟩

theorem routeIff (n : Int) (hn : 0 < n) (L : List Event) (valid : ∀ y ∈ L, validPos n y) :
    (∃ order, List.Perm order L ∧ path n origin order) ↔
    ((∀ y ∈ L, leg n origin y) ∧ (∀ y ∈ L, ∀ z ∈ L, pair n y z)) := by
  constructor
  · rintro ⟨s,e,h⟩
    obtain ⟨a,b⟩ := pathPairs (by simp [validPos,origin,hn]) (fun y u => valid y (e.mem_iff.mp u)) h
    exact ⟨fun y u => a _ (e.mem_iff.mpr u),
      fun y u z v => b _ (e.mem_iff.mpr u) _ (e.mem_iff.mpr v)⟩
  · rintro ⟨a,b⟩
    refine ⟨L.mergeSort byTime,List.mergeSort_perm _ _,sortedPath ?_ ?_ ?_ ?_⟩
    · exact fun y u => valid _ (List.mem_mergeSort.mp u)
    · exact fun y u => a _ (List.mem_mergeSort.mp u)
    · exact fun y u z v => b _ (List.mem_mergeSort.mp u) _ (List.mem_mergeSort.mp v)
    · exact List.sorted_mergeSort (by simp [byTime]; intros; omega)
        (by simp [byTime]; intros; omega) L

theorem pairTravel {n p q t u : Int} (lt : p < q) :
    pair n (p,t) (q,u) ↔ travel n p q t u := by
  simp only [pair,leg,dist,travel]
  rw [if_pos (by omega),if_neg (by omega)]
  omega

#print axioms routeIff

variable {v m : Nat}
def events (t : Fin v → Int) (u : Fin m → K → Int) : List Event :=
  List.ofFn (fun i => ((i.val:Int),t i)) ++
    (List.ofFn (fun d : Fin m => [K.a,K.c,K.b].map
      (fun k => (location d k v,u d k)))).flatten

theorem eventMem (t : Fin v → Int) (u : Fin m → K → Int) (x : Event) :
    x ∈ events t u ↔ (∃ i, ((i.val:Int),t i) = x) ∨
      ∃ d k, (location d k v,u d k) = x := by
  rw [events,List.mem_append,List.mem_ofFn,List.mem_flatten]
  constructor
  · rintro (h|⟨s,e,f⟩)
    · exact Or.inl h
    · obtain ⟨d,rfl⟩ := List.mem_ofFn.mp e
      obtain ⟨k,_,q⟩ := List.mem_map.mp f
      exact Or.inr ⟨d,k,q⟩
  · rintro (h|⟨d,k,rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_,List.mem_ofFn.mpr ⟨d,rfl⟩,
        List.mem_map.mpr ⟨k,by cases k <;> simp,rfl⟩⟩

theorem pairSwap {n : Int} {x y : Event} (h : pair n x y) : pair n y x := Or.symm h
theorem pairSelf (n : Int) (x : Event) : pair n x x := by left; simp [leg,dist]
theorem rootLeg {n p t : Int} (h : 0 ≤ p) : leg n origin (p,t) ↔ p ≤ t := by
  simp [leg,origin,dist,h]

def Full (F : Instance (Fin v) (Fin m)) :=
  ∃ (t : Fin v → Int) (u : Fin m → K → Int),
    (∀ i, guardOK F i (t i-i.val)) ∧
    (∀ d k, litOK F d k (u d k-location d k v) ∨ backOK F d k (u d k-location d k v)) ∧
    ∃ order, List.Perm order (events t u) ∧ path (size v m) origin order

theorem fullIff (hn : 4 ≤ size v m) (var : Fin m → K → Fin v)
    (sign : Fin m → K → Bool) :
    Full (concrete hn var sign) ↔
    ∃ bits : Fin v → Bool, ∀ d, ∃ i, bits (var d i) = sign d i := by
  rw [← concreteIff hn var sign]
  have valid : ∀ (t : Fin v → Int) (u : Fin m → K → Int), ∀ x ∈ events t u,
      validPos (size v m) x := by
    intro t u x h
    rcases (eventMem t u x).mp h with ⟨i,rfl⟩|⟨d,k,rfl⟩
    · unfold validPos size; dsimp only; omega
    · have := locationRange d k v
      unfold validPos; dsimp only; omega
  have gm := fun (t : Fin v → Int) (u : Fin m → K → Int) i =>
    (eventMem t u _).mpr (Or.inl ⟨i,rfl⟩)
  have om := fun (t : Fin v → Int) (u : Fin m → K → Int) d k =>
    (eventMem t u _).mpr (Or.inr ⟨d,k,rfl⟩)
  constructor
  · rintro ⟨t,u,g,o,w⟩
    obtain ⟨r,p⟩ := (routeIff _ (by omega) _ (valid t u)).mp w
    refine ⟨t,u,fun i => ⟨(rootLeg (by omega)).mp (r _ (gm t u i)),g i⟩,?_,?_,?_,?_⟩
    · intro d k
      have := locationRange d k v
      exact ⟨(rootLeg (p:=location d k v) (by omega)).mp (r _ (om t u d k)),o d k⟩
    · intro i j l
      exact (pairTravel (by omega)).mp (p _ (gm t u i) _ (gm t u j))
    · intro i d k
      have := locationRange d k v
      exact (pairTravel (q:=location d k v) (by omega)).mp (p _ (gm t u i) _ (om t u d k))
    · intro d e i j l
      exact (pairTravel l).mp (p _ (om t u d i) _ (om t u e j))
  · rintro ⟨t,u,g,o,gg,go,oo⟩
    have cross : ∀ i d k, pair (size v m) ((i.val:Int),t i) (location d k v,u d k) := by
      intro i d k
      have := locationRange d k v
      exact (pairTravel (by omega)).mpr (go i d k)
    refine ⟨t,u,fun i => (g i).2,fun d k => (o d k).2,
      (routeIff _ (by omega) _ (valid t u)).mpr ⟨?_,?_⟩⟩
    · intro x h
      rcases (eventMem t u x).mp h with ⟨i,rfl⟩|⟨d,k,rfl⟩
      · exact (rootLeg (by omega)).mpr (g i).1
      · have := locationRange d k v
        exact (rootLeg (by omega)).mpr (o d k).1
    · intro x hx y hy
      rcases (eventMem t u x).mp hx with ⟨i,rfl⟩|⟨d,k,rfl⟩ <;>
        rcases (eventMem t u y).mp hy with ⟨j,rfl⟩|⟨e,l,rfl⟩
      · by_cases a : i.val < j.val
        · exact (pairTravel (by omega)).mpr (gg i j a)
        by_cases b : j.val < i.val
        · exact pairSwap ((pairTravel (by omega)).mpr (gg j i b))
        have eq : i=j := Fin.ext (by omega)
        subst j
        exact pairSelf _ _
      · exact cross _ _ _
      · exact pairSwap (cross _ _ _)
      · by_cases h : location d k v < location e l v
        · exact (pairTravel h).mpr (oo d e k l h)
        by_cases h' : location e l v < location d k v
        · exact pairSwap ((pairTravel h').mpr (oo e d l k h'))
        obtain ⟨rfl,rfl⟩ := locationInj d e k l v (by omega)
        exact pairSelf _ _

#print axioms fullIff
end TwoWindows
