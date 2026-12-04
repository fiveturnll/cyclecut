import Core
namespace CycleCut

structure Ring where
  n : Nat
  pos : 0 < n
  edge : Nat → Nat

structure Job where
  v : Nat
  r : Nat
  d : Nat
  w : Nat
  ok : r ≤ d

def D (g : Ring) : Nat → Nat
| 0 => 0
| i+1 => D g i + g.edge (i % g.n)

theorem dLap (g : Ring) (i : Nat) : D g (i+g.n) = D g i + D g g.n := by
  induction i with
  | zero => simp [D]
  | succ i ih =>
    rw [Nat.succ_add,D,ih,Nat.add_mod_right,D.eq_2]
    omega

def Good (x : Nat → Nat) := x 0 = 0 ∧ Mono x
def AtPos (g : Ring) (x : Nat → Nat) (a : Job) (i : Nat) :=
  i % g.n = a.v ∧ D g i + x i ≤ a.d ∧ a.r ≤ D g i + x (i+1)
def Hit (g : Ring) (x : Nat → Nat) (L : Nat) (a : Job) :=
  ∃ i, i < L ∧ AtPos g x a i

-- Forget one unmarked lap and spend its time at the seam.
def splice (g : Ring) (x : Nat → Nat) (b j : Nat) :=
  if j ≤ b then x j else x (j+g.n) + D g g.n

theorem spliceGood (g : Ring) (x : Nat → Nat) (h : Good x) (b : Nat) :
    Good (splice g x b) := by
  refine ⟨by simp [splice,h.1],?_⟩
  intro i j ij
  have a := h.2 i j ij
  have c := h.2 i (j+g.n) (by omega)
  have e := h.2 (i+g.n) (j+g.n) (by omega)
  unfold splice
  split <;> split <;> omega

theorem preserve (g : Ring) (x : Nat → Nat) (h : Good x) (a : Job)
    (i b : Nat) (p : AtPos g x a i) (outside : i < b ∨ b+g.n ≤ i) :
    ∃ j, j < max b (i+1-g.n) ∧ AtPos g (splice g x b) a j := by
  rcases outside with l|l
  · refine ⟨i,by omega,?_⟩
    simpa [AtPos,splice,Nat.le_of_lt l,show i+1 ≤ b by omega] using p
  · let j := i-g.n
    have e : i = j+g.n := by unfold j; omega
    have jb : b ≤ j := by omega
    have ar : splice g x b j ≤ x (j+g.n)+D g g.n := by
      have := h.2 j (j+g.n) (by omega)
      unfold splice
      split <;> omega
    have dep : splice g x b (j+1) = x (j+g.n+1)+D g g.n := by
      rw [splice,if_neg (by omega),show j+1+g.n=j+g.n+1 by omega]
    rw [e] at p
    unfold AtPos at p
    rw [Nat.add_mod_right,dLap] at p
    refine ⟨j,by omega,p.1,by omega,by omega⟩

theorem subsetSize (u v : List Nat) (nd : u.Nodup) (sub : ∀ t ∈ u, t ∈ v) :
    u.length ≤ v.length := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    obtain ⟨out,nd'⟩ := List.nodup_cons.mp nd
    have av := sub a (by simp)
    have ne : v ≠ [] := by intro q; simp [q] at av
    have t := ih (v.erase a) nd' (by
      intro k ku
      have ka : k ≠ a := by intro e; subst k; exact out ku
      exact (List.mem_erase_of_ne ka).mpr (sub k (by simp [ku])))
    rw [List.length_erase_of_mem av] at t
    cases v <;> simp_all

theorem marks (g : Ring) (x : Nat → Nat) (L : Nat) (as : List Job) :
    ∃ ms : List Nat, ms.length ≤ as.length ∧ ∀ a ∈ as, Hit g x L a →
      ∃ i, i < L ∧ AtPos g x a i ∧ i/g.n ∈ ms := by
  induction as with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons a as ih =>
    obtain ⟨ms,h,t⟩ := ih
    by_cases k : Hit g x L a
    · obtain ⟨i,u,p⟩ := k
      refine ⟨i/g.n::ms,by simp [h],?_⟩
      intro j mem got
      rcases List.mem_cons.mp mem with rfl|v
      · exact ⟨i,u,p,by simp⟩
      · obtain ⟨w,l,f,z⟩ := t j v got
        exact ⟨w,l,f,by simp [z]⟩
    · refine ⟨ms,by simp; omega,?_⟩
      intro j mem got
      rcases List.mem_cons.mp mem with rfl|v
      · contradiction
      · exact t j v got

theorem shorten (g : Ring) (as : List Job) (L : Nat) (big : as.length*g.n < L)
    (x : Nat → Nat) (h : Good x) :
    ∃ y K, Good y ∧ K < L ∧ ∀ a ∈ as, Hit g x L a → Hit g y K a := by
  obtain ⟨ms,len,mark⟩ := marks g x L as
  have blank : ∃ k, k ≤ as.length ∧ k ∉ ms := by
    apply Classical.byContradiction
    intro neg
    have t := subsetSize (List.range (as.length+1)) ms List.nodup_range (by
      intro i u
      have := List.mem_range.mp u
      exact Classical.byContradiction (fun no => neg ⟨i,by omega,no⟩))
    simp at t
    omega
  obtain ⟨k,bound,free⟩ := blank
  have pos := g.pos
  have kb := Nat.mul_le_mul_right g.n bound
  refine ⟨splice g x (k*g.n),max (k*g.n) (L-g.n),spliceGood g x h _,by omega,?_⟩
  intro a u got
  obtain ⟨i,l,p,m⟩ := mark a u got
  have ne : i/g.n ≠ k := by intro e; rw [e] at m; exact free m
  have out : i < k*g.n ∨ k*g.n+g.n ≤ i := by
    by_cases q : i/g.n < k
    · exact Or.inl ((Nat.div_lt_iff_lt_mul pos).mp q)
    · have := (Nat.le_div_iff_mul_le pos).mp (show k+1 ≤ i/g.n by omega)
      rw [Nat.add_mul,Nat.one_mul] at this
      exact Or.inr this
  obtain ⟨j,t,e⟩ := preserve g x h a i _ p out
  exact ⟨j,by omega,e⟩

theorem compress (g : Ring) (as : List Job) (L : Nat) (x : Nat → Nat) (h : Good x) :
    ∃ y, Good y ∧ ∀ a ∈ as, Hit g x L a → Hit g y (as.length*g.n) a := by
  induction L using Nat.strongRecOn generalizing x with
  | ind L ih =>
    by_cases big : as.length*g.n < L
    · obtain ⟨z,K,hz,k,t⟩ := shorten g as L big x h
      obtain ⟨y,hy,u⟩ := ih K k z hz
      exact ⟨y,hy,fun a v w => u a v (t a v w)⟩
    · refine ⟨x,h,?_⟩
      rintro a _ ⟨i,l,p⟩
      exact ⟨i,by omega,p⟩

-- Ordinary finite walk, including the last stay. Values beyond last are ignored.
structure Walk (g : Ring) (B : Nat) where
  last : Nat
  A : Nat → Nat
  E : Nat → Nat
  start : A 0 = 0
  valid : ∀ i, i ≤ last → A i ≤ E i ∧ E i ≤ B
  travel : ∀ i, i < last → A (i+1) = E i + g.edge (i % g.n)

def Served {g : Ring} {B : Nat} (w : Walk g B) (a : Job) :=
  ∃ i, i ≤ w.last ∧ i % g.n = a.v ∧ w.A i ≤ a.d ∧ a.r ≤ w.E i

theorem monoStep (f : Nat → Nat) (s : ∀ i, f i ≤ f (i+1)) : Mono f := by
  intro i j h
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (s _)

theorem dMono (g : Ring) : Mono (D g) := by
  apply monoStep
  intro i
  rw [D.eq_2]
  omega

def pad {g : Ring} {B : Nat} (w : Walk g B) : Nat → Nat
| 0 => 0
| i+1 => w.E (min i w.last) - D g (min i w.last)

theorem padTimes {g : Ring} {B : Nat} (w : Walk g B) (i : Nat) (u : i ≤ w.last) :
    D g i + pad w i = w.A i ∧ D g i + pad w (i+1) = w.E i := by
  induction i with
  | zero =>
    have := w.start
    simp [D,pad,this]
  | succ i ih =>
    have t := ih (by omega)
    have e := w.travel i (by omega)
    have a := (w.valid _ u).1
    have h : D g (i+1) + pad w (i+1) = w.A (i+1) := by
      rw [D.eq_2]
      omega
    refine ⟨h,?_⟩
    rw [pad.eq_2,Nat.min_eq_left u]
    omega

theorem padGood {g : Ring} {B : Nat} (w : Walk g B) : Good (pad w) := by
  refine ⟨rfl,monoStep _ ?_⟩
  intro i
  by_cases t : i ≤ w.last
  · have := padTimes w i t
    have := (w.valid i t).1
    omega
  · cases i with
    | zero => omega
    | succ j =>
      simp only [pad,Nat.min_eq_right (show w.last ≤ j by omega),
        Nat.min_eq_right (show w.last ≤ j+1 by omega),Nat.le_refl]

theorem padHit {g : Ring} {B : Nat} (w : Walk g B) (a : Job) :
    Served w a → Hit g (pad w) (w.last+1) a := by
  rintro ⟨i,t,p,u,v⟩
  have e := padTimes w i t
  exact ⟨i,by omega,p,by omega,by omega⟩

theorem lastTrue (P : Nat → Prop) (z : P 0) (N : Nat) :
    ∃ k, k ≤ N ∧ P k ∧ ∀ i, i ≤ N → P i → i ≤ k := by
  induction N with
  | zero => exact ⟨0,Nat.le_refl _,z,by intros; omega⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨n+1,Nat.le_refl _,h,by intros; omega⟩
    · obtain ⟨k,t,p,m⟩ := ih
      refine ⟨k,by omega,p,?_⟩
      intro i l a
      have ne : i ≠ n+1 := by intro e; subst i; contradiction
      exact m i (by omega) a

theorem truncate (g : Ring) (B N : Nat) (x : Nat → Nat) (h : Good x) :
    ∃ w : Walk g B, w.last ≤ N ∧ ∀ a, a.d ≤ B → (Served w a ↔ Hit g x (N+1) a) := by
  obtain ⟨k,kn,ok,top⟩ := lastTrue (fun i => D g i+x i ≤ B)
    (by simp [D,h.1]) N
  have before : ∀ i, i ≤ k → D g i+x i ≤ B := by
    intro i t
    have := dMono g i k t
    have := h.2 i k t
    omega
  let w : Walk g B := {
    last := k
    A := fun i => D g i+x i
    E := fun i => min B (D g i+x (i+1))
    start := by simp [D,h.1]
    valid := by
      intro i t
      have := before i t
      have := h.2 i (i+1) (by omega)
      omega
    travel := by
      intro i t
      have := before (i+1) (by omega)
      rw [D.eq_2] at this ⊢
      omega }
  refine ⟨w,kn,?_⟩
  intro a d
  simp only [Served,Hit,AtPos,w]
  constructor
  · rintro ⟨i,t,p,u,v⟩
    exact ⟨i,by omega,p,u,by omega⟩
  · rintro ⟨i,t,p,u,v⟩
    have := a.ok
    exact ⟨i,top i (by omega) (by omega),p,u,by omega⟩

-- Generate the ordered occurrence lists from the ring itself.
def visits (g : Ring) (v : Nat) : Nat → Nat → List Pair
| _,0 => []
| i,k+1 =>
  let tail := visits g v (i+1) k
  if i % g.n = v then (i,D g i)::tail else tail

theorem visitMem (g : Ring) (v i k : Nat) (p : Pair) :
    p ∈ visits g v i k ↔ i ≤ p.1 ∧ p.1 < i+k ∧ p.1 % g.n = v ∧ p.2 = D g p.1 := by
  induction k generalizing i with
  | zero => simp [visits]; omega
  | succ k ih =>
    rw [visits]
    split
    · rw [List.mem_cons,ih]
      constructor
      · rintro (rfl|t)
        · simp_all
        · exact ⟨by omega,by omega,t.2.2⟩
      · intro t
        by_cases e : p.1 = i
        · exact Or.inl (Prod.ext e (by rw [t.2.2.2,e]))
        · exact Or.inr ⟨by omega,by omega,t.2.2⟩
    · rename_i no
      rw [ih]
      constructor
      · intro t
        exact ⟨by omega,by omega,t.2.2⟩
      · intro t
        have ne : p.1 ≠ i := by intro e; exact no (e ▸ t.2.2.1)
        exact ⟨by omega,by omega,t.2.2⟩

theorem visitChain (g : Ring) (v i k j t : Nat) (ji : j ≤ i) (ti : t ≤ D g i) :
    Chain j t (visits g v i k) := by
  induction k generalizing i j t with
  | zero => trivial
  | succ k ih =>
    have e := dMono g i (i+1) (by omega)
    rw [visits]
    split
    · exact ⟨ji,ti,ih _ _ _ (Nat.le_refl _) e⟩
    · exact ih _ _ _ (by omega) (by omega)

def row (g : Ring) (L : Nat) (a : Job) : Reward :=
  ⟨a.r,a.d,a.w,visits g a.v 0 L,a.ok,visitChain g a.v 0 L 0 0 (by omega) (by simp [D])⟩

def tests (rs : List Reward) : List Pair :=
  rs.flatMap fun a => a.pos.flatMap fun p => [P a.r p,Q a.d p]

theorem testCover (rs : List Reward) : covers (tests rs) rs := by
  intro a u p v
  constructor
  · exact List.mem_flatMap.mpr ⟨a,u,List.mem_flatMap.mpr ⟨p,v,by simp⟩⟩
  · exact List.mem_flatMap.mpr ⟨a,u,List.mem_flatMap.mpr ⟨p,v,by simp⟩⟩

def missed (g : Ring) (L : Nat) (x : Nat → Nat) (a : Job) :=
  miss a.r a.d ((visits g a.v 0 L).map (stay x))

theorem missedFalse (g : Ring) (L : Nat) (x : Nat → Nat) (a : Job) :
    missed g L x a = false ↔ Hit g x L a := by
  unfold missed miss
  rw [Bool.not_eq_false',List.any_eq_true]
  constructor
  · rintro ⟨p,u,t⟩
    obtain ⟨q,v,rfl⟩ := List.mem_map.mp u
    obtain ⟨_,l,e,k⟩ := (visitMem _ _ _ _ _).mp v
    simp only [decide_eq_true_eq,stay,k] at t
    exact ⟨q.1,by omega,e,t⟩
  · rintro ⟨i,l,e,t⟩
    have v : (i,D g i) ∈ visits g a.v 0 L :=
      (visitMem _ _ _ _ _).mpr ⟨by simp,by simpa using l,e,rfl⟩
    exact ⟨_,List.mem_map_of_mem v,decide_eq_true t⟩

noncomputable def penalty {g : Ring} {B : Nat} (w : Walk g B) (a : Job) : Nat := by
  classical
  exact if Served w a then 0 else a.w
noncomputable def walkLoss {g : Ring} {B : Nat} (w : Walk g B) (as : List Job) :=
  (as.map (penalty w)).sum

theorem lossLe {g : Ring} {B : Nat} (w : Walk g B) (as : List Job)
    (x : Nat → Nat) (L : Nat) (h : ∀ a ∈ as, Served w a → Hit g x L a) :
    loss x (as.map (row g L)) ≤ walkLoss w as := by
  classical
  induction as with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    have t := ih (fun j u => h j (List.mem_cons_of_mem _ u))
    change a.w * (missed g L x a).toNat + loss x (as.map (row g L)) ≤
      penalty w a + walkLoss w as
    apply Nat.add_le_add _ t
    unfold penalty
    split
    · rename_i u
      rw [(missedFalse _ _ _ _).mpr (h a (by simp) u)]
      simp
    · cases missed g L x a <;> simp

theorem lossEq {g : Ring} {B : Nat} (w : Walk g B) (as : List Job)
    (x : Nat → Nat) (L : Nat) (h : ∀ a ∈ as, Served w a ↔ Hit g x L a) :
    loss x (as.map (row g L)) = walkLoss w as := by
  classical
  induction as with
  | nil => rfl
  | cons a as ih =>
    have t := ih (fun j u => h j (List.mem_cons_of_mem _ u))
    change a.w * (missed g L x a).toNat + loss x (as.map (row g L)) =
      penalty w a + walkLoss w as
    rw [t]
    have e := (missedFalse g L x a).trans (h a (by simp)).symm
    unfold penalty
    split
    · rename_i u
      rw [e.mpr u]
      simp
    · rename_i u
      have f : missed g L x a = true := by
        cases v : missed g L x a
        · exact False.elim (u (e.mp v))
        · rfl
      simp [f]

def rows (g : Ring) (as : List Job) :=
  as.map (row g (as.length*g.n+1))
def ringCut (g : Ring) (as : List Job) :=
  capacity (tests (rows g as)) (rows g as)

theorem fromWalk {g : Ring} {B : Nat} (w : Walk g B) (as : List Job) :
    ∃ b, ringCut g as b ≤ walkLoss w as := by
  obtain ⟨y,hy,s⟩ := compress g as (w.last+1) (pad w) (padGood w)
  have t : loss y (rows g as) ≤ walkLoss w as := by
    apply lossLe
    intro a u z
    obtain ⟨i,l,e⟩ := s a u (padHit w a z)
    exact ⟨i,by omega,e⟩
  obtain ⟨b,p⟩ := (cutBudget _ _ (testCover (rows g as)) _ (bounded _ y)).mpr
    ⟨y,hy.1,hy.2,Nat.le_refl _⟩
  exact ⟨b,Nat.le_trans p t⟩

theorem bestNat {α : Type} (f : α → Nat) (a : α) : ∃ b, ∀ c, f b ≤ f c := by
  suffices ∀ n, ∀ d, f d ≤ n → ∃ b, ∀ c, f b ≤ f c from this _ a (Nat.le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro d hd
    by_cases h : ∃ c, f c < f d
    · obtain ⟨c,l⟩ := h
      exact ih (f c) (by omega) c (Nat.le_refl _)
    · exact ⟨d,fun c => Nat.le_of_not_gt (fun l => h ⟨c,l⟩)⟩

-- Any minimum dense cut has exactly the loss of an optimal ordinary walk.
theorem ringRecovery (g : Ring) (B : Nat) (as : List Job)
    (clip : ∀ a ∈ as, a.d ≤ B)
    (b : Label) (minCut : ∀ c, ringCut g as b ≤ ringCut g as c) :
    ∃ w : Walk g B, w.last ≤ as.length*g.n ∧
      walkLoss w as = ringCut g as b ∧ ∀ v : Walk g B, walkLoss w as ≤ walkLoss v as := by
  obtain ⟨x,z,m,e,_⟩ := optRecovery _ _ (testCover (rows g as)) b minCut
  obtain ⟨w,len,h⟩ := truncate g B (as.length*g.n) x ⟨z,m⟩
  have eq : walkLoss w as = ringCut g as b :=
    (lossEq w as x _ (fun a u => h a (clip a u))).symm.trans e
  refine ⟨w,len,eq,?_⟩
  intro v
  obtain ⟨c,t⟩ := fromWalk v as
  exact Nat.le_trans (Nat.le_of_eq eq) (Nat.le_trans (minCut c) t)

theorem ringDecision (g : Ring) (B : Nat) (as : List Job)
    (clip : ∀ a ∈ as, a.d ≤ B) (k : Nat) :
    (∃ w : Walk g B, walkLoss w as ≤ k) ↔ (∃ b, ringCut g as b ≤ k) := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨b,u⟩ := fromWalk w as
    exact ⟨b,Nat.le_trans u h⟩
  · rintro ⟨b,h⟩
    obtain ⟨c,minCut⟩ := bestNat (ringCut g as) b
    obtain ⟨w,_,e,_⟩ := ringRecovery g B as clip c minCut
    exact ⟨w,by rw [e]; exact Nat.le_trans (minCut b) h⟩

#print axioms compress
#print axioms truncate
#print axioms ringRecovery
#print axioms ringDecision

theorem lapDistinct (g : Ring) (v i k : Nat) :
    ((visits g v i k).map (fun p => p.1 / g.n)).Nodup := by
  induction k generalizing i with
  | zero => simp [visits]
  | succ k ih =>
    rw [visits]
    split
    · rename_i eq
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih _⟩
      intro bad
      obtain ⟨p,u,e⟩ := List.mem_map.mp bad
      obtain ⟨l,_,r,_⟩ := (visitMem _ _ _ _ _).mp u
      change p.1/g.n = i/g.n at e
      have t := Nat.mod_add_div p.1 g.n
      rw [r,e,← eq,Nat.mod_add_div] at t
      omega
    · exact ih _

theorem visitCount (g : Ring) (v m : Nat) :
    (visits g v 0 (m*g.n+1)).length ≤ m+1 := by
  have u := subsetSize _ (List.range (m+1)) (lapDistinct g v 0 (m*g.n+1)) (by
    intro a t
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp t
    have e := (visitMem _ _ _ _ _).mp h
    apply List.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul g.pos).mpr
    rw [Nat.add_mul,Nat.one_mul]
    have := g.pos
    omega)
  simpa using u

theorem flatBound {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ a ∈ l, (f a).length ≤ k) : (l.flatMap f).length ≤ l.length*k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have t := ih (fun j u => h j (List.mem_cons_of_mem _ u))
    have z := h a (by simp)
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem testCount (g : Ring) (as : List Job) :
    (tests (rows g as)).length ≤ as.length*((as.length+1)*2) := by
  have e : (rows g as).length = as.length := by simp [rows]
  unfold tests
  refine Nat.le_trans (flatBound _ _ ((as.length+1)*2) ?_) (by simp [e])
  intro a h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact Nat.le_trans (flatBound _ _ 2 (by intros; simp))
    (Nat.mul_le_mul_right 2 (visitCount g j.v as.length))

theorem hardCount (ts : List Pair) (b : Label) :
    (violations ts b).length ≤ ts.length*(2+ts.length) := by
  apply flatBound
  intros
  simp; omega

#print axioms testCount
#print axioms hardCount
end CycleCut
