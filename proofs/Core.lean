import Std
namespace CycleCut
abbrev Pair := Nat × Nat
abbrev Label := Pair → Bool
def Mono (x : Nat → Nat) := ∀ i j, i ≤ j → x i ≤ x j
def lab (x : Nat → Nat) (p : Pair) := decide (p.2 ≤ x p.1)
def Valid (ts : List Pair) (b : Label) : Prop :=
  (∀ p ∈ ts, p.2 = 0 → b p = true) ∧
  (∀ p ∈ ts, p.1 = 0 → b p = true → p.2 = 0) ∧
  (∀ p ∈ ts, ∀ q ∈ ts, p.1 ≤ q.1 → q.2 ≤ p.2 → b p = true → b q = true)
theorem forward (ts : List Pair) (x : Nat → Nat) (z : x 0 = 0) (m : Mono x) :
    Valid ts (lab x) := by
  unfold Valid lab
  simp only [decide_eq_true_eq]
  refine ⟨fun p _ h => by omega, ?_, ?_⟩
  · intro p _ h k
    rw [h,z] at k
    omega
  · intro p _ q _ h k l
    have := m _ _ h
    omega

def build (b : Label) (i : Nat) : List Pair → Nat
| [] => 0
| p::ps => max (if p.1 ≤ i ∧ b p = true then p.2 else 0) (build b i ps)

theorem maxLaw (a b c : Nat) : a ≤ max b c ↔ a ≤ b ∨ a ≤ c := by omega

theorem buildBound (b : Label) (i k : Nat) (ts : List Pair) :
    k ≤ build b i ts ↔ k = 0 ∨ ∃ p ∈ ts, p.1 ≤ i ∧ b p = true ∧ k ≤ p.2 := by
  induction ts with
  | nil => simp [build]
  | cons p ps ih =>
    simp only [build, maxLaw, ih, List.mem_cons]
    by_cases h : p.1 ≤ i ∧ b p = true
    · rw [if_pos h]
      constructor
      · rintro (a|a|⟨q,u,v,w,t⟩)
        · exact Or.inr ⟨p,Or.inl rfl,h.1,h.2,a⟩
        · exact Or.inl a
        · exact Or.inr ⟨q,Or.inr u,v,w,t⟩
      · rintro (a|⟨q,(rfl|u),v,w,t⟩)
        · exact Or.inr (Or.inl a)
        · exact Or.inl t
        · exact Or.inr (Or.inr ⟨q,u,v,w,t⟩)
    · rw [if_neg h]
      constructor
      · rintro (a|a|⟨q,u,v,w,t⟩)
        · exact Or.inl (by omega)
        · exact Or.inl a
        · exact Or.inr ⟨q,Or.inr u,v,w,t⟩
      · rintro (a|⟨q,(rfl|u),v,w,t⟩)
        · exact Or.inr (Or.inl a)
        · exact False.elim (h ⟨v,w⟩)
        · exact Or.inr (Or.inr ⟨q,u,v,w,t⟩)

theorem realize (ts : List Pair) (b : Label) (v : Valid ts b) :
    ∃ x, x 0 = 0 ∧ Mono x ∧ ∀ p ∈ ts, lab x p = b p := by
  refine ⟨fun i => build b i ts, ?_, ?_, ?_⟩
  · rcases (buildBound b 0 _ ts).mp (Nat.le_refl _) with h|⟨p,u,a,c,d⟩
    · exact h
    · have := v.2.1 p u (by omega) c
      simp only [this] at d; exact Nat.eq_zero_of_le_zero d
  · intro i j hij
    apply (buildBound b j _ ts).mpr
    rcases (buildBound b i _ ts).mp (Nat.le_refl _) with h|⟨p,u,a,c,d⟩
    · exact Or.inl h
    · exact Or.inr ⟨p,u,by omega,c,d⟩
  · intro p u
    apply Bool.eq_iff_iff.mpr
    simp only [lab,decide_eq_true_eq,buildBound]
    constructor
    · rintro (h|⟨q,t,a,c,d⟩)
      · exact v.1 p u h
      · exact v.2.2 q t p u a d c
    · exact fun h => Or.inr ⟨p,u,Nat.le_refl _,h,Nat.le_refl _⟩

-- An interval is (arrival,departure). low bounds the next arrival.
def Ordered : Nat → List Pair → Prop
| _, [] => True
| low, p::ps => low ≤ p.1 ∧ p.1 ≤ p.2 ∧ Ordered p.2 ps

def miss (r d : Nat) (ps : List Pair) : Bool :=
  !(ps.any fun p => decide (p.1 ≤ d ∧ r ≤ p.2))

def arc (u v : Bool) : Nat := if u && !v then 1 else 0
def gaps (r d : Nat) : Bool → List Pair → Nat
| prev, [] => arc true prev
| prev, p::ps => arc (decide (d < p.1)) prev + gaps r d (decide (r ≤ p.2)) ps

theorem past (r d lo : Nat) (ps : List Pair) (o : Ordered lo ps) (h : r ≤ lo) :
    gaps r d true ps = 0 := by
  induction ps generalizing lo with
  | nil => rfl
  | cons p ps ih =>
    simp only [Ordered] at o
    have a : r ≤ p.2 := by omega
    simp [gaps,a,ih _ o.2.2 a,arc]

theorem late (r d lo : Nat) (ps : List Pair) (o : Ordered lo ps) (h : d < lo) :
    miss r d ps = true := by
  induction ps generalizing lo with
  | nil => rfl
  | cons p ps ih =>
    simp only [Ordered] at o
    have a : ¬ p.1 ≤ d := by omega
    simpa [miss,a] using ih _ o.2.2 (by omega)

theorem uniqueGap (r d lo : Nat) (ps : List Pair) (rd : r ≤ d) (o : Ordered lo ps) :
    gaps r d false ps = (miss r d ps).toNat := by
  induction ps generalizing lo with
  | nil => rfl
  | cons p ps ih =>
    simp only [Ordered] at o
    by_cases a : r ≤ p.2
    · by_cases h : d < p.1
      · have t := late r d _ ps o.2.2 (by omega)
        have k : ¬ p.1 ≤ d := by omega
        have e : miss r d (p::ps) = true := by simpa [miss,k] using t
        simp [gaps,a,h,past _ _ _ _ o.2.2 a,e,arc]
      · have k : p.1 ≤ d := by omega
        simp [gaps,a,h,past _ _ _ _ o.2.2 a,miss,k,arc]
    · have h : ¬ d < p.1 := by omega
      simp [gaps,a,h,arc,ih _ o.2.2,miss]

-- Position (i,D): i is zero-based, D is travel without waiting.
-- x 0 = 0 and x (i+1) includes the wait at i.
def stay (x : Nat → Nat) (p : Pair) : Pair := (p.2+x p.1,p.2+x (p.1+1))
def Chain : Nat → Nat → List Pair → Prop
| _,_,[] => True
| i,t,p::ps => i ≤ p.1 ∧ t ≤ p.2 ∧ Chain (p.1+1) p.2 ps

theorem staysOrdered (x : Nat → Nat) (m : Mono x) (i t : Nat) (ps : List Pair)
    (c : Chain i t ps) : Ordered (t+x i) (ps.map (stay x)) := by
  induction ps generalizing i t with
  | nil => trivial
  | cons p ps ih =>
    simp only [Chain] at c
    have a := m _ _ c.1
    have b := m p.1 (p.1+1) (by omega)
    simp only [List.map,Ordered,stay]
    exact ⟨by omega,by omega,ih _ _ c.2.2⟩

def P (r : Nat) (p : Pair) : Pair := (p.1+1,r-p.2)
def Q (d : Nat) (p : Pair) : Pair := (p.1,d+1-p.2)
def soft (r d : Nat) (b : Label) : Bool → List Pair → Nat
| prev,[] => arc true prev
| prev,p::ps => arc (b (Q d p)) prev + soft r d b (b (P r p)) ps

theorem encode (r d : Nat) (x : Nat → Nat) (b : Label) (ps : List Pair)
    (same : ∀ p ∈ ps, lab x (P r p) = b (P r p) ∧ lab x (Q d p) = b (Q d p))
    (prev : Bool) : soft r d b prev ps = gaps r d prev (ps.map (stay x)) := by
  induction ps generalizing prev with
  | nil => rfl
  | cons p ps ih =>
    have e := same p (by simp)
    have a : lab x (P r p) = decide (r ≤ (stay x p).2) := by
      apply Bool.eq_iff_iff.mpr
      simp only [lab,P,stay,decide_eq_true_eq]
      omega
    have f : lab x (Q d p) = decide (d < (stay x p).1) := by
      apply Bool.eq_iff_iff.mpr
      simp only [lab,Q,stay,decide_eq_true_eq]
      omega
    simp only [List.map,soft,gaps,← e.1,← e.2,a,f]
    rw [ih (fun q u => same q (List.mem_cons_of_mem _ u))]

structure Reward where
  r : Nat
  d : Nat
  w : Nat
  pos : List Pair
  window : r ≤ d
  chain : Chain 0 0 pos

def covers (ts : List Pair) (rs : List Reward) :=
  ∀ a ∈ rs, ∀ p ∈ a.pos, P a.r p ∈ ts ∧ Q a.d p ∈ ts

def cost (b : Label) (rs : List Reward) :=
  (rs.map fun a => a.w * soft a.r a.d b false a.pos).sum
def loss (x : Nat → Nat) (rs : List Reward) :=
  (rs.map fun a => a.w * (miss a.r a.d (a.pos.map (stay x))).toNat).sum

theorem transfer (ts : List Pair) (rs : List Reward) (h : covers ts rs)
    (x : Nat → Nat) (m : Mono x) (b : Label) (eq : ∀ p ∈ ts, lab x p = b p) :
    cost b rs = loss x rs := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    have v := h a (by simp)
    have e := encode a.r a.d x b a.pos
      (fun p u => ⟨eq _ (v p u).1,eq _ (v p u).2⟩) false
    have g := uniqueGap a.r a.d _ _ a.window (staysOrdered x m _ _ _ a.chain)
    have t := ih (fun k u => h k (List.mem_cons_of_mem _ u))
    unfold cost loss at *
    simp only [List.map,List.sum_cons,e,g,t]

-- The attainable costs coincide, even away from optimality.
theorem exactCosts (ts : List Pair) (rs : List Reward) (h : covers ts rs) (k : Nat) :
    (∃ b, Valid ts b ∧ cost b rs = k) ↔
    (∃ x, x 0 = 0 ∧ Mono x ∧ loss x rs = k) := by
  constructor
  · rintro ⟨b,v,e⟩
    obtain ⟨x,z,m,s⟩ := realize ts b v
    exact ⟨x,z,m,(transfer ts rs h x m b s).symm.trans e⟩
  · rintro ⟨x,z,m,e⟩
    exact ⟨lab x,forward ts x z m,(transfer ts rs h x m _ (fun _ _ => rfl)).trans e⟩
#print axioms uniqueGap
#print axioms realize
#print axioms exactCosts

-- Each Boolean below records whether one high-capacity arc crosses.
def violations (ts : List Pair) (b : Label) : List Bool :=
  ts.flatMap fun p =>
    [decide (p.2 = 0) && !b p,
     decide (p.1 = 0 ∧ p.2 ≠ 0) && b p] ++
    ts.map (fun q => decide (p.1 ≤ q.1 ∧ q.2 ≤ p.2) && b p && !b q)

theorem noViolation (ts : List Pair) (b : Label) :
    true ∉ violations ts b ↔ Valid ts b := by
  simp only [violations,List.mem_flatMap,List.mem_append,List.mem_cons,List.not_mem_nil,
    List.mem_map,Bool.true_eq,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,Valid]
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro p u a
      cases e : b p
      · exact False.elim (h ⟨p,u,Or.inl (Or.inl ⟨a,e⟩)⟩)
      · rfl
    · intro p u a c
      by_cases k : p.2 = 0
      · exact k
      · exact False.elim (h ⟨p,u,Or.inl (Or.inr (Or.inl ⟨⟨a,k⟩,c⟩))⟩)
    · intro p u q v a k e
      cases f : b q
      · exact False.elim (h ⟨p,u,Or.inr ⟨q,v,⟨⟨⟨a,k⟩,e⟩,f⟩⟩⟩)
      · rfl
  · rintro ⟨a,c,e⟩ ⟨p,u,((⟨h,k⟩|⟨⟨h,l⟩,k⟩|f)|⟨q,v,⟨⟨h,l⟩,k⟩,g⟩)⟩
    · simp [a p u h] at k
    · exact l (c p u h k)
    · contradiction
    · simp [e p u q v h l k] at g

def total (rs : List Reward) := (rs.map Reward.w).sum
theorem bounded (rs : List Reward) (x : Nat → Nat) : loss x rs ≤ total rs := by
  induction rs with
  | nil => exact Nat.le_refl 0
  | cons a rs ih =>
    unfold loss total at *
    simp only [List.map,List.sum_cons]
    apply Nat.add_le_add _ ih
    cases miss a.r a.d (a.pos.map (stay x)) <;> simp

def charge (M : Nat) : List Bool → Nat
| [] => 0
| f::fs => (if f then M else 0) + charge M fs

theorem chargeSpec (M : Nat) (fs : List Bool) :
    (true ∉ fs → charge M fs = 0) ∧ (true ∈ fs → M ≤ charge M fs) := by
  induction fs with
  | nil => simp [charge]
  | cons f fs ih =>
    cases f
    · simpa [charge] using ih
    · simp [charge]

def capacity (ts : List Pair) (rs : List Reward) (b : Label) :=
  cost b rs + charge (total rs + 1) (violations ts b)

-- Decision equivalence at every meaningful budget, including the optimum.
theorem cutBudget (ts : List Pair) (rs : List Reward) (h : covers ts rs)
    (k : Nat) (hk : k ≤ total rs) :
    (∃ b, capacity ts rs b ≤ k) ↔
    (∃ x, x 0 = 0 ∧ Mono x ∧ loss x rs ≤ k) := by
  constructor
  · rintro ⟨b,u⟩
    unfold capacity at u
    have v : Valid ts b := by
      apply (noViolation ts b).mp
      intro f
      have := (chargeSpec (total rs+1) _).2 f
      omega
    obtain ⟨x,z,m,s⟩ := realize ts b v
    exact ⟨x,z,m,by rw [← transfer ts rs h x m b s]; omega⟩
  · rintro ⟨x,z,m,u⟩
    refine ⟨lab x,?_⟩
    have f := (noViolation ts _).mpr (forward ts x z m)
    unfold capacity
    rw [(chargeSpec _ _).1 f,transfer ts rs h x m (lab x) (fun _ _ => rfl)]
    simpa using u

#print axioms cutBudget

theorem optRecovery (ts : List Pair) (rs : List Reward) (h : covers ts rs)
    (b : Label) (opt : ∀ a, capacity ts rs b ≤ capacity ts rs a) :
    ∃ x, x 0 = 0 ∧ Mono x ∧ loss x rs = capacity ts rs b ∧
      ∀ y, y 0 = 0 → Mono y → loss x rs ≤ loss y rs := by
  have ub : ∀ y, y 0 = 0 → Mono y → capacity ts rs b ≤ loss y rs := by
    intro y z m
    obtain ⟨a,t⟩ := (cutBudget ts rs h _ (bounded rs y)).mpr
      ⟨y,z,m,Nat.le_refl _⟩
    exact Nat.le_trans (opt a) t
  have l := Nat.le_trans (ub (fun _ => 0) rfl (fun _ _ _ => Nat.le_refl _))
    (bounded rs (fun _ => 0))
  obtain ⟨x,z,m,s⟩ := (cutBudget ts rs h _ l).mp ⟨b,Nat.le_refl _⟩
  exact ⟨x,z,m,Nat.le_antisymm s (ub x z m),fun y u v => Nat.le_trans s (ub y u v)⟩

-- Conditional on inclusion of true labels, the reconstruction is pointwise least.
theorem leastBound (ts : List Pair) (b : Label) (y : Nat → Nat) (m : Mono y)
    (inc : ∀ p ∈ ts, b p = true → lab y p = true) (j : Nat) :
    build b j ts ≤ y j := by
  rcases (buildBound b j _ ts).mp (Nat.le_refl _) with h|⟨p,u,a,c,d⟩
  · omega
  · have e := inc p u c
    simp only [lab,decide_eq_true_eq] at e
    exact Nat.le_trans d (Nat.le_trans e (m _ _ a))

#print axioms optRecovery
#print axioms leastBound
end CycleCut
