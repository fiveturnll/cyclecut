import Std
namespace Guards
-- p < q < N, forward and return distances are q-p and N-q+p.
def Compatible (N p q u v : Nat) :=
  u + (q-p) ≤ v ∨ v + (N-q+p) ≤ u
theorem early_excludes_negative (N p q T : Nat) (a : p < q) (b : q < N) :
    ¬ Compatible N p q (T+p) (T+q-1) := by
  unfold Compatible
  omega
theorem late_excludes_positive (N p q T : Nat) (a : p < q) (b : q < N) :
    ¬ Compatible N p q (T+N-1+p) (T+q) := by
  unfold Compatible
  omega
theorem rounding (guards clauses missing lost score : Nat)
    (h : missing ≤ guards) (p : lost ≤ missing) (q : lost ≤ clauses)
    (t : score = guards-missing+clauses) :
    score ≤ guards+(clauses-lost) := by omega
#print axioms early_excludes_negative
#print axioms late_excludes_positive
#print axioms rounding
end Guards
