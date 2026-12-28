import Race
namespace Sand

/-- The step at which sand first reaches a distance is unique, so `arrival n` is *the* arrival time. -/
theorem reaches_iff (n t : Nat) (hn : 1 ≤ n) : Reaches n t ↔ t = arrival n := by
  constructor
  · intro h
    have k := reaches n hn
    rcases Nat.lt_trichotomy t (arrival n) with l | l | l
    · have := k.2 t l; have := h.1; omega
    · exact l
    · have := h.2 _ l; have := k.1; omega
  · intro h; subst h; exact reaches n hn

end Sand
open Sand
#print axioms Sand.reaches_iff
#print axioms Sand.reciprocity
#print axioms Sand.signs
#print axioms Sand.walk_shows
