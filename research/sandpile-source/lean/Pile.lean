/-!
# The pile on a line, and the two walkers

`pile t i` is the number of grains on site `i` (any whole number) after `t` steps. The origin topples
at every step, every other site when it holds at least 2 grains, all at the same time.
The entry at the origin is not used by the rule; it is kept 0.
-/
namespace Sand

/-- Does site `i` topple when the heights are `h`? -/
def fires (h : Int → Nat) (i : Int) : Bool := i == 0 || 2 ≤ h i

/-- One step: a toppling site loses 2 grains, and gives one to each neighbour. -/
def next (h : Int → Nat) : Int → Nat := fun i =>
  if i = 0 then 0 else h i - 2*(fires h i).toNat + (fires h (i-1)).toNat + (fires h (i+1)).toNat

def pile : Nat → Int → Nat
  | 0 => fun _ => 0
  | t+1 => next (pile t)

/-- Sand reaches distance `n` at step `t`: it is there after `t` steps, and never before. -/
def Reaches (n t : Nat) : Prop :=
  (0 < pile t n ∨ 0 < pile t (-n)) ∧ ∀ s, s < t → pile s n = 0 ∧ pile s (-n) = 0

theorem next_mirror {h : Int → Nat} (m : ∀ i, h (-i) = h i) (i : Int) : next h (-i) = next h i := by
  have f : ∀ i, fires h (-i) = fires h i := by
    intro i; unfold fires; rw [m]; congr 1
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega
  unfold next
  rw [show -i-1 = -(i+1) by omega, show -i+1 = -(i-1) by omega, f, f, f, m]
  simp only [Int.neg_eq_zero]
  split <;> omega

theorem pile_mirror (t : Nat) : ∀ i, pile t (-i) = pile t i := by
  induction t with
  | zero => intro i; rfl
  | succ t ih => exact next_mirror ih

/-- The bit `r i` tells a walker at `i` where to go: right if true, left if false. -/
structure Walk where
  x : Nat
  y : Nat
  r : Nat → Bool

/-- The sites about to topple. -/
def Walk.top (w : Walk) (i : Nat) : Bool := i ≤ w.x || (i < w.y && (i + w.x) % 2 == 0)

/-- Where a walker at `i` goes. -/
def go (r : Nat → Bool) (i : Nat) : Nat := if i = 0 ∨ r i = true then i+1 else i-1

def Walk.step (w : Walk) : Walk where
  x := min (go w.r w.x) (go w.r w.y)
  y := max (go w.r w.x) (go w.r w.y)
  r := fun i => if i = w.x ∨ i = w.y then !(w.r i) else w.r i

def Walk.Ok (w : Walk) : Prop := w.x < w.y ∧ (w.x + w.y) % 2 = 1

/-- The walkers describe the heights. -/
def Shows (w : Walk) (h : Int → Nat) : Prop :=
  ∀ i : Nat, 1 ≤ i → h i = 2*(w.top i).toNat + (w.r i).toNat

theorem go_cases (r : Nat → Bool) (i : Nat) :
    (go r i = i+1 ∧ (i = 0 ∨ r i = true)) ∨ (go r i + 1 = i ∧ r i = false) := by
  unfold go
  by_cases h : i = 0 ∨ r i = true
  · left; simp [h]
  · right; simp [h]; grind

theorem step_ok {w : Walk} (o : w.Ok) : w.step.Ok := by
  obtain ⟨a, b⟩ := o
  unfold Walk.Ok Walk.step
  simp only
  rcases go_cases w.r w.x with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases go_cases w.r w.y with ⟨k, _⟩ | ⟨k, _⟩ <;> omega

theorem toNat_eq (b : Bool) : b.toNat = if b = true then 1 else 0 := by cases b <;> rfl

theorem shows_step {w : Walk} {h : Int → Nat} (o : w.Ok) (s : Shows w h) : Shows w.step (next h) := by
  intro i hi
  obtain ⟨a, b⟩ := o
  have F : ∀ j : Nat, fires h j = w.top j := by
    intro j
    by_cases z : j = 0
    · subst z; simp [fires, Walk.top]
    · have := s j (by omega)
      unfold fires
      cases e : w.top j <;> cases e' : w.r j <;> simp [this, e, e'] <;> omega
  have e : next h i = (w.r i).toNat + (w.top (i-1)).toNat + (w.top (i+1)).toNat := by
    unfold next
    rw [ite_eq_right (by omega), show (i:Int)-1 = ((i-1 : Nat) : Int) by omega,
      show (i:Int)+1 = ((i+1 : Nat) : Int) by omega, F, F, F, s i hi]
    omega
  rw [e]
  simp only [toNat_eq, Walk.top, Walk.step, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  rcases go_cases w.r w.x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases go_cases w.r w.y with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;>
    by_cases ix : i = w.x <;> by_cases iy : i = w.y <;> grind

/-- The walkers after `t` steps of the pile. -/
def walk : Nat → Walk
  | 0 => ⟨0, 1, fun _ => false⟩
  | t+1 => (walk t).step

theorem walk_ok : ∀ t, (walk t).Ok
  | 0 => by unfold Walk.Ok; decide
  | t+1 => step_ok (walk_ok t)

/-- **The pile is run by two walkers.** -/
theorem walk_shows : ∀ t, Shows (walk t) (pile t)
  | 0 => by
    intro i hi
    have : (walk 0).top i = false := by
      simp [walk, Walk.top]; omega
    rw [this]; rfl
  | t+1 => shows_step (walk_ok t) (walk_shows t)

end Sand
