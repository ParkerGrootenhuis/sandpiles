import Formula
import Pile
/-!
# The race, and the exact arrival times

Between events the left walker goes to 0 (at time `L`) and back, the right one out to a fresh site
`n` (at time `R`) and back; `b` separates them. The left one crosses `b` at time `L+b+1`, the
right one at `R+n-b`. The difference of these times is `lead n (n+b+1)`, and its sign, known from
`Formula.lean`, decides which comes first.
-/
namespace Sand

theorem gap_ge (n : Nat) : n ≤ gap n := by
  by_cases h : n < 21
  · have : ∀ n, n < 21 → n ≤ gap n := by decide +kernel
    exact this n h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    exact gap_big (by omega)

theorem arrival_mono {i j : Nat} (h : i ≤ j) : arrival i ≤ arrival j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i = j+1
    · subst e; exact Nat.le_refl _
    · have := ih (by omega)
      show _ ≤ arrival j + gap (j+1); omega

/-- The picture of the race at time `t`. -/
structure Race (t : Nat) (w : Walk) (n b : Nat) (L R : Int) : Prop where
  n1 : 1 ≤ n
  xL : (w.x : Int) = t - L ∨ (w.x : Int) = L - t
  yR : (w.y : Int) = n - (t - R) ∨ (w.y : Int) = n - (R - t)
  yn : w.y ≤ n
  xb : w.x ≤ b
  by' : b < w.y
  bits : ∀ i : Nat, 1 ≤ i → (w.r i = true ↔ (w.x < i ∧ i ≤ b) ∨ (i = w.x ∧ L ≤ t) ∨
    (i = w.y ∧ (t : Int) < R) ∨ (w.y < i ∧ i ≤ n ∧ (i ≠ n ∨ R < t)))
  target : R + 1 = arrival n
  since : arrival (n-1) ≤ t
  leads : R + n - b - (L + b + 1) = lead n (n+b+1)
  below : 2*((n+b)*(n+b)) + 1 < (2*n+1)*(2*n+1)

set_option maxHeartbeats 600000 in
theorem race_step {t : Nat} {w : Walk} {n b : Nat} {L R : Int} (ok : w.Ok) (h : Race t w n b L R) :
    ∃ n b L R, Race (t+1) w.step n b L R := by
  obtain ⟨n1, xL, yR, yn, xb, by', bits, target, since, leads, below⟩ := h
  have par := ok.2
  have gx' : go w.r w.x = w.x+1 ∧ L ≤ t ∨ go w.r w.x + 1 = w.x ∧ (t:Int) < L := by
    clear leads below target since
    by_cases x0 : w.x = 0
    · left; refine ⟨by simp [go, x0], by omega⟩
    have bx := bits w.x (by omega)
    rcases go_cases w.r w.x with ⟨e, z⟩ | ⟨e, z⟩
    · have := bx.1 (z.resolve_left x0); omega
    · have : ¬ (L ≤ t) := fun l => by
        have := bx.2 (Or.inr (Or.inl ⟨rfl, l⟩)); rw [z] at this; cases this
      omega
  have gy' : go w.r w.y = w.y+1 ∧ (t:Int) < R ∨ go w.r w.y + 1 = w.y ∧ R ≤ t := by
    clear leads below target since
    have bY := bits w.y (by omega)
    rcases go_cases w.r w.y with ⟨e, z⟩ | ⟨e, z⟩
    · have := bY.1 (z.resolve_left (by omega)); omega
    · have : ¬ ((t:Int) < R) := fun l => by
        have := bY.2 (Or.inr (Or.inr (Or.inl ⟨rfl, l⟩))); rw [z] at this; cases this
      omega
  have sx : w.step.x = min (go w.r w.x) (go w.r w.y) := rfl
  have sy : w.step.y = max (go w.r w.x) (go w.r w.y) := rfl
  have sr : ∀ i, ((i = w.x ∨ i = w.y) → (w.step.r i = true ↔ ¬ (w.r i = true))) ∧
      ((i ≠ w.x ∧ i ≠ w.y) → (w.step.r i = true ↔ w.r i = true)) := by
    intro i
    have q : w.step.r i = if i = w.x ∨ i = w.y then !(w.r i) else w.r i := rfl
    rw [q]
    constructor
    · intro h; rw [ite_eq_left h]; simp
    · intro h; rw [ite_eq_right (by omega)]
  -- the bits of the next picture follow from the moves alone
  have key : ∀ (n' b' : Nat) (L' R' : Int),
      (∀ i : Nat, 1 ≤ i → i ≠ w.x → i ≠ w.y →
        ((w.x < i ∧ i ≤ b) ∨ (w.y < i ∧ i ≤ n ∧ (i ≠ n ∨ R < t)) ↔
        (w.step.x < i ∧ i ≤ b') ∨ (i = w.step.x ∧ L' ≤ t+1) ∨ (i = w.step.y ∧ (t:Int)+1 < R') ∨
        (w.step.y < i ∧ i ≤ n' ∧ (i ≠ n' ∨ R' < t+1)))) →
      (1 ≤ w.x → ((t:Int) < L ↔
        (w.step.x < w.x ∧ w.x ≤ b') ∨ (w.x = w.step.x ∧ L' ≤ t+1) ∨ (w.x = w.step.y ∧ (t:Int)+1 < R') ∨
        (w.step.y < w.x ∧ w.x ≤ n' ∧ (w.x ≠ n' ∨ R' < t+1)))) →
      (R ≤ (t:Int) ↔
        (w.step.x < w.y ∧ w.y ≤ b') ∨ (w.y = w.step.x ∧ L' ≤ t+1) ∨ (w.y = w.step.y ∧ (t:Int)+1 < R') ∨
        (w.step.y < w.y ∧ w.y ≤ n' ∧ (w.y ≠ n' ∨ R' < t+1))) →
      ∀ i : Nat, 1 ≤ i → (w.step.r i = true ↔ (w.step.x < i ∧ i ≤ b') ∨ (i = w.step.x ∧ L' ≤ ((t+1 : Nat) : Int)) ∨
        (i = w.step.y ∧ ((t+1 : Nat) : Int) < R') ∨ (w.step.y < i ∧ i ≤ n' ∧ (i ≠ n' ∨ R' < ((t+1 : Nat) : Int)))) := by
    intro n' b' L' R' k1 k2 k3 i hi
    rw [show ((t+1 : Nat) : Int) = (t:Int)+1 by omega]
    by_cases ix : i = w.x
    · subst ix
      rw [(sr _).1 (Or.inl rfl), bits _ hi, ← k2 hi]; clear k1 k2 k3 leads below; omega
    by_cases iy : i = w.y
    · subst iy
      rw [(sr _).1 (Or.inr rfl), bits _ hi, ← k3]; clear k1 k2 k3 leads below; omega
    rw [(sr _).2 ⟨ix, iy⟩, bits _ hi, ← k1 i hi ix iy]; clear k1 k2 k3 leads below; omega
  clear sr bits
  generalize go w.r w.x = X at *
  generalize go w.r w.y = Y at *
  have XY : X ≠ Y := by clear leads below target since; omega
  obtain ⟨s1, s2, s3⟩ := signs n n1 (n+b+1) (by omega)
  have a : arrival (n+1) = arrival n + gap (n+1) := rfl
  have odd : (2*n+1)*(2*n+1) = 2*(2*(n*n)+2*n)+1 := by grind
  by_cases left : (t:Int)+1 < L+b+1 <;> by_cases right : (t:Int)+1 < R+n-b
  · -- no event
    obtain ⟨sx', sy', l1, l2⟩ : w.step.x = X ∧ w.step.y = Y ∧ X ≤ b ∧ b < Y := by
      clear key s1 s2 s3 leads below target since odd a; omega
    clear sx sy XY
    refine ⟨n, b, L, R, n1, by omega, by omega, by omega, by omega, by omega, ?_, target, by omega, leads, below⟩
    · clear s1 s2 s3 leads below target since odd
      apply key <;> clear key <;> intros <;> omega
  · -- the right walker turns
    obtain ⟨sx', sy', l1, l2, l3, l4, l5⟩ : w.step.x = X ∧ w.step.y = b ∧ Y = b ∧ w.y = b+1 ∧ R ≤ t ∧ X < b ∧ (t:Int)+1 = R+n-b := by
      clear key s1 s2 s3 leads below target since odd a; omega
    clear sx sy XY
    have neg : lead n (n+b+1) < 0 := by omega
    have g := gap_ord (n := n) (k := n+b) below (by
      apply Nat.lt_of_not_le; intro l
      by_cases e : 2*((n+b+1)*(n+b+1)) + 1 < (2*n+1)*(2*n+1)
      · have := s1 e; omega
      · have := s3 (by omega); omega)
    obtain ⟨c, rfl⟩ : ∃ c, b = c+1 := ⟨b-1, by omega⟩
    refine ⟨n+1, c, L, R+2*(n-(c+1))+1, by omega, by omega, by omega, by omega, by omega, by omega, ?_,
      by omega, by simp only [Nat.add_sub_cancel]; omega, ?_, by grind⟩
    · clear s1 s2 s3 leads below target since odd
      apply key <;> clear key <;> intros <;> omega
    · rw [show n+1+c+1 = n+(c+1)+1 by omega]
      unfold lead at leads ⊢; rw [a]; grind
  · -- the left walker turns
    obtain ⟨sx', sy', l1, l2, l3, l4, l5⟩ : w.step.x = b+1 ∧ w.step.y = Y ∧ X = b+1 ∧ w.x = b ∧ L ≤ t ∧ b+1 < Y ∧ (t:Int)+1 = L+b+1 := by
      clear key s1 s2 s3 leads below target since odd a; omega
    clear sx sy XY
    have pos : 0 < lead n (n+b+1) := by omega
    have B : 2*((n+b+1)*(n+b+1)) + 1 < (2*n+1)*(2*n+1) := by
      apply Nat.lt_of_not_le; intro l
      by_cases e : (2*n+1)*(2*n+1)+1 < 2*((n+b+1)*(n+b+1))
      · have := s2 e; omega
      · have := s3 (by omega); omega
    refine ⟨n, b+1, L+2*b+2, R, n1, by omega, by omega, by omega, by omega, by omega, ?_, target, by omega, ?_, B⟩
    · clear s1 s2 s3 leads below target since odd
      apply key <;> clear key <;> intros <;> omega
    · have := lead_succ n (n+b+1)
      rw [show n+(b+1)+1 = n+b+1+1 by omega]; omega
  · -- a tie: the walkers swap
    obtain ⟨sx', sy', l1, l2, l3, l4, l5, l6⟩ : w.step.x = b ∧ w.step.y = b+1 ∧ w.x = b ∧ w.y = b+1 ∧ L ≤ t ∧ R ≤ t ∧ (t:Int)+1 = L+b+1 ∧ (t:Int)+1 = R+n-b := by
      clear key s1 s2 s3 leads below target since odd a; omega
    clear sx sy XY
    have zero : lead n (n+b+1) = 0 := by omega
    have tie : (2*n+1)*(2*n+1) = 2*((n+b+1)*(n+b+1))+1 ∨ (2*n+1)*(2*n+1)+1 = 2*((n+b+1)*(n+b+1)) := by
      by_cases e : 2*((n+b+1)*(n+b+1)) + 1 < (2*n+1)*(2*n+1)
      · have := s1 e; omega
      by_cases e' : (2*n+1)*(2*n+1)+1 < 2*((n+b+1)*(n+b+1))
      · have := s2 e'; omega
      omega
    have g := gap_tie n1 tie
    refine ⟨n+1, b, L+2*b+1, R+2*(n-b), by omega, by omega, by omega, by omega, by omega, by omega, ?_,
      by omega, by simp only [Nat.add_sub_cancel]; omega, ?_, by grind⟩
    · clear s1 s2 s3 leads below target since odd
      apply key <;> clear key <;> intros <;> omega
    · unfold lead at leads zero ⊢; rw [a]; grind

theorem race : ∀ t, ∃ n b L R, Race t (walk t) n b L R
  | 0 => ⟨1, 0, 0, 0, by decide, by decide, by decide, by decide, by decide, by decide, by
      intro i hi; simp [walk]; omega, by decide, by decide, by decide, by decide⟩
  | t+1 => by
    obtain ⟨n, b, L, R, h⟩ := race t
    exact race_step (walk_ok t) h

theorem pile_zero {t : Nat} {n b : Nat} {L R : Int} (h : Race t (walk t) n b L R) {i : Nat}
    (hi : n < i ∨ i = n ∧ (t:Int) ≤ R) : pile t i = 0 := by
  have n1 := h.n1; have yn := h.yn; have yR := h.yR; have xb := h.xb; have by' := h.by'
  have s := walk_shows t i (by omega)
  have B := h.bits i (by omega)
  have r0 : (walk t).r i = false := by
    rw [← Bool.not_eq_true, B]; omega
  have t0 : (walk t).top i = false := by
    rw [← Bool.not_eq_true]; simp only [Walk.top, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    omega
  rw [s, r0, t0]; rfl

/-- **The exact arrival times.** For every `n ≥ 1`, sand first reaches distance `n` at step
`arrival n`, on both sides at once. -/
theorem reaches (n : Nat) (hn : 1 ≤ n) : Reaches n (arrival n) := by
  have pos : n ≤ arrival n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    have := gap_ge (m+1); show _ ≤ arrival m + gap (m+1); omega
  constructor
  · left
    obtain ⟨T, hT⟩ : ∃ T, arrival n = T+1 := ⟨arrival n - 1, by omega⟩
    obtain ⟨n', b, L, R, h⟩ := race T
    have n1 := h.n1; have yn := h.yn; have yR := h.yR; have xb := h.xb; have by' := h.by'
    have tg := h.target; have si := h.since; have xL := h.xL; have ld := h.leads
    have e : n' = n := by
      rcases Nat.lt_trichotomy n' n with l | l | l
      · exfalso
        have := arrival_mono (show n'+1 ≤ n by omega)
        have a : arrival (n'+1) = arrival n' + gap (n'+1) := rfl
        have := gap_ge (n'+1)
        omega
      · exact l
      · have := arrival_mono (show n ≤ n'-1 by omega); omega
    subst e
    have y : (walk T).y = n' := by omega
    have B := h.bits n' hn
    have r0 : (walk T).r n' = false := by
      rw [← Bool.not_eq_true, B]; omega
    have s := walk_shows (T+1) n' hn
    have r1 : (walk (T+1)).r n' = true := by
      show (if _ then _ else _ : Bool) = true
      rw [ite_eq_left (Or.inr y.symm), r0]; rfl
    rw [hT, s, r1]; simp
  · intro s hs
    rw [pile_mirror]
    have : pile s n = 0 := by
      obtain ⟨n', b, L, R, h⟩ := race s
      have n1 := h.n1; have tg := h.target; have si := h.since
      apply pile_zero h
      rcases Nat.lt_trichotomy n' n with l | l | l
      · exact Or.inl l
      · subst l; right; omega
      · have := arrival_mono (show n ≤ n'-1 by omega); omega
    exact ⟨this, this⟩

end Sand
