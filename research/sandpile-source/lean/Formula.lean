/-!
# The formula for the arrival times, and its sign lemma

`arrival n` is the sum of the gaps as the theorem states them. This file says nothing about sand.
`reciprocity` is the heart: `arrival (b+e) + arrival b = 2*b^2 + e^2 + 1` whenever `e` is close
to `b*√2` in the sense of `Close`. `sign` is the sign lemma that decides the race.
-/
namespace Sand

/-- The whole part of `p/√2`. -/
def root : Nat → Nat
  | 0 => 0
  | p+1 => if 2*((root p + 1)*(root p + 1)) ≤ (p+1)*(p+1) then root p + 1 else root p

theorem root_spec (p : Nat) : 2*(root p * root p) ≤ p*p ∧ p*p < 2*((root p + 1)*(root p + 1)) := by
  induction p with
  | zero => decide
  | succ p ih =>
    obtain ⟨a, b⟩ := ih
    simp only [root]
    split
    · next h => exact ⟨h, by
        have : p < 2*(root p + 1) := by
          apply Nat.lt_of_not_le; intro l
          have := Nat.mul_le_mul l l; grind
        grind⟩
    · next h => exact ⟨by grind, by omega⟩

/-- `a(n) - a(n-1)`: with `p = 2n-1`, it is `2(p-k)` in a tie `p^2 - 2k^2 = ±1` with `n > 1`,
and `2(p - ⌊p/√2⌋) - 1` otherwise. -/
def gap (n : Nat) : Nat :=
  let p := 2*n-1
  let k := root p
  if 1 < n ∧ p*p = 2*(k*k)+1 then 2*(p-k)
  else if 1 < n ∧ p*p+1 = 2*((k+1)*(k+1)) then 2*(p-(k+1))
  else 2*(p-k)-1

def arrival : Nat → Nat
  | 0 => 0
  | n+1 => arrival n + gap (n+1)

theorem lt_of_sq {x y : Nat} (h : x*x < y*y) : x < y := by
  apply Nat.lt_of_not_le; intro l; have := Nat.mul_le_mul l l; omega

theorem le_of_sq {x y : Nat} (h : x*x ≤ y*y) : x ≤ y := by
  apply Nat.le_of_not_lt; intro l
  have := Nat.mul_le_mul (Nat.succ_le_of_lt l) (Nat.succ_le_of_lt l); grind

theorem root_eq {p k : Nat} (h1 : 2*(k*k) ≤ p*p) (h2 : p*p < 2*((k+1)*(k+1))) : root p = k := by
  obtain ⟨a, b⟩ := root_spec p
  have x := lt_of_sq (show k*k < (root p + 1)*(root p + 1) by omega)
  have y := lt_of_sq (show root p * root p < (k+1)*(k+1) by omega)
  omega

theorem gap_ord {n k : Nat} (h1 : 2*(k*k)+1 < (2*n+1)*(2*n+1))
    (h2 : (2*n+1)*(2*n+1)+1 < 2*((k+1)*(k+1))) : gap (n+1) + 2*k + 1 = 2*(2*n+1) := by
  have r : root (2*n+1) = k := root_eq (by omega) (by omega)
  have kn : k < 2*n+1 := lt_of_sq (by omega)
  unfold gap
  simp only [show 2*(n+1)-1 = 2*n+1 by omega, r]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega

theorem gap_tie {n k : Nat} (hn : 1 ≤ n) (h : (2*n+1)*(2*n+1) = 2*(k*k)+1 ∨
    (2*n+1)*(2*n+1)+1 = 2*(k*k)) : gap (n+1) + 2*k = 2*(2*n+1) := by
  unfold gap
  simp only [show 2*(n+1)-1 = 2*n+1 by omega]
  rcases h with h | h
  · have r : root (2*n+1) = k := root_eq (by omega) (by grind)
    have kn : k ≤ 2*n+1 := le_of_sq (by omega)
    rw [r, ite_eq_left ⟨by omega, h⟩]; omega
  · obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by
      have : k ≠ 0 := by intro z; subst z; omega
      omega⟩
    have r : root (2*n+1) = j := root_eq (by grind) (by omega)
    have kn : j+1 ≤ 2*n+1 := by
      apply Nat.le_of_not_lt; intro l
      have := Nat.mul_le_mul (Nat.succ_le_of_lt l) (Nat.succ_le_of_lt l); grind
    rw [r, ite_eq_right (by grind), ite_eq_left ⟨by omega, h⟩]; omega

/-- `e` is close to `b*√2`: `(2b-1)^2 + 1 < 2(e+1)^2` and `2(e-1)^2 + 1 < (2b+1)^2`. -/
def Close (b e : Nat) : Prop := 2*(b*b)+1 < (e+1)*(e+1)+2*b ∧ e*e+1 < 2*(b*b)+2*b+2*e

/-- **Reciprocity.** -/
theorem reciprocity (s : Nat) : ∀ b e, 2*b+e ≤ s → 1 ≤ b → 1 ≤ e → Close b e →
    arrival (b+e) + arrival b = 2*(b*b) + e*e + 1 := by
  induction s with
  | zero => intro b e h; omega
  | succ s ih =>
    intro b e hs hb he ⟨c1, c2⟩
    by_cases base : b = 1 ∧ e = 1
    · obtain ⟨rfl, rfl⟩ := base; decide
    by_cases up : 2*(b*b)+1 < e*e+2*b
    · -- from (b, e-1)
      obtain ⟨d, rfl⟩ : ∃ d, e = d+1 := ⟨e-1, by omega⟩
      have d1 : 1 ≤ d := by
        apply Nat.pos_of_ne_zero; intro z; subst z
        have := Nat.mul_le_mul_left b hb; omega
      have := ih b d (by omega) hb d1 ⟨up, by grind⟩
      have g := gap_ord (n := b+d) (k := 2*b+d) (by grind) (by grind)
      have a : arrival (b+(d+1)) = arrival (b+d) + gap (b+d+1) := rfl
      grind
    by_cases dn : e*e+2*b < 2*(b*b)
    · -- from (b-1, e+1)
      obtain ⟨c, rfl⟩ : ∃ c, b = c+1 := ⟨b-1, by omega⟩
      have c0 : 1 ≤ c := by apply Nat.pos_of_ne_zero; intro z; subst z; omega
      have := ih c (e+1) (by omega) c0 (by omega) ⟨by grind, by grind⟩
      have g := gap_ord (n := c) (k := e) (by grind) (by grind)
      have a : arrival (c+1) = arrival c + gap (c+1) := rfl
      rw [show c+1+e = c+(e+1) by omega]
      grind
    · -- a tie, from (b-1, e)
      obtain ⟨c, rfl⟩ : ∃ c, b = c+1 := ⟨b-1, by omega⟩
      have c0 : 1 ≤ c := by
        apply Nat.pos_of_ne_zero; intro z; subst z
        have : e*e < 2*2 := by omega
        have := lt_of_sq this; omega
      have eq : e*e+2*(c+1) = 2*((c+1)*(c+1)) ∨ e*e+2*(c+1) = 2*((c+1)*(c+1))+1 := by omega
      have := ih c e (by omega) c0 he ⟨by grind, by grind⟩
      have g1 := gap_tie (n := c) (k := e) c0 (by
        rcases eq with q | q
        · left; grind
        · right; grind)
      have g2 := gap_tie (n := c+e) (k := 2*c+e+1) (by omega)
        (by
        rcases eq with q | q
        · right; grind
        · left; grind)
      have a : arrival (c+1) = arrival c + gap (c+1) := rfl
      have a' : arrival (c+e+1) = arrival (c+e) + gap (c+e+1) := rfl
      rw [show c+1+e = c+e+1 by omega]
      grind

/-- Half the lead in the race: positive if the left walker makes the next event. -/
def lead (n m : Nat) : Int :=
  2*(arrival n : Int) - n*(n-1) - (m-n)*(m-n+1)

theorem lead_flip {b e : Nat} (hb : 1 ≤ b) (he : 1 ≤ e) (c : Close b e) :
    lead (b+e) (2*b+e+1) = - lead b e := by
  have := reciprocity _ b e (Nat.le_refl _) hb he c
  unfold lead; grind

theorem lead_succ (n m : Nat) : lead n (m+1) = lead n m - 2*(m+1-n) := by
  unfold lead; grind

theorem lead_down {n m k : Nat} (h1 : n ≤ m) (h2 : m < k) : lead n k < lead n m := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [lead_succ]
    by_cases e : m = k
    · subst e; omega
    · have := ih (by omega); omega

theorem gap_big {n : Nat} (hn : 20 ≤ n) : n < gap (n+1) := by
  obtain ⟨a, _⟩ := root_spec (2*n+1)
  have k7 : 7 * root (2*n+1) ≤ 5*(2*n+1) := le_of_sq (by grind)
  unfold gap
  simp only [show 2*(n+1)-1 = 2*n+1 by omega]
  split
  · omega
  · split <;> omega

/-- The signs of the lead in row `n`. -/
def Signs (n : Nat) : Prop := ∀ m, n ≤ m →
  (2*(m*m)+1 < (2*n+1)*(2*n+1) → 0 < lead n m) ∧
  ((2*n+1)*(2*n+1)+1 < 2*(m*m) → lead n m < 0) ∧
  ((2*n+1)*(2*n+1) = 2*(m*m)+1 ∨ (2*n+1)*(2*n+1)+1 = 2*(m*m) → lead n m = 0)

/-- It is enough to know the signs at the two whole numbers next to `(2n+1)/√2`. -/
theorem signs_of {n f : Nat} (hf : n ≤ f) (h1 : 2*(f*f) < (2*n+1)*(2*n+1))
    (h2 : (2*n+1)*(2*n+1) < 2*((f+1)*(f+1)))
    (a : 2*(f*f)+1 < (2*n+1)*(2*n+1) → 0 < lead n f)
    (a' : (2*n+1)*(2*n+1) = 2*(f*f)+1 → lead n f = 0)
    (b : (2*n+1)*(2*n+1)+1 < 2*((f+1)*(f+1)) → lead n (f+1) < 0)
    (b' : (2*n+1)*(2*n+1)+1 = 2*((f+1)*(f+1)) → lead n (f+1) = 0) : Signs n := by
  intro m hm
  have fl : 0 ≤ lead n f := by
    by_cases e : (2*n+1)*(2*n+1) = 2*(f*f)+1
    · rw [a' e]; exact Int.le_refl _
    · exact Int.le_of_lt (a (by omega))
  have ce : lead n (f+1) ≤ 0 := by
    by_cases e : (2*n+1)*(2*n+1)+1 = 2*((f+1)*(f+1))
    · rw [b' e]; exact Int.le_refl _
    · exact Int.le_of_lt (b (by omega))
  rcases Nat.lt_trichotomy m f with l | l | l
  · have d := lead_down hm l
    have q := Nat.mul_le_mul (Nat.succ_le_of_lt l) (Nat.succ_le_of_lt l)
    have q' : m*m+2*m+1 ≤ f*f := by grind
    refine ⟨fun _ => by omega, fun h => by omega, fun h => ?_⟩
    omega
  · subst l; exact ⟨a, fun h => by omega, fun h => by
      rcases h with h | h
      · exact a' h
      · omega⟩
  · by_cases e : m = f+1
    · subst e; exact ⟨fun h => by omega, b, fun h => by
        rcases h with h | h
        · omega
        · exact b' h⟩
    · have l' : f+1 < m := by omega
      have d := lead_down (n := n) (by omega) l'
      have q := Nat.mul_le_mul (Nat.succ_le_of_lt l') (Nat.succ_le_of_lt l')
      have q' : (f+1)*(f+1)+2*(f+1)+1 ≤ m*m := by grind
      refine ⟨fun h => by omega, fun _ => by omega, fun h => ?_⟩
      omega

/-- The small rows, by computation. -/
theorem signs_small : ∀ n, n < 50 → 1 ≤ n → n ≤ root (2*n+1) ∧
    (2*(root (2*n+1) * root (2*n+1))+1 < (2*n+1)*(2*n+1) → 0 < lead n (root (2*n+1))) ∧
    ((2*n+1)*(2*n+1) = 2*(root (2*n+1) * root (2*n+1))+1 → lead n (root (2*n+1)) = 0) ∧
    ((2*n+1)*(2*n+1)+1 < 2*((root (2*n+1)+1)*(root (2*n+1)+1)) → lead n (root (2*n+1)+1) < 0) ∧
    ((2*n+1)*(2*n+1)+1 = 2*((root (2*n+1)+1)*(root (2*n+1)+1)) → lead n (root (2*n+1)+1) = 0) := by
  decide +kernel

/-- **The sign lemma.** -/
theorem signs (n : Nat) : 1 ≤ n → Signs n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro n1
  obtain ⟨r1, r2⟩ := root_spec (2*n+1)
  have odd : (2*n+1)*(2*n+1) = 2*(2*(n*n)+2*n)+1 := by grind
  by_cases small : n < 50
  · obtain ⟨h0, h1, h2, h3, h4⟩ := signs_small n small n1
    exact signs_of h0 (by omega) r2 h1 h2 h3 h4
  generalize root (2*n+1) = f at r1 r2
  have fn : n+2 ≤ f := by
    apply Nat.le_of_not_lt; intro l
    have := Nat.mul_le_mul (show f+1 ≤ n+2 by omega) (show f+1 ≤ n+2 by omega)
    have := Nat.mul_le_mul_right n (show 50 ≤ n by omega)
    grind
  have f2 : f < 2*n := by
    apply Nat.lt_of_not_le; intro l
    have := Nat.mul_le_mul l l
    have := Nat.mul_le_mul_right n (show 50 ≤ n by omega)
    grind
  -- the state at f+1 is b = f-n, e = 2n-f, the one at f is b-1, e+1
  obtain ⟨b, rfl⟩ : ∃ b, f = n+b := ⟨f-n, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, n = b+e := ⟨n-b, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, b = c+1 := ⟨b-1, by omega⟩
  have be : c < e := by
    apply Nat.lt_of_not_le; intro l
    have := Nat.mul_le_mul l l
    have := Nat.mul_pos (show 0 < c by omega) (show 0 < c by omega)
    grind
  have Ib := ih (c+1) (by omega) (by omega)
  have Ic := ih c (by omega) (by omega)
  have c1 : 1 ≤ c := by omega
  have r1' : 4*(c*c) + 4*c ≤ 2*(e*e) + 4*e + 1 := by grind
  have r2' : 2*(e*e) < 4*(c*c) + 12*c + 9 := by grind
  have Fc : e*e < 2*(c*c)+2*c → lead (c+1+e) (c+1+e+(c+1)) = - lead c (e+1) := by
    intro h
    have := lead_flip (b := c) (e := e+1) c1 (by omega) ⟨by grind, by grind⟩
    rwa [show c+(e+1) = c+1+e by omega, show 2*c+(e+1)+1 = c+1+e+(c+1) by omega] at this
  have Cc : 2*(c*c)+2*c+1 < (e+1)*(e+1) → lead (c+1+e) (c+1+e+(c+1)+1) = - lead (c+1) e := by
    intro h
    have := lead_flip (b := c+1) (e := e) (by omega) (by omega) ⟨by grind, by grind⟩
    rwa [show 2*(c+1)+e+1 = c+1+e+(c+1)+1 by omega] at this
  have step := lead_succ (c+1+e) (c+1+e+(c+1))
  obtain ⟨p1, p2, p3⟩ := Ic (e+1) (by omega)
  obtain ⟨q1, q2, q3⟩ := Ib e (by omega)
  refine signs_of (f := c+1+e+(c+1)) (by omega) (by omega) r2 ?_ ?_ ?_ ?_
  · intro h
    by_cases A : e*e < 2*(c*c)+2*c
    · have := p2 (by grind)
      rw [Fc A]; omega
    by_cases B : e*e+1 < 2*(c*c)+2*c+2*e
    · -- compare with the row before
      have fl := lead_flip (b := c) (e := e) c1 (by omega) ⟨by grind, by grind⟩
      have s0 : lead c e ≤ 0 := by
        obtain ⟨_, t2, t3⟩ := Ic e (by omega)
        by_cases t : (2*c+1)*(2*c+1) = 2*(e*e)+1
        · rw [t3 (Or.inl t)]; exact Int.le_refl _
        by_cases t' : (2*c+1)*(2*c+1)+1 = 2*(e*e)
        · rw [t3 (Or.inr t')]; exact Int.le_refl _
        · exact Int.le_of_lt (t2 (by grind))
      have g := gap_big (n := c+e) (by omega)
      have a : arrival (c+e+1) = arrival (c+e) + gap (c+e+1) := rfl
      have : lead (c+1+e) (c+1+e+(c+1)) = lead (c+e) (2*c+e+1) + 2*(gap (c+e+1) : Int) - 2*(c+e) := by
        rw [show c+1+e = c+e+1 by omega]
        unfold lead; rw [a]; grind
      omega
    · -- compare with the next place in the same row
      have cl := Cc (by grind)
      have s1 := lead_succ (c+1) e
      have e1 : c+2 ≤ e := by
        apply Nat.le_of_not_lt; intro l
        have : e = c+1 := by omega
        subst this; grind
      have t2 := (Ib (e+1) (by omega)).2.1 (by grind)
      have e2 : e < 2*c+2 := lt_of_sq (by grind)
      omega
  · intro h
    rw [Fc (by grind), p3 (Or.inr (by grind))]; rfl
  · intro h
    by_cases A : 2*(c*c)+2*c+1 < (e+1)*(e+1)
    · have := q1 (by grind)
      rw [Cc A]; omega
    · have fl := Fc (by grind)
      have s0 : 0 ≤ lead c (e+1) := by
        by_cases t : (2*c+1)*(2*c+1) = 2*((e+1)*(e+1))+1
        · rw [p3 (Or.inl t)]; exact Int.le_refl _
        by_cases t' : (2*c+1)*(2*c+1)+1 = 2*((e+1)*(e+1))
        · rw [p3 (Or.inr t')]; exact Int.le_refl _
        · exact Int.le_of_lt (p1 (by grind))
      omega
  · intro h
    rw [Cc (by grind), q3 (Or.inl (by grind))]; rfl

end Sand
