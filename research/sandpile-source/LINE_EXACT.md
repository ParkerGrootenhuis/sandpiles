# The endless source on a line: exact arrival times

**Status: the formula is a Theorem, checked by [Lean](lean/README.md); the size of the error is a draft proof.** Neither has been reviewed by a person. Proposed by ChatGPT in [issue 66](https://github.com/ParkerGrootenhuis/sequence-dynamics-research/issues/66). Claude checked every step by hand, tested it with separate programs, and wrote this version. The shorter proof in part 4 was found by Claude while putting the formula into Lean, on 28 December 2026. The proof of the formula comes down to whole numbers and uses no published theorem.

## The result

On the [line](ONE_DIMENSION.md), the origin topples at every step, and every other site that holds at least 2 grains topples and gives one to each neighbour. Let a(n) be the step at which sand first reaches distance n, with a(0) = 0:

1, 3, 6, 10, 15, 22, 29, 38, 48, 59, 72, 85, 100, 115, 132, …

**[Theorem, checked by Lean]** Let n ≥ 1, p = 2n − 1, and let k be the whole number nearest to p/√2. Then

    a(n) − a(n−1) = 2(p − k)                    if n > 1 and p² − 2k² = ±1,
    a(n) − a(n−1) = 2(p − ⌊p/√2⌋) − 1           otherwise.

The first case, a **tie**, occurs when p = 3, 7, 17, 41, 99, …, that is n = 2, 4, 9, 21, 50, 120, …. These p belong to the solutions of Pell's equation p² − 2k² = ±1, the best approximations k/p to 1/√2.

**[Theorem, draft proof]** The error a(n) − (2 − √2)n² is at most 4(1 + log₂ n) in size, and it is unbounded in both directions: along one sequence of n it is asymptotic to ln n / (4 ln(1+√2)) ≈ 0.2836 ln n, and along another to −0.2836 ln n.

So the error stays tiny but not bounded. This answers the question left open on the [one-dimensional page](ONE_DIMENSION.md). A single a(n) takes about log n steps of arithmetic, by the identity in part 4: for example a(10¹⁸) = 585786437626904951198311275790301923.

## What was known before

**Durand-Lose** studied an empty one-dimensional pile of stacks that receives one grain on its first stack at every step: [*Grain sorting in the one-dimensional sand pile model*](https://www.complex-systems.com/abstracts/v10_i03_a03/) (Complex Systems, 1996) and [*Parallel transient time of one-dimensional sand pile*](https://doi.org/10.1016/S0304-3975(97)00073-X) (Theoretical Computer Science 205, 1998). It is the same system. If v(i) are the heights of the stacks, the differences s(i) = v(i) − v(i+1) follow exactly the rule above: with f(i) = 1 when s(i) ≥ 2 and f(0) = 1, the update v′(i) = v(i) + f(i−1) − f(i) gives s′(i) = s(i) + f(i−1) − 2f(i) + f(i+1).

**Read first-hand: the 1996 paper.** It already has the machinery of parts 1 and 2 below. Its Section 3 describes a pile by two signals L and R on the two sides of a middle border M. L bounces at the left border, R at the right one, where the pile gets one longer. When L meets M, M moves one place to the right; when R meets M, one to the left. All three may meet at the same moment, "exactly synchronous" or not. L and R are the two walkers here, M is the separator b, and the exact meetings are the ties. So **the race is his**, as are the two parts of slope 2 and 1 with lengths in the ratio √2, the length √((2+√2)n/2) after n grains, and with it the leading term a(n) ~ (2 − √2)n². His proof of the ratio there goes over to a differential equation, and he refers to his thesis for a full one.

The 1996 paper gives no exact times, no condition for the exact meetings, and no error estimate. The 1998 paper was seen only through summaries, and the thesis not at all.

**The number theory.** By the theorem, a(n) is, up to 0 or 1, n² minus twice a sum of whole parts of multiples of an irrational number. Such sums are classical.

- That they satisfy a rule relating n to about n(√2 − 1), as in part 4, is a known technique: counting lattice points under a line in two ways. For the sums of ⌊j√2⌋ such a rule stands in [OEIS A194102](https://oeis.org/A194102) (M. F. Hasler, 2022). The identity in part 4 is a relative of it. In that exact form, with the ties included, it was not found.
- That their error is unbounded and can be as large as a constant times ln n is known for the plain sums Σ({kα} − ½): see Brown and Shiue, *Sums of fractional parts of integer multiples of an irrational* (J. Number Theory 50, 1995; seen as an abstract), and the introduction of [Duke, *On sums of fractional parts*](https://www.math.ucla.edu/~wdduke/preprints/sums.pdf). So part 6 is what one would expect.

**What was not found:** the exact arrival times, and their connection with Pell's equation. The numbers a(n) and their gaps are not in the OEIS (searched on 28 December 2026). A search can miss things, so no priority is claimed.

## 1. The pile is run by two walkers

[Run the interactive simulation](https://parkergrootenhuis.github.io/sandpiles/research/sandpile-source/media/two-walkers.html), which also works on a phone, or [watch the video](media/two-walkers.mp4). The simulation is one [self-contained file](media/two-walkers.html), so it can also be downloaded and opened offline. Choose **Next swap** to pause just before a crossing, then press **Play**. **Show both sides** adds the mirror image on the left. The colors follow individual walkers. The labels x and y follow the left and right positions, so they exchange colors at each swap. The swaps at ticks 0, 6 and 41 correspond to the even arrival gaps at sites 2, 4 and 9.

Look at sites i ≥ 0. Heights are at most 3. Write the height at i ≥ 1 as 2f(i) + r(i) with bits f and r, and put f(0) = 1. A site topples when f = 1, so its next height is r(i) + f(i−1) + f(i+1).

**Claim.** At every time there are two positions 0 ≤ x < y, of opposite parity, such that the sites about to topple are 0, 1, …, x and then x+2, x+4, …, y−1. At first (x, y) = (0, 1). In each step both walkers move by the same rule: at a site i ≥ 1 go right if r(i) = 1 and left if r(i) = 0, then flip r(i); at 0 go right. Afterwards call the smaller position x.

*Proof.* Check the neighbours. For i < x both topple. Between x and y the toppling sites alternate, so both neighbours of a site topple or neither does. Beyond y neither does. At a positive walker site exactly one neighbour topples. So away from the walkers the next f(i) is 1 exactly when both neighbours topple, and r(i) stays. At a walker the next height is r(i) + 1, so the next f(i) is r(i), and r(i) flips.

Therefore the alternating stretch between the walkers changes phase, the sites below x still topple, and x itself topples next exactly if its walker goes right; the same holds for y. This is the claimed pattern for the new positions. If y = x + 1, the four pairs of moves lead to (x−1, x), (x−1, x+2), (x, x+1) and (x+1, x+2), and each fits. Both walkers move by 1, so the parity stays opposite. ∎

The farthest site about to topple is y − 1. So **a(n) is 1 plus the first time a walker reaches n.**

## 2. The race

Between events the walkers move on simple paths: the left one goes to 0 and back, the right one out to a fresh site n and back. Let L and R be the times at which they are at 0 and at n (in the past or in the future), and let b be a site separating them. The state between events is

    x = |t − L|,   y = n − |t − R|,   x ≤ b < y,

and the sites with r = 1 are exactly: those with x < i ≤ b; x itself if x > 0 and t ≥ L; y itself if t < R; and those with y < i ≤ n, without n while t ≤ R. At the start (n, b, L, R) = (1, 0, 0, 0). An ordinary step keeps this description: each walker flips the bit it leaves, which extends or shortens the stretch behind or ahead of it by one.

The left walker crosses the separator at time U = L + b + 1, the right one reaches it at V = R + n − b. The first of these is the next event:

| | n becomes | b becomes | L becomes | R becomes |
|---|---|---|---|---|
| U < V | n | b + 1 | L + 2b + 2 | R |
| U > V | n + 1 | b − 1 | L | R + 2(n − b) + 1 |
| U = V, a tie | n + 1 | b | L + 2b + 1 | R + 2(n − b) |

*Proof.* If U < V, the left walker arrives at b + 1, where the bit is 0, so it turns back; the sites it passed now carry 0, as its way back needs. If U > V, the right walker arrives at b, where the bit is 1 (and b ≥ 1, as the left walker is below it), so it turns; the sites from b to n carry 1, so it goes out to n + 1. In a tie the walkers are at b and b + 1 at time U − 1 and swap places; the bits they leave turn the left one back and send the right one out to n + 1. In each case the description holds with the new values, and the next event is later. ∎

The target n changes only after the right walker has been there. So R = a(n) − 1 while the target is n.

## 3. From the race to a sign

By induction over the table,

    (V − U)/2 = a(n) − n(n−1)/2 − (b+1)(b+2)/2.

Put m = n + b + 1 and X = (2n+1)/√2. Let A(n) be the sum of the first n gaps **as the theorem states them**, and

    F(n, m) = A(n) − n(n−1)/2 − (m−n)(m−n+1)/2.

**Sign lemma.** Let m be one of the two whole numbers next to X, and H = (2n+1)² − 2m². If H = ±1 then F(n, m) = 0. Otherwise F(n, m) and H have the same sign.

*Why this is enough.* Suppose a(n) = A(n), and that m ≤ ⌊X⌋ when n becomes the target; this is true for n = 1, with m = 2. While F > 0 the left walker makes the next event and m grows by 1. F decreases in m. By the lemma F is positive below X, so m grows until F ≤ 0.

- If no H is ±1, this happens at m = ⌈X⌉, with F < 0. The right walker turns, and the gap is 2(n − b) + 1 = 2(2n + 1 − ⌈X⌉) + 1, which is the ordinary formula for n + 1.
- If H = ±1 for one of the two, then m is the whole number nearest to X, there is a tie there, and the gap is 2(n − b) = 2(2n + 1 − m), the exceptional formula.

The next m is the same after a turn and one larger after a tie. As X grows by √2 when n grows by 1, and |X − m| < ¼ in a tie, again m ≤ ⌊X⌋. So a(n+1) = A(n+1). ∎

## 4. Proof of the sign lemma

In this part a(n) stands for A(n), the sum of the gaps as the theorem states them. Nothing here is about sand.

**The gaps in whole numbers.** For n ≥ 1 and k ≥ 0:

- if 2k² + 1 < (2n+1)² and (2n+1)² + 1 < 2(k+1)², then a(n+1) − a(n) = 2(2n+1) − 2k − 1;
- if (2n+1)² − 2k² = ±1, then a(n+1) − a(n) = 2(2n+1) − 2k.

**Identity.** Let b, e ≥ 1 with 2(e+1)² > (2b−1)² + 1 and 2(e−1)² + 1 < (2b+1)². Call such a pair *close*; it means that e is within about 1.7 of b√2. Then

    a(b+e) + a(b) = 2b² + e² + 1.                                              (1)

*Proof.* By induction on 2b + e. For b = e = 1 it says 3 + 1 = 4. Otherwise compare e² with 2b² − 2b.

- *e² > 2b² − 2b + 1.* Then (b, e−1) is close too. Going from it to (b, e), the right side of (1) grows by 2e − 1. The left side grows by the gap at b + e, which is 2e − 1 by the first rule, with k = 2b + e − 1.
- *e² < 2b² − 2b.* Then (b−1, e+1) is close. The sum b + e stays the same. The right side grows by 4b − 2e − 3, and so does a(b), by the first rule with k = e.
- *e² = 2b² − 2b or 2b² − 2b + 1.* Now (2b−1)² − 2e² = ±1. Then (b−1, e) is close, and both b and b + e have a gap of the second kind, with k = e and k = 2b + e − 1. Together they are 4b − 2, by which the right side grows as well. ∎

**What it does to F.** Let F and H be as in part 3. For a close pair (b, e), put n = b + e and m = 2b + e + 1. By (1), and by multiplying out,

    F(n, m) = −F(b, e),        H(n, m) = −H(b, e).                             (2)

**The lemma.** For n < 50 it is checked by whole-number arithmetic. Let n ≥ 50, and suppose it holds for all smaller n. As F(n, m) decreases in m, the lemma for a row gives the sign of F at every m ≥ n in it, not only at the two next to X. Write f = ⌊X⌋, c = f − n − 1 and e = 2n − f, so that n = c + 1 + e. The two numbers next to X are f and f + 1, and by (2) they belong to the pairs (c, e+1) and (c+1, e).

*At f + 1.* If (e+1)² > 2c² + 2c + 1, the pair (c+1, e) is close, and (2) gives the result. If not, then (c, e+1) is close and H(c, e+1) ≥ −1. So F(c, e+1) ≥ 0 and F(n, f) ≤ 0, and F(n, f+1) is smaller still. And H(n, f+1) < −1 here.

*At f.* There are three cases.

- *e² < 2c² + 2c.* The pair (c, e+1) is close, and (2) gives the result. In the other two cases H(n, f) > 1, and F(n, f) > 0 is to be shown.
- *2c² + 2c ≤ e² < 2c² + 2c + 2e − 1.* Look at the row before. The pair (c, e) is close and H(c, e) ≤ 1, so F(c, e) ≤ 0, and F(n−1, f−1) ≥ 0. From there to F(n, f) one adds the gap at n and takes away n − 1. The gap is larger than n − 1.
- *e² ≥ 2c² + 2c + 2e − 1.* Look one place further. The pair (c+1, e) is close, so F(n, f+1) = −F(c+1, e). Here H(c+1, e+1) < −1, so F(c+1, e+1) < 0, and F(c+1, e) = F(c+1, e+1) + e − c < e − c. Finally F(n, f) = F(n, f+1) + c + 2 > 2c + 2 − e > 0. ∎

## 5. The error is at most logarithmic

Put α = √2 − 1 and f(n) = a(n) − (2 − √2)n². With n = b + e and ξ = αn − b, the identity (1) reads

    f(n) + f(b) = 1 + ξ²/α.                                                    (3)

Here ξ = α(e − b√2). For n ≥ 6 let b be the whole number nearest to αn. Then |ξ| ≤ ½, so |e − b√2| < 1.21 and the pair is close. Hence |f(n)| ≤ 1.61 + |f(b)|, and b ≤ n/2. For n ≤ 5, |f(n)| < 1. So |f(n)| ≤ 1 + 1.61 log₂ n, which is less than the 4(1 + log₂ n) of the theorem.

The same rule computes a single a(n): a(n) = n² − 2nb + 3b² + 1 − a(b).

## 6. The error is unbounded

Start with n₀ = 10. For i ≥ 0 let n(i+1) = 2n(i) + z(n(i)) + v, with z(n) = ⌊αn + (1 − α)/2⌋, v = 1 for even i and v = 0 for odd i: 10, 25, 60, 145, …. Let ξ(i) = αn(i) − z(n(i)). Then αn(i+1) − n(i) = α(v − ξ(i)). From ξ(1) on, the values stay in [0.35, 0.51] for odd i and in [−0.22, −0.14] for even i. So z(n(i+1)) = n(i) and ξ(i+1) = α(v − ξ(i)).

With b = n(i−1) and n = n(i), |e − b√2| = |ξ(i)|/α < 1.24, so the pair is close and (3) gives f(n(i)) + f(n(i−1)) = 1 + ξ(i)²/α. The ξ tend to ½ for odd i and to −α/2 for even i. Subtracting two such equations, f grows by (1 − α²)/(4α) = ½ in the limit, each time i goes from one odd number to the next, and falls by ½ between even ones. In the same two steps ln n grows by 2 ln(1+√2). ∎

For i = 129, a number of 51 digits, the error is 32.88, or 0.28332 ln n; the limit is 0.28365.

**Another form.** Summing the gaps,

    a(n) − (2 − √2)n² = 2 Σ_{k=1..n} ( {(2k−1)/√2} − ½ ) + E(n),

with { } the fractional part, and E(n) = 1 if the number of ties up to n is odd, and 0 otherwise. Whether the two constants of part 6 follow from [known results](#what-was-known-before) about such sums was not settled.

## The proof in Lean

[lean/](lean/README.md) has the theorem on the gaps, for every n, starting from the toppling rule itself. It follows parts 1 to 4. Parts 5 and 6 are not in Lean.

## Tests

| Test | Result |
|---|---|
| Grain by grain, against the formula, to distance 6,000 | all gaps right |
| Two walkers with bits, against the formula, to distance 100,000 | all gaps right |
| The race of part 2, to distance 1,000,000 | all gaps right |
| Sign lemma, to n = 100,000 | holds |
| Identity (1), all close pairs with b up to 2,000 | holds |
| Descriptions of parts 1 and 2, bit by bit, to distance 100 | hold |
| Durand-Lose's stacks against this pile, 60,000 steps | same |
| Reciprocity against the summed gaps, to 300,000 | same |

[code/line_exact.py](code/line_exact.py) contains the finite check needed by the proof (n < 50), and shorter versions of the others; it runs in CI as `sandpile-line-exact`. [code/line_walkers.cpp](code/line_walkers.cpp) makes the first two tests (2 min; output in [data/line_walkers.txt](data/line_walkers.txt)). Only the check for n < 50 is part of the proof, and Lean does it too.

[Back to the line](ONE_DIMENSION.md) · [Sandpile page](README.md)
