import Mathlib

/-!
# Does the Angel have to be really smart?

Source: https://mathoverflow.net/questions/361935
Credit: Ville Salo, MathOverflow question 361935.

Question formalized (the post's main question, about the infinite board): is there a polynomial-time
winning strategy for the Angel in the 2-angel game, that is, a function in FP that maps the current
position, given in the *list encoding*, to the Angel's next position, and that wins? `main` states
exactly this and only this.

The post also asks, separately, the same for the `n`-finitary game (the board is the box
`{-n, ..., n}^2`, the Angel wins by exiting the box, and the board is given explicitly). That is a
different question: the post says the answers may depend on the encoding and does not claim they agree.
It is not part of this statement, and a finitary version should be stated in its own file.
The informal follow-up "what is the complexity?" has no precise formal content beyond polynomial time and
is not formalized.

The game and encoding below are stated conventions. Where the post is silent or ambiguous, the choice
is listed here:

* Power 2. A landing square `p` for the Angel at `a` has Chebyshev distance `0 < dist a p ≤ 2`, and
  `p` must be uneaten. Only the landing square matters; squares passed over may be eaten. The post's
  inequality `|p - p'|_∞ ≤ k` literally also allows `p' = p`; that is excluded here, because the post
  also forbids the Devil from eating the occupied square, so a stay would always be legal and the
  question would be trivial (even for power 1), which is not the angel problem the post is about.
  (A chess king move lands on a different square.)

* Devil. The Devil eats one uneaten square other than the Angel's square ("turning a coordinate of
  `x` to 1" with `(x', p) ∈ X`). It must move; there is no other restriction.

* Move order. The post does not say who opens. Here the Angel moves first from the empty board with the
  Angel at the origin; the Devil then moves, and so on.

* Winning. The strategy is a function of the current position only (the post: "we may clearly base our
  strategies on only the current state"). It wins if on every position that can arise when the Angel
  follows it against every Devil, the strategy's move is legal, so the Angel is never stuck (an infinite
  play, the Angel never has no legal move).

* List encoding. A position is the word `w0 3 w1 3 ... 3 wn`, where `w0` is the Angel's square and
  `w1, ..., wn` list the support of `x` (each eaten square once), each `wi` of the form
  `{0,1}* 2 {0,1}*`. The post leaves open the order of the `wi`; here `f` must work for every
  listing order of the position and its output must be a list encoding (in some order) of the next
  position. The post says "in binary" without a sign convention; here a coordinate is sent to a natural
  number by the zigzag bijection (`ofNat n ↦ 2n`, `negSucc n ↦ 2n+1`), and that number is written in
  the shortest binary string with no leading zeros (zero is the empty string). Any other fixed
  polynomial-time sign convention gives an equivalent question.

* FP. `Turing.TM2ComputableInPolyTime`: a multi-stack Turing machine computes `f` on words over the
  four symbols `0, 1, 2, 3` in time polynomial in the length of the input word. `f` is a total
  function on all words; it is only constrained on encodings of positions the strategy can reach.
  On those positions the Angel always has a legal move (that is part of winning), so nothing is
  required about trapped positions.
-/

namespace OMA.S_mo_361935

inductive Glyph where
  | zero
  | one
  | coordSep
  | wordSep
deriving DecidableEq

abbrev Square : Type := ℤ × ℤ

def dist (a b : Square) : ℕ :=
  max (Int.natAbs (a.1 - b.1)) (Int.natAbs (a.2 - b.2))

def natOfInt : ℤ → ℕ
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

def bitsAux (n : ℕ) (acc : List Glyph) : List Glyph :=
  if h : n = 0 then
    acc
  else
    bitsAux (n / 2) ((if n % 2 = 0 then Glyph.zero else Glyph.one) :: acc)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

def bits (n : ℕ) : List Glyph :=
  if n = 0 then [] else bitsAux n []

def encodeSquare (p : Square) : List Glyph :=
  bits (natOfInt p.1) ++ [Glyph.coordSep] ++ bits (natOfInt p.2)

def encodeOrdered (angel : Square) (order : List Square) : List Glyph :=
  encodeSquare angel ++ order.flatMap fun q => Glyph.wordSep :: encodeSquare q

structure Position where
  eaten : Finset Square
  angel : Square
  safe : angel ∉ eaten

def initial : Position where
  eaten := ∅
  angel := (0, 0)
  safe := by simp

abbrev legalLanding (pos : Position) (p : Square) : Prop :=
  0 < dist pos.angel p ∧ dist pos.angel p ≤ 2 ∧ p ∉ pos.eaten

def moveAngel (pos : Position) (p : Square) (hp : p ∉ pos.eaten) : Position where
  eaten := pos.eaten
  angel := p
  safe := hp

def eat (pos : Position) (q : Square) (hq : q ≠ pos.angel) : Position where
  eaten := insert q pos.eaten
  angel := pos.angel
  safe := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with hmem | hmem
    · exact hq hmem.symm
    · exact pos.safe hmem

def ValidListing (eaten : Finset Square) (order : List Square) : Prop :=
  order.Nodup ∧ ∀ q : Square, q ∈ order ↔ q ∈ eaten

def Represents (w : List Glyph) (pos : Position) : Prop :=
  ∃ order : List Square, ValidListing pos.eaten order ∧ w = encodeOrdered pos.angel order

inductive Player where
  | angel
  | devil

inductive Reachable (σ : Position → Square) : Player → Position → Prop where
  | start : Reachable σ .angel initial
  | angelMoves {pos : Position} (h : Reachable σ .angel pos) (hl : legalLanding pos (σ pos)) :
      Reachable σ .devil (moveAngel pos (σ pos) hl.2.2)
  | devilEats {pos : Position} {q : Square} (h : Reachable σ .devil pos) (hq : q ≠ pos.angel)
      (hn : q ∉ pos.eaten) :
      Reachable σ .angel (eat pos q hq)

def IsWinning (σ : Position → Square) : Prop :=
  ∀ pos : Position, Reachable σ .angel pos → legalLanding pos (σ pos)

def Agrees (σ : Position → Square) (f : List Glyph → List Glyph) : Prop :=
  ∀ pos : Position, Reachable σ .angel pos → ∀ w : List Glyph, Represents w pos →
    ∃ hl : legalLanding pos (σ pos), Represents (f w) (moveAngel pos (σ pos) hl.2.2)

def TuringInFP (f : List Glyph → List Glyph) : Prop :=
  Nonempty
    (Turing.TM2ComputableInPolyTime (fun w : List Glyph => w) (fun w : List Glyph => w) f)

theorem main :
    ∃ σ : Position → Square,
      IsWinning σ ∧ ∃ f : List Glyph → List Glyph, TuringInFP f ∧ Agrees σ f := by
  sorry

end OMA.S_mo_361935
