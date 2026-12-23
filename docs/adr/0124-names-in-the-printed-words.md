# 124. Names for formulas in the printed words

- **Status:** Accepted
- **Date:** 2026-12-23

## Context

The checker prints each statement from the formulas it checked ([ADR 68](0068-the-checker-prints-only-what-it-checked.md)),
and two proofs of one statement print one text ([ADR 71](0071-one-statement-prints-one-text.md)). Every product is
printed expanded, and every root, one over something, and log is printed in full at each place where it is. So a
statement about three bodies under gravity prints at 22 to 64 KB, where the site takes a goal of at most 24 KiB,
and a reader cannot see what it says: one claim of a held goal, `9 M G^6 |rA - r A_inf|^2 <= ...`, is 21 KB.

## Decision

**`let(name, formula)` names a formula for the words.** The value is the formula itself. Every proof, every rule,
and the second checker read it written out, as before. Only the words print the name:

```python totum
x, y, vx, vy, A10, A20 = (unknown(n) for n in ("x", "y", "vx", "vy", "A10", "A20"))
r = let("r", sqrt(x**2 + y**2))


@theorem
def the_eccentricity_vector_stays_put():
    with given(x**2 + y**2 > 0):
        ir = let("ir", 1 / r)
        L = let("L", x * vy - y * vx)
        A1 = let("A1", vy * L - x * ir)
        A2 = let("A2", -vx * L - y * ir)
        orbit = [(x, vx), (y, vy), (vx, -x * ir**3), (vy, -y * ir**3)]
        return lasts(
            orbit,
            [],
            never_falls=[A1 - A10 >= 0, A10 - A1 >= 0, A2 - A20 >= 0, A20 - A2 >= 0],
            throughout=[x**2 + y**2 > 0],
        )
```

```text
r stands for sqrt(x**2 + y**2)
ir stands for (1 / (r))
L stands for x * vy - vx * y
A1 stands for -x * ir + vy * r * ir * L
A2 stands for -vx * r * ir * L - y * ir
x changes at the rate vx
vx changes at the rate -x * ir**3
y changes at the rate vy
vy changes at the rate -y * ir**3
A10, A20 never change
at every moment: x**2 + y**2 > 0
at first: -r * ir * A10 + A1 >= 0 and r * ir * A10 - A1 >= 0 and -r * ir * A20 + A2 >= 0 and r * ir * A20 - A2 >= 0
so, from then on: -r * ir * A10 + A1 >= 0 and r * ir * A10 - A1 >= 0 and -r * ir * A20 + A2 >= 0 and r * ir * A20 - A2 >= 0
```

`r * ir` is printed because that is the formula that was checked: the prover writes `A1 - A10` over the common
denominator `r`, and a name never hides that.

1. **The program chooses the names** (a host decision). A statement without one prints as before, byte for byte.
2. **Which names a statement has.** Those that what the statement says was made with, through the way each formula
   was written (`Unknown.shape`), and those that the code of its theorem made before the statement; of either, those
   whose formulas are made of atoms that the statement has. So a root that a law of the library writes, such as the
   distance in `interacting_bodies`, takes the program's name. A name made in another theorem never comes in.
3. **Where a name prints.** A name of one atom (a root, one over, an exponential, an integral) prints wherever that
   atom would, also inside other atoms and in formulas that the program never wrote, such as computed rates. Any
   other name prints where `_fold` finds its formula in a formula: the formula is divided by the name's formula,
   from the name of the most terms to that of the fewest, what the name is multiplied by is folded in turn, and the name
   is kept where it prints the formula shorter.
   That is done a few times over (at most four), so `m * m` can come out. Only a name whose formula has no atom
   that the formula lacks is tried, so no atom comes into a formula's words that is not in it.
4. **The lines of the names** come first, `A stands for ...`, in the order of the names, each printed with the
   earlier names alone. Only names that a printed line uses, directly or through another line, are printed.
5. **Everything else is worked out from the written-out formulas**, as now: which unknowns never change, what a
   number of `same_for_all` is made of, the bounds.

## The file

A statement may have `let`: a list of `[name, formula]`, where a formula is written as a polynomial whose factors
are atoms, by number, or earlier names, by name: `["A1", [["1", [["L", 1], [3, 1], ...]]], ...]]`. No rule reads
it. The second checker works each formula out in atoms alone (`_expanded`), within a cap of 20,000 terms while it
works, and keeps it as a `Let` in `Statement.lets`. The statement that every rule reads is the same with `let` or
without it; a test reads both and compares them field by field. For `same_for_all`, `let` is on the statement
around, and refused on the one inside.

There is no `shown` field. The design asked the prover to write each formula with its names, and the checker to
ask that it is the formula exactly. Here the checker folds the names in itself, from the formula alone. So the words
are a function of the checked statement and its names, and of nothing that a proof or a prover writes (the review's
M-2): an open goal and its proof, and two proofs, print one text. A file with `shown` is refused, as a field that
nothing reads. Each folded form is held to be the formula exactly, as a polynomial (`_ask` in `_Names.shown`):
never only where its atoms have a value.

## What the second checker refuses

Each with its message, in `certificates/lets.py`:

- **A name that could read as something else.** One word, `[A-Za-z][A-Za-z0-9_]*`, which is no name of an atom,
  a field or a motion that defines numbers; no word that a formula prints for a function (`sin`, `sqrt`, `pi`);
  and no word that the lines are made of (`so`, `given`, `at`, `stands`, `for`, ...). In a statement with names, no
  name of an atom may have the word `stands`.
- **A name of too little.** A number, one unknown, a whole number, pi, or a box root alone: each prints as one word
  already. Two names of one formula: then one formula would print two ways in one text.
- **A name that refers to a later one,** or to what is no atom, and a formula that passes the cap.
- **A name over what the words bind after its line** (the review's B-1). The lines of the names come first. A reader
  who reads `R stands for sqrt(s**2 + x**2)` the usual way, by scope, takes R for a number fixed there, and then
  `integral(R ds from 0 to 1)` is R, which is another claim. So a name may not reach, at any depth, an unknown that a
  part of the statement binds: the parameter of an integral, and what changes along one by parts; the numbers that
  an ending of `tells` or `goes` says there are, and those it is said for each of; the numbers of `same_for_all` and
  the fields it chooses; the points of a premise; the coordinates of a field; the root of `root_between`; the
  values of `there_is` with a witness; what each step of `repeats` has anew; what may be other for each n; and the
  unknowns and arguments of a motion that defines numbers. A name of a whole integral is taken: its parameter is
  bound inside it. This is asked once the statement is checked, as what `repeats` has anew is known only then. Each
  line says `stands for`, which reads as a name for a formula, and not `let`, which reads as a number fixed there.
- **A rule whose words are not made by `in_words` from the checked formulas:** those that write their own words from
  data (a network, a code), `partials`, whose residuals are printed as text made while they are checked, and
  `handover`, which prints the rates of each stage in that stage's own atoms. Where a theorem's words go into the
  words of a law, they are printed without its names, as they stand beside formulas of the law's own atoms.

## Why it cannot print a false text

Delete the lines of the names, and put each name's formula, in brackets, wherever the name is printed. Each formula
of the result is, as a polynomial, the one that the checked statement has there: `_Names.shown` asks that, exactly,
and an atom's name stands for that atom. So the result is the text that the printer prints of the checked statement
without names, but for the order and grouping of terms, and that text is what was checked (ADR 68). The reading as a
macro is the only reading: names are unique in a statement and no name is the name of anything else in it, so each
name means one formula; and no name reaches an unknown that the words bind later, so the scope reading gives the same
claim. No line other than the line of a name opens with `<word> stands for `: "stands" is in no other text that the
words of such a statement print (a test reads every string of `words.py`), no name is "stands", and no atom's name has
it. A theorem's line is one Python name and is not indented.

No rule, link, `Placed`, `use`, `_atom_key`, `same_for_all`, `whether` or step reads a name: they see the statement
as it is without names. So a name cannot make a proof pass, and cannot stand for anything in another statement.

## Measured sizes

One copy of the words of each open goal, as the checker prints it, before and after names that the program gave to
its roots, the ones over them, and its repeated sums and products. The programs are copies of the held goals with
`let` lines added and nothing else changed.

| Goal | Without names | With names | Names |
|---|---|---|---|
| c-824deb764b76 (the periapse settles at a rate C over t) | 63,702 B | 9,938 B | 20: three roots, five ones over, M, m, YV3, DD3, KE0, uu, qu, s2, reps, rA1-3 |
| c-219d980d387c (zero energy, all part) | 22,116 B | 8,117 B | 20: six roots, three ones over, M, T0, YV1-3, DD1-3, sp1-3 |
| c-9c36935fb296 (the trips have a common bound) | 22,338 B | 6,431 B | 19: six roots, three ones over, M, P, S12, S13, S23, T0, YV1-2, DD1-2 |

The site prints two copies of an open goal, so c-824deb764b76 comes to 19,876 B, under the 24,576 B cap. The names
there could not include `|rA - r A_inf|^2`, as `A_inf` is a number that a way of `goes` says there is (B-1); the
claim is folded through `rA1`, `rA2`, `rA3`, `M` and `m` instead. With names, the second checker takes 0.06 s to
0.32 s more on each of these files, to check it and print its words (0.17 s to 0.60 s in all; the best of three runs
on a loaded machine).

## What was decided against

- **Shown forms in the file**, written by the prover from the forms that the program wrote (the design). The prover
  writes a formula over a common denominator, so `rA - r Ai`, with `rA` over `m`, is written as `(T - r Ai m) / m`,
  which is not `rA - r Ai` as a polynomial but only where `m (1/m) = 1`. Most forms that a program writes would have
  had no exact shown form, and the text would have depended on how the prover carried them (the review's M-2).
- **The printer names atoms by itself** (`{1}`, generated words): it changes every text that is printed now.
- **Names as atoms that the checker reads,** with a defining equation: every reader would have to know them.
- **Names from every `let` of a program.** A name made for one theorem would change the words of another, and a
  program that `use`s the library would print names that the library gave.
- **Printing every formula as the program wrote it,** as a tree: one meaning would have many texts.

## What is not done

- Names inside a proof: steps print nothing.
- Names in the words of the rules above that refuse them, and in a law's words.
- Names in statements about a motion followed in boxes (`reaches`, `periodic_orbit`): their atoms are numbered as
  the motion is followed, and no name is taken from what they say. The words print without names.
- The fold is not the shortest form: it divides by one name at a time, in a fixed order, so a formula that is a sum
  of squares of names may print expanded in part. It is always the formula exactly.
- A proof whose theorem names more formulas, before its statement, than the goal's code does prints another text
  than the goal, as its names are the statement's too. An answer copies the goal's names, and adds none there.
- The site compares texts letter by letter. Two programs that name things differently print two texts, as two that
  name their unknowns differently do now. Comparing by meaning, with the names put back, is for the site.

## Consequences

A goal of three bodies prints in a third to a sixth of its size, and its lines can be read. Nothing that is printed
now changes. The words of a statement depend on the names that its program gave, and on nothing else that is new.
