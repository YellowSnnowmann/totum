# 129. Bounded work for every check

- **Status:** Accepted
- **Date:** 2026-12-24

## Context

The second checker (`src/totum/certificates/`) reads files that anyone may write, and a site runs it with limits on
time and memory: a file that holds it past them gets a wrong "not proved", and a memory kill can end more than the
check. [ADR 127](0127-caps-as-a-proof-file-is-read.md) caps what a file may hold as it is read, and
[ADR 128](0128-a-cap-on-the-exact-numbers-of-a-check.md) the exact numbers that a check works out. Neither bounds
the work under those caps, and small files still held the checker for many seconds:

- **A sum of two large numbers is as much work as their product.** `Fraction` takes the gcd of what it adds, so a
  sum of two fractions of 1,000 words costs about as much as their product. A file of 2.6 KB whose `_vanishes`
  merged such numbers took 18 s, inside every cap.
- **A power of one term grows its number.** Squaring a fact 14 times had `_vanishes` raise 3 y to the power
  16,384,000, from 649 bytes: 11 s.
- **Clearing roots and one over sums multiplies out.** A product of 13 atoms one over a sum, given and checked in
  1,583 bytes, took 20 s and 1.8 GB.
- **Printing repeated itself.** A statement was printed again for each theorem that showed it, and for each entry
  of `shows`.
- **A gzip file unpacks to more.** 20 MB of blanks fit in 19.5 KB, and took 5.6 s to read.

Measured with a2d22974 and with this change, each file alone in a process on CPython 3.14.2, in CPU time, on a
machine running other work at the same time. The times marked * are of 4b658945, measured on the same machine by
the review of this design: wave A changed nothing of their work.

| File, written by hand | Size | Before | Now |
| --- | --- | --- | --- |
| merges of large numbers in sums | 2.6 KB | 18.0 s | refused, 0.17 s |
| merges of large numbers in one product | 3.4 KB | 17.0 s | refused, 0.16 s |
| merges inside products, 12 by 12 | 9.7 KB | 19.9 s | refused, 0.27 s |
| a fact squared 14 times | 649 B | 11.0 s | refused, 0.00 s |
| a product of 13 atoms one over 1 + x + x^2 | 1.6 KB | 19.8 s, 1.8 GB * | refused, 2.2 s, 235 MB |
| `lasts` of a chain of 18 atoms one over 1 + c + c^2 | 1.4 KB | 14.8 s, 1.5 GB * | refused, 2.7 s, 390 MB |
| the same product, with 20 unused unknowns of 1,000 characters | 21.7 KB | not measured | refused, 3.6 s, 539 MB |
| one open statement shown 100,000 times by 2,000 theorems | 274 KB | over 45 s * | taken, 0.09 s |
| 20 MB of blanks in gzip | 19.5 KB | 5.6 s | refused, 0.07 s |

## Decision

**One unit of work.** A unit is about 0.1 µs of CPython. Each charge is made before the work that it stands for, by
the primitive that does the work, so every rule that calls it is covered, and so is a rule added later. A formula
weighs 10 for each term and 1 for each factor of it, and a number has 1 + (bits of its top and bottom) // 64 words.
In `polynomials.py`: a product costs 10, the weight of each times the terms of the other, and the words of the
numbers of one times those of the other; each merge of two numbers in a product or a sum costs the words of one
times the words of the other, as it comes; a sum costs 10, the weight of both, its merges and, past one word, its
scale times the words of what it scales; a pass over a formula costs 10 and its weight; a power of one term costs
the square of the words of its number to the power, by ADR 98's estimate, before it is made. `work.py` holds the
unit, and an add, subtract, multiply and divide of two numbers, charged 10 and words times words, for a module that
works out its own numbers.

**One budget for each statement, sized by what it writes.** A statement may spend 5,000,000 units and 10,000 for
each byte that it writes, for its reading, its check, its names, its constructions and its words. Its bytes are
those of its compact JSON in UTF-8, worked out without writing it, with each number that names another statement
(`use`, `kept`, `ends`, `at_end`, a link's `statement`, `sides`, `of`, `back`, and a law's uses) counted as 6
bytes, so that numbering the statements of a file again, as `totum` does to check one theorem alone, changes no
allowance. The steps of a motion that `check_file` spools to disk count as the list that they stand for, so the
two readers give one size. The `import` step names a fact of the proof around it, not a statement, and counts as
written. No honest statement spends more than a nineteenth of its allowance: the nearest, a `partials` of the
curvature of a ripple in `cosmos`, spends 21.2 million of 412.8 million, and the most of `motion`, gravity's energy
kept along a central pull, 10.8 million of 251 million.

**Laws are bounded one at a time, as statements are.** Each law gets its own budget of the same size, for its
check, its proofs and the prints of the theorems it uses. This replaces "one of their own (A + k·b of the laws
part)": the prover writes laws one at a time, so an allowance of the whole part would be known only once every law
is written, too late for the prover to refuse first what the checker refuses. `most_work` bounds their total, as it
does the statements'.

**The budget that is spent is the current one.** It lives in a `ContextVar`, so each thread and task has its own,
and none is shared by default. With no budget current, a private function spends nothing, as before; a public one
takes a fresh allowance of 5,000,000 for its call (`work.bounded`), and a public certificate function one sized by
its data (`work.bounded_by_size`), so that a caller who opens no budget is bounded all the same. A budget opened
while another is current is a part of it, so a check inside a check adds no allowance. The prover calls functions
of the checker as it searches, and catches their refusals: `work.unbounded()` marks its own calls, from
`checking.checker.check`, `checker.run`, `Book`, the command and the playground's driver, which spend nothing, so
that a long session does not weaken its proofs. A budget opened inside, as `check` opens one for each statement,
is real.

**What a statement may hold.** No polynomial may weigh more than 4,500,000, one for each term and one for each of
its factors, while it is made: a product or a sum counts its weight as each new term goes in, and is refused there.
What a statement keeps, the facts of its runs and the polynomials of its memos (`work._keeping`), may not weigh
more than that with the one being made. The most that an honest product holds is 414,324, in a `partials` of
`cosmos`.

**A cap for the whole file, when it is asked for.** `check(data, most_work=N)` and `check_file(path,
most_work=N)` give the whole file N units, which each statement and law spends from, and which pays 4 units for
each character that `check_file` reads; the check then stops at the first statement refused. There is no flag of
the command for it: a site that runs the checker passes it, and `totum --proofs` prints how many units the file
took, and how near the nearest statement came to its allowance. Without `most_work`, a gzip file may unpack to at
most 1,000 times its size, and 1 GiB: honest proof files compress at most 51 times.

**Refusals.** A refusal for work or for size is `work._TooMuchWork`, a `Refused`: nothing turns it into a value,
a skip or a fallback. So is ADR 128's cap on exact numbers, with its own words. A cap with a count of its own,
as ADR 125's products of derivatives in the start, says its own words first when the statement's budget runs out
inside it (`work._within`). The words:

- "the statement asks for more work than its size allows: 5,000,000 and 10,000 for each byte of it; write its
  proof in more, smaller steps", which a rule may say more of first, with `_within`, where it knows the cause;
- "the file asks for more work than this check allows (N)";
- "a formula would have more than 4,500,000 terms and factors"; "a proof keeps more than 4,500,000 terms and
  factors";
- "a compressed proof file unpacks to at most 1,000 times its size, and at most 1,073,741,824 bytes".

A print refused for work or size leaves no theorem beside the problem, as a refusal before printing does. Each
statement is printed once for its file, and each theorem that shows it gets its own lines. A file is told of its
first 100 problems word for word, and of how many more, as each names a theorem of up to 1,000 characters. A
statement nested deeper than 200 levels is refused by `check_file` with its theorem's name, in the words of
`check`, and the next is checked: the stream reads past it.

**The prover refuses first, in the checker's words.** `Book.add` and `Book.add_law` check each statement as they
write it, as the file will have it, through the checker's own session (`driver._Session`), which the driver goes
through a file with: read, the rule, the names, the constructions, and the words of each statement that a theorem
shows, under the budget that the checker will give it. A refusal while reading, of the names, the constructions or
the words, or for work or size anywhere, is `NotWritten`, and the statement is not written. What a rule refuses
otherwise is written, and the check of the file says so, as before. A statement that the library writes with
`Book.number` alone, as a motion or a root that it follows, the library checks at once with `check`, so it is not
checked twice, and keeps its own advice ("ask for more digits") with the checker's words. As the rule runs first,
a name over what only the rule binds (what each step of `repeats` has anew, the position of a sum over indices) is
refused before it is written, and the prover prints a shown `same_for_all` as the checker does. A witness that the
prover's own numbers allow, up to 2,000,000 bits, and ADR 128 refuses is refused too, and so is a statement nested
deeper than 200 levels.

**The margin gate.** The library partitions and the examples record what each statement spent as their proofs are
checked again (`work.recording`), with no second check, and fail if any comes within ten times of its allowance.
A denser honest proof must take more steps.

## What changes for files

No proof that the prover writes changes. The proof files of the 58 examples and of the 18 layers of `src/lib`
print the same bytes by `python -I -S certificates` of a2d22974 and of this change, and each is taken by both.

Files written by hand change where they ask for more work than their size allows, or hold too much: each file of
the table above is refused, some in other words than before, which refused them later or not at all. A true
statement, that r^20 u >= 0 given r^18 p u >= 0, with r the root of p, a sum of 12 squares, was taken after 30 s
and 786 MB (measured by the review), more than a site's worker holds: it is refused now, in words that say to
write it in more, smaller steps. Two tests of the stream now expect `check`'s words for a statement nested too deep,
and a test of a power of one term sees 2 to the 1,000,000 refused by its size.

The prover checks each statement of a theorem once more as it writes it: `totum --proofs` took 0.3% more CPU time
on `do_they_part`, 5% on `a_spring_goes_round` and 19% on `follow_an_orbit`, whose long orbit is checked again.
The charges cost the checker, in CPU time, the best of three runs, about 1% on the largest layers, `motion` and
`bulk`, 4 to 6% on `chemistry` and `quantum`, and a quarter on files of many small sums, `particles` and the example
`do_they_part`: about 2 µs for each small product or sum, for reckoning its charge.

## Printing

**What was left.** The words of a statement were made once for each path to an atom. An open claim about a ladder
of 24 roots, each the root of 1 and the squares of the two before it, 1,487 bytes, printed 2.4 million characters
in 1.7 s, as its first root is reached on 46,368 paths; with 30 roots it printed 43.6 million in 30 s and 512 MB,
and with 40 it ran past a minute. Printing spent nothing. A number went to `str` whatever its size, so one of more
than 4,300 digits, which the folds of names can compute, failed on the interpreter's limit, as "it cannot be read".
The folds of names did their arithmetic outside any budget, and a name's formula was read with `Fraction`, with no
cap on its powers: names A0 = 2 x and Ai = A(i-1)^64, 509 bytes, ran for a minute and took 1.8 GB.

**Each atom once in a print.** `in_words` makes one print (`words._Print`): the words of each atom are made once for
each set of names that may be used in them, and given again wherever the atom is reached, with its names marked
used as printing it again would. So the words, the names that they use, and what is spent of the names' own cap
are as before, and a print costs what it prints. A print keeps at most 16,000,000 characters of the words of its
atoms; past that, an atom is printed again where it is asked, and spent again. An unknown, a whole number, a box root
and pi print with no step of their own, and what an atom is of is asked only where it is printed. A formula of
59,410 terms prints in 0.5 s, where it took 1.7 s.

**Spent by its steps.** Each text is spent from the current budget before it is joined: 10 units for it and 10 for
each atom that it visits, and 10 for each line of the words. `in_words` called with no budget open takes an
allowance of its own (`work.bounded`). A character that a join copies takes about 0.02 ns, a five-thousandth of a
unit, so the caps below, asked of each text's length before it is joined, bound what a print copies and holds, and
no charge for each character is made. The folds and checks of names spend each operation on two numbers through
`work`, and the products that work out a name's formula are charged by the words of their numbers: a statement that
runs out of its budget there is told the words of the names' own cap first (ADR 124), and that cap on the work of
printing is a refusal for work. So the names above are refused at A4, as A3, of 262,145 bits, has spent 8.4 million
of the 9.3 million units that the statement may. The walks of the words look once at each rate, each name and each
atom. These charges add 3.1% to what the 76 proof files of the examples and the layers spend, and at most 282,994
units to one statement; the least margin of an honest statement, one of `cosmos` that spends 23.6 million of its
412.8 million units, is 17.5 times, against 17.6 without them.

**Caps.** No text of the words, and no statement's words in all, may have more than 16,000,000 characters, 10.5
times the most that an honest statement prints, 1,520,695, a `partials` of `cosmos`: a text is refused before it is
joined, a print once what it has made passes the cap, and the lines at the end. No number in the words may have
more than 14,284 bits in its top or its bottom, which hold at most 4,300 digits, as `str` writes them whatever the
interpreter's limit is by default; the largest number that the library prints has 75 digits and 246 bits. The words:

- "the words of this statement would be longer than 16,000,000 characters";
- "a number in the words would have more than 14,284 bits".

**A name's formula is read as every formula.** Its numbers go through `core._read_number`, with the words they had,
and the power of an atom in it is at most 1,000, as in every formula of a file (ADR 127) and as the prover writes
it. Names were kept without a cap on powers at first, as a power there is never multiplied out; one cap for every
formula is simpler, and matches the prover.

| File, written by hand | Size | 4b658945 | Now |
| --- | --- | --- | --- |
| an open claim about a ladder of 24 roots | 1.5 KB | taken, 1.7 s | taken, 0.00 s |
| the same with 30 roots | 1.8 KB | taken, 30 s, 512 MB | refused by its words, 0.01 s, 84 MB |
| the same with 40 roots | 2.3 KB | killed at 60 s | refused by its words, 0.01 s, 84 MB |
| names A0 = 2 x and Ai = A(i-1)^64, up to A6 | 509 B | killed at 60 s, 1.8 GB | refused at A4, 0.00 s, 35 MB |

What changes for files: the ladder of 30 roots, and a file with a number of 4,300 digits and 14,285 bits or more in
its words, from about 8.1 × 10^4299, which a file may write, are refused, and the prover refuses to write the
second; a name's number with an exponent, a point, `_`, a space or `+` is refused, as every number of a file is;
a name with a power above 1,000 is refused, and a test that wrote x**(10**9) in a name to show that a power is one
factor writes x**1000 now; a name used only in what a wave integral is of, which its words never print, gets no
line. The 76 proof files of the examples and the layers print the same bytes.

Decided against: a print shared by the statements of a file, as what a statement spends depends on it alone;
keeping the words of whole formulas, as looking a formula up costs about as much as printing it; refusing a print
for what it keeps, as atoms nested 4,096 deep keep about 42 million characters of words that print in 20,000; a
unit for each character copied, which would charge the largest honest words 1.5 million units for 0.03 ms of
copying, and bound nothing that the caps do not.

## Decided against

- **A fixed cap for each statement.** Honest statements take from microseconds to 7 s, so a cap ten times above
  them would let a 2 KB file hold the checker for a minute. Work for each byte is what honest proofs keep small.
- **No budget, no charge.** A caller that forgot to open one, or a new rule, would be unbounded, and nothing would
  notice. A public call takes an allowance of its own instead, and only the prover's marked calls spend nothing.
- **A budget for the laws part.** It would be known too late for the prover, as above.
- **Telling a refusal for size by its words.** The prover tells it by its type.
- **Asking how deep a statement nests before measuring it.** Measuring it makes no call for a level, and the
  reader asks the depth first anyway: asking twice took a second on the largest layer.

## What is not done

- **The charges of other modules.** This change charges the arithmetic of polynomials and reading. The passes and
  visits of `formulas`, the exact numbers of `intervals`, `witnesses` and `tubes`, the runs and walks of `steps`,
  `follows` and `atoms`, and keys come in parts of their own; until then their work is bounded by the caps of ADR
  127 and ADR 128 and by the polynomials they make. Printing is the section above.
- **A law's budget, and the prover's check of a law as it is written**, which need the check of one law alone.
- **Pyodide** was not measured: none is installed here.
