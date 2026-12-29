"""Derivatives of order K of numbers of definitions that hold fields or others' numbers (ADR 151).

`turn` gathers a push F over one turn of a free oscillator, and `drift` gathers the time `top.s`
for one unit of its clock. Fix one F of the declaration, and each is a definition of ADR 119: its
rates, `until` and start are C^K when each derivative F^(i) of a field there has |i| + K at most
the field's declared order, and each number of another definition there is of one of order K at
least. Then its numbers are C^K wherever they have a value, and its tangents' numbers C^(K - 1).
Each count is asked of each atom as it is written, at its boundary: taken at the exact count,
refused one below, by the prover through the checker's own `_check_definition`, and by the second
checker in a file changed by hand. A bound on partial derivatives of such a number is of order K
at most, and of a tangent's number of order K - 1 at most.

Most bounds of higher orders here are files written by hand, or the prover's file of order 1
changed to each count, checked by the second checker alone, as they were written before the
prover wrote such a bound. It writes a stated one of every order now, with no example (ADR 152,
153): `test_stated_orders_of_defined_numbers.py` holds those programs.
"""

import copy
from dataclasses import replace
from fractions import Fraction
from typing import Any

import pytest
from conftest import add_normalized_construction
from test_bounded_partials import _bounded_under_a_choice
from test_definitions_inside_rates import TANGENTS
from test_definitions_inside_rates import TOP as UP
from test_fields_inside_a_definition import (
    IMPULSE_ATOMS,
    IN_THE_RATES,
    ONLY,
    SAME_FIELD,
    numbers_statement,
)
from test_fields_inside_a_definition import file_of as two_statements
from test_jets_of_defined_numbers import (
    Data,
    named,
    problem,
    resting_words,
    statement_of,
    written,
)

from totum import certificates
from totum.certificates import bounded_partials, report
from totum.certificates.atoms import Atom, Follow
from totum.certificates.core import Polynomial, Refused
from totum.certificates.follows import _ask_smooth, _check_definitions
from totum.certificates.placed import Placed
from totum.certificates.polynomials import _atom, _number
from totum.certificates.statement_reader import _read_statement
from totum.certificates.statements import Definition
from totum.certificates.steps import Run
from totum.certificates.work import _Budget, _opened

# The programs are proved once, in one process, for all the tests that change what they wrote.
pytestmark = pytest.mark.xdist_group("orders_of_nested_and_field_definitions")

NO_UNIT = [0, 0, 0, 0, 0, 0, 0]


def term(value: int, *factors: tuple[int, int]) -> list[Any]:
    return [str(value), [list(one) for one in sorted(factors)]]


def field_past(order: int, name: str, needed: int) -> str:
    return (
        f"in a motion that defines numbers through order {order}, field {name} is needed through "
        f"order {needed} here: declare it so"
    )


def inner_past(order: int, name: str) -> str:
    return (
        f"a motion that defines numbers through order {order} holds numbers of motions of order "
        f"{order} or more: declare {name} with order={order}"
    )


def base_past(most: int, motion: str) -> str:
    return (
        f"a bound on partial derivatives of order {most} of a number of motion {motion} needs a "
        f"motion of order {most}: declare it so"
    )


def tangent_past(most: int, name: str, order: int) -> str:
    return (
        f"a bound on partial derivatives of order {most} of {name}, a derivative of a motion of "
        f"order {order} in an argument, needs a motion of order {most + 1}: declare it so"
    )


ORDER = (
    "in a motion that defines numbers, a field needs one order more than its derivatives there: "
    "declare it so"
)
COORDINATE = (
    "a field's coordinate is no unknown or argument of a motion that defines numbers: name it apart"
)
IN_ITS_RATES = "a number of another motion in where a definition ends is in its rates too"
BY_VALUE = (
    "a definition holds a number of another by its value, of that motion itself, so far: a "
    "derivative, or the value of a derivative of its motion, needs a definition of order 2"
)
HIGHER_HELD = (
    "a definition holds no derivative of order 2 or more of a number of another motion, so far"
)
HELD = (
    "a bound on partial derivatives is of a number of a motion that holds no number of another "
    "motion and no field, so far"
)


def turn(
    field: int,
    order: int | None,
    rate: str = "F(x)",
    *,
    start: str = "x1",
    along: bool = False,
    end: str = "at_time=2 * pi_angle",
    extra: str = "",
) -> str:
    """A free oscillator that gathers `rate` over one turn, from (x1, u1), with F of order `field`
    and the definition of order `order` (None leaves it out)."""
    declared = f" order={order}," if order is not None else ""
    tangents = "\n    along=[(x1, [(x, dx), (u, du), (m, dm)])]," if along else ""
    return f"""
x, u, m, s = unknown("x"), unknown("u"), unknown("m"), unknown("s")
x1, u1, q = unknown("x1"), unknown("u1"), unknown("q")
dx, du, dm = unknown("dx"), unknown("du"), unknown("dm")
a, b = unknown("a"), unknown("b")
F = field("F", "1", of=[q], order={field})
{extra}
turn = follow(
    "turn", [(x, u), (u, -x), (m, {rate}), (s, 1)], of=[x1, u1],
    start=[(x, {start}), (u, u1), (m, 0), (s, 0)], clock=s, {end},{declared}{tangents}
)
{ONLY}"""


def nested(top: int | None, drift: int | None, *, along: bool = False) -> str:
    """`top` and `drift` of ADR 145's tests, of these orders (None leaves one out): with `along`,
    with their derivatives, and the goal that holds drift's first derivative in w1."""
    if along:
        program = UP + TANGENTS
        changes = [
            ("until=-v >= 0, along=", "until=-v >= 0,{top} along="),
            ("clock=c, at_time=1,\n    along=[(w1", "clock=c, at_time=1,{drift}\n    along=[(w1"),
        ]
    else:
        from test_definitions_inside_rates import DRIFT, GOAL

        program = UP + DRIFT + GOAL
        changes = [
            ("until=-v >= 0,\n)", "until=-v >= 0,{top}\n)"),
            ("clock=c, at_time=1,\n)", "clock=c, at_time=1,{drift}\n)"),
        ]
    orders = {
        "top": f" order={top}," if top is not None else "",
        "drift": f" order={drift}," if drift is not None else "",
    }
    for old, new in changes:
        assert old in program
        program = program.replace(old, new.format(**orders), 1)
    return program


@pytest.fixture(scope="module")
def drifting() -> Data:
    return written(nested(3, 3))


@pytest.fixture(scope="module")
def tangents() -> Data:
    return written(nested(3, 3, along=True))


@pytest.fixture(scope="module")
def turning() -> Data:
    return written(turn(3, 3, along=True))


def checked_lines(data: Data, name: str) -> list[str]:
    return resting_words(data, name)


def refusal(data: Data) -> str:
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    return problems[0].split(": ", 1)[1]


# --- A field in a definition of order K: |i| + K at most its order (rows 1 and 2). ---


def test_a_definition_of_order_four_takes_a_field_of_order_four() -> None:
    """The sharp case: m at the end is F gathered over a turn, C^r and no more for some F. Taken
    at r = K, with W5-K's words of the order; refused at r = K - 1 (A1)."""
    lines = resting_words(written(turn(4, 4)), "a_number")
    [numbers] = [line for line in lines if line.startswith("turn.x, turn.u")]
    assert numbers.endswith(
        "; turn.x, turn.u, turn.m, turn.s have derivatives in their arguments through order 4 "
        "wherever they have a value"
    )
    assert problem(turn(3, 4)) == field_past(4, "F", 4)


@pytest.mark.parametrize(
    ("rate", "index"),
    [("partial(F(x), x)", 1), ("partial(partial(F(x), x), x)", 2)],
    ids=["first", "second"],
)
def test_a_derivative_of_a_field_needs_its_index_and_the_order_more(rate: str, index: int) -> None:
    """A derivative F^(i) in a rate needs |i| + K: of index 2 in a definition of order 2, F of
    order 4."""
    assert not problem_or_none(turn(index + 2, 2, rate))
    assert problem(turn(index + 1, 2, rate)) == field_past(2, "F", index + 2)


def problem_or_none(program: str) -> str | None:
    from test_jets_of_defined_numbers import ran

    result = ran(program)
    return result.problems[0].message if result.problems else None


@pytest.mark.parametrize(
    "rate",
    [
        "sin(F(x))",
        "exp(F(x))",
        "1 / (1 + F(x)**2)",
        "(1 + F(x)**2) / sqrt(1 + F(x)**2)",
        "atan(F(x)) + 1 / (1 + F(x)**2)",
    ],
    ids=["wave", "e", "one-over", "root", "atan"],
)
def test_a_field_at_any_depth_is_asked_its_order(rate: str) -> None:
    """Each atom as written, at any depth, and not a formula made simpler (A4)."""
    assert not problem_or_none(turn(3, 3, rate))
    assert problem(turn(2, 3, rate)) == field_past(3, "F", 3)


def test_a_field_in_the_argument_of_another_is_asked_its_order() -> None:
    """F(G(x)): each field is asked on its own, by name (A4)."""

    def program(f: int, g: int) -> str:
        return turn(f, 3, "F(G(x))", extra=f'G = field("G", "1", of=[q], order={g})')

    assert not problem_or_none(program(3, 3))
    assert problem(program(3, 2)) == field_past(3, "G", 3)
    assert problem(program(2, 3)) == field_past(3, "F", 3)


def test_a_field_only_in_until_is_asked_its_order() -> None:
    """The moment at which the motion ends needs `until` C^K (A2)."""

    def program(field: int) -> str:
        return turn(field, 2, "0", end="until=F(x) + s - 1 >= 0")

    assert not problem_or_none(program(2))
    assert problem(program(1)) == field_past(2, "F", 2)


def test_a_field_in_the_start_is_asked_its_order_at_each_order() -> None:
    """A start x = G(x1) that no walk differentiates without tangents (A3), and the trio of review
    F9: at K = 1 with tangents r = 1 is refused (ADR 146), at K = 2 r = 2 is taken; at K = 2 r = 1
    is refused, by ADR 146's rule of the tangent's start with tangents, and by the base rule
    without."""

    def program(g: int, order: int | None, *, along: bool) -> str:
        return turn(
            2,
            order,
            "0",
            start="G(x1)",
            along=along,
            extra=f'G = field("G", "1", of=[q], order={g})',
        )

    assert problem(program(1, None, along=True)) == ORDER
    assert not problem_or_none(program(2, 2, along=True))
    assert problem(program(1, 2, along=True)) == ORDER
    assert not problem_or_none(program(2, 2, along=False))
    assert problem(program(1, 2, along=False)) == field_past(2, "G", 2)


def test_the_second_checker_asks_the_order_of_a_field_in_a_file(turning: Data) -> None:
    """A1 in a file: the definition's order raised to 4 over F of order 3."""
    data = copy.deepcopy(turning)
    statement_of(data, "a_number")["follows"][0]["order"] = 4
    assert refusal(data) == field_past(4, "F", 4)


def with_a_cancelling_term(statement: Data, at: str, where: str, index: int = 2) -> None:
    """A jet F^(index) at `at`, times sin(at)^2 + cos(at)^2 - 1, put in the rate (or start) of dm
    (or dx): zero wherever it has a value, so `_check_tangents` takes it, and an atom as written."""
    atoms = statement["atoms"]
    point = named(statement, at)
    [jet] = [one for one in atoms if "jet" in one and one["jet"]["index"] == [0]]
    higher = copy.deepcopy(jet)
    higher["jet"]["index"] = [index]
    higher["jet"]["arguments"][0][1] = [term(1, (point, 1))]
    n = len(atoms)
    atoms += [higher, {"sin": [term(1, (point, 1))]}, {"cos": [term(1, (point, 1))]}]
    cancelling = [term(1, (n, 1), (n + 1, 2)), term(1, (n, 1), (n + 2, 2)), term(-1, (n, 1))]
    d = statement["follows"][0]
    tangent = d["unknowns"].index(named(statement, "dm" if where == "rates" else "dx"))
    d[where][tangent] = d[where][tangent] + cancelling
    statement.pop("construction", None)


def orders_of_f(statement: Data, order: int) -> None:
    for one in statement["atoms"]:
        if "jet" in one and one["jet"]["name"] == "F":
            one["jet"]["order"] = order


@pytest.mark.parametrize(("at", "where"), [("x", "rates"), ("x1", "start")])
def test_a_tangent_holds_a_field_of_one_order_less(turning: Data, at: str, where: str) -> None:
    """A tangent's rate or start with F'' (A5): it needs |i| + K - 1, one order less than the base.
    Defence only: the tangents are pinned to the variational ones, and the base numbers do not
    depend on them (review F12). F of order 3 in a definition of order 3: refused; of order 4:
    taken."""
    data = copy.deepcopy(turning)
    statement = statement_of(data, "a_number")
    with_a_cancelling_term(statement, at, where)
    add_normalized_construction(data)
    assert refusal(data) == field_past(3, "F", 4)
    orders_of_f(statement, 4)
    assert certificates.check(data).problems == []


def test_a_field_only_in_a_tangent_rate_is_at_no_coordinate_of_the_definition(
    turning: Data,
) -> None:
    """A jet only in a tangent's rate is asked `_COORDINATE` too (review F11)."""
    data = copy.deepcopy(turning)
    statement = statement_of(data, "a_number")
    orders_of_f(statement, 4)
    with_a_cancelling_term(statement, "x", "rates")
    added = next(one for one in statement["atoms"] if "jet" in one and one["jet"]["index"] == [2])
    added["jet"]["name"] = "H"
    added["jet"]["coordinates"] = [[named(statement, "x"), NO_UNIT]]
    added["jet"]["index"] = [0]
    add_normalized_construction(data)
    assert refusal(data) == COORDINATE


# --- A number of another definition: of one of order K at least (rows 1 and 3). ---


@pytest.mark.parametrize(("top", "drift"), [(3, 3), (5, 3)], ids=["equal", "higher"])
def test_a_definition_of_order_k_holds_numbers_of_order_k_or_more(top: int, drift: int) -> None:
    """With `(z, top.s(p, w))`, p and w still, z at the end is top.s itself: C^(K_top)."""
    lines = resting_words(written(nested(top, drift)), "the_gathered_time")
    [numbers] = [line for line in lines if line.startswith("drift.p")]
    assert numbers.endswith(
        f"; drift.p, drift.w, drift.z, drift.c have derivatives in their arguments through order "
        f"{drift} wherever they have a value"
    )


@pytest.mark.parametrize("top", [2, None], ids=["lower", "none"])
def test_a_definition_holds_no_number_of_a_lower_order(top: int | None) -> None:
    """A6, by the prover through the checker."""
    assert problem(nested(top, 3)) == inner_past(3, "top")


@pytest.mark.parametrize("order", [2, None], ids=["lower", "none"])
def test_the_second_checker_reads_the_inner_order_from_its_definition(
    drifting: Data, order: int | None
) -> None:
    """A6 and A9 in a file: the inner's order is its definition's, as written there."""
    data = copy.deepcopy(drifting)
    top = statement_of(data, "the_gathered_time")["follows"][0]
    if order is None:
        del top["order"]
    else:
        top["order"] = order
    assert refusal(data) == inner_past(3, "top")


def test_a_number_carries_no_order_of_its_own(drifting: Data) -> None:
    """A9: the file names no order at a number, which is read as its definition's. A fifth part
    is the place of a least or greatest over a window (ADR 148), which has no unknown: so a number
    with an unknown and one is refused in a number's words that say so (review N1), and with a
    sixth in a number's."""
    data = copy.deepcopy(drifting)
    statement = statement_of(data, "the_gathered_time")
    number = next(one for one in statement["atoms"] if "follow" in one)
    number["follow"].append(5)
    assert refusal(data) == (
        "a number that a motion defines names its motion, its unknown, its arguments, and the "
        "argument of its derivative, a list of counts, or null: a fifth part is only the place of "
        "a least or greatest over a window, which has no unknown"
    )
    number["follow"].append(5)
    assert refusal(data) == (
        "a number that a motion defines names its motion, its unknown, its arguments, and the "
        "argument of its derivative, a list of counts, or null"
    )


def test_an_inner_number_only_where_a_definition_ends_is_refused_at_any_order() -> None:
    """A7: ADR 145's rule asks it first."""
    program = (
        nested(3, 3)
        .replace("(z, top.end(s)(p, w))", "(z, 0)")
        .replace("at_time=1, order=3,", "until=c - top.end(s)(p, w) >= 0, order=3,")
    )
    assert "until=c - top" in program
    assert problem(program) == IN_ITS_RATES


CHAIN = """
q, r, e, k, q1, r1 = (unknown(n) for n in ("q", "r", "e", "k", "q1", "r1"))
again = follow(
    "again", [(q, 0), (r, 0), (e, drift.end(z)(q, r) + top.end(y)(r, q)), (k, 1)], of=[q1, r1],
    start=[(q, q1), (r, r1), (e, 0), (k, 0)], clock=k, at_time=1,{order}
)


@theorem
def three():
    with stated("the third gathers the second"):
        return goes(
            [(a, 0), (b, 0)], [b > 0],
            [ending("it is", says(always=[again.end(e)(a, b) ** 2 >= 0]))],
            example=[a == 1, b == 1],
        )
"""


def chain(top: int | None, drift: int | None, again: int | None) -> str:
    return nested(top, drift).split("@theorem\ndef the_gathered_time")[0] + CHAIN.format(
        order=f" order={again}," if again is not None else ""
    )


@pytest.mark.parametrize(
    ("orders", "words"),
    [
        ((3, 3, 3), None),
        ((3, 3, None), None),
        ((None, 3, 3), inner_past(3, "top")),
        ((3, 2, 3), inner_past(3, "drift")),
    ],
    ids=["3-3-3", "3-3-1", "1-3-3", "3-2-3"],
)
def test_each_definition_of_a_chain_asks_its_own_inner_numbers(
    orders: tuple[int | None, int | None, int | None], words: str | None
) -> None:
    """A8: by induction on the list, each definition asks the numbers it holds, and an outer of
    order 1 holds numbers of any order (ADR 145)."""
    assert problem_or_none(chain(*orders)) == words


def test_an_inner_derivative_or_tangent_by_value_is_refused_at_any_order(tangents: Data) -> None:
    """A20: `_BY_VALUE` and `_HIGHER_HELD`, unchanged."""
    statement_name = "it_grows_with_the_speed"

    def held(by: Any) -> str:
        data = copy.deepcopy(tangents)
        statement = statement_of(data, statement_name)
        rate = statement["follows"][1]["rates"][2]
        [[_, [[inner, _]]]] = rate
        statement["atoms"][inner]["follow"][3] = by
        return refusal(data)

    assert held(1) == BY_VALUE
    assert held([1, 1]) == HIGHER_HELD


def test_a_kind_not_proven_smooth_is_refused_beside_a_held_number() -> None:
    """A23: the walk lets a held number and a field through, to their own rules, and refuses any
    other kind that is not of `_OF_EVERY_ORDER` (review F5)."""
    x, s, a, p = (Atom("unknown", one) for one in ("x", "s", "a", "p"))
    inner = Atom(
        "follow", "top.s", members=(_atom(3),), follow=Follow(0, 0, None, key=("k",), order=3)
    )
    floor = Atom("floor", of=_atom(0))
    with_floor: Polynomial = {((4, 1),): Fraction(1), ((5, 1),): Fraction(1)}
    d = Definition("m", (0, 1), (2,), (with_floor, _number(1)), ({}, {}), 1, _atom(1), order=3)
    atoms = [x, s, a, p, inner, floor]
    held = replace(d, rates=(_atom(4), _number(1)))
    with _opened(_Budget(10**6, "too much")):
        _ask_smooth(atoms, held, frozenset({4}))
        with pytest.raises(Refused) as refused:
            _ask_smooth(atoms, d, frozenset({4}))
        assert str(refused.value) == (
            "a motion of order 2 or more is made of atoms that are smooth wherever they have a "
            "value, and one of the kind floor is not proven so, so far"
        )
        # A number that the definition does not hold is not let through for being a number.
        with pytest.raises(Refused) as refused:
            _ask_smooth(atoms, held, frozenset())
    assert str(refused.value) == (
        "a motion of order 2 or more is made of atoms that are smooth wherever they have a "
        "value, and one of the kind follow is not proven so, so far"
    )


def test_the_order_rules_are_asked_of_a_claim_that_shares_its_definitions(drifting: Data) -> None:
    """A17: a claim under one choice after the first reads its definitions with `keyed`, and is
    still asked rows 1 to 3 of each."""
    data = copy.deepcopy(drifting)
    statement = statement_of(data, "the_gathered_time")
    statement["follows"][0]["order"] = 2
    with _opened(_Budget(10**9, "too much")):
        with pytest.raises(Refused) as refused:
            _read_statement(statement)
        assert str(refused.value) == inner_past(3, "top")
        statement["follows"][0]["order"] = 3
        s = _read_statement(statement)
        _check_definitions(s, keyed=True)
        s.follows[1] = replace(s.follows[1], order=4)
        with pytest.raises(Refused) as refused:
            _check_definitions(s, keyed=True)
    assert str(refused.value) == inner_past(4, "top")


def test_two_definitions_alike_but_for_the_inner_order_are_two(drifting: Data) -> None:
    """A19: an outer's key holds each inner's whole key, with its order."""

    def keys(order: int) -> list[Any]:
        data = copy.deepcopy(drifting)
        statement = statement_of(data, "the_gathered_time")
        statement["follows"][0]["order"] = order
        with _opened(_Budget(10**9, "too much")):
            s = _read_statement(statement)
        return [one.follow.key for one in s.atoms if one.follow and one.follow.definition == 1]

    assert keys(3) != keys(4)
    assert all(("order", 3) in key for key in keys(3))


# --- The words of a definition with tangents (row 7, review F1). ---

TOP_ORDERS = (
    "; top.y, top.v, top.s have derivatives in their arguments through order 3 wherever they "
    "have a value"
)
DRIFT_ORDERS = (
    "; drift.p, drift.w, drift.z, drift.c have derivatives in their arguments through order 3 "
    "wherever they have a value, and drift.dp, drift.dw, drift.dz through order 2"
)


def test_the_tangents_numbers_are_said_one_order_short(tangents: Data) -> None:
    """A14: a tangent's number is C^(K - 1), and the line says so of a definition that holds a
    field or another's numbers; a plain one keeps W5-K's words."""
    lines = resting_words(tangents, "it_grows_with_the_speed")
    [top] = [line for line in lines if line.startswith("top.y, top.v, top.s, top.dy")]
    [drift] = [line for line in lines if line.startswith("drift.p, drift.w")]
    assert top.endswith(TOP_ORDERS)
    assert drift.endswith(DRIFT_ORDERS)


def test_a_field_holding_definition_with_tangents_says_both_orders(turning: Data) -> None:
    lines = resting_words(turning, "a_number")
    [numbers] = [line for line in lines if line.startswith("turn.x, turn.u")]
    assert numbers.endswith(
        "; turn.x, turn.u, turn.m, turn.s have derivatives in their arguments through order 3 "
        "wherever they have a value, and turn.dx, turn.du, turn.dm through order 2"
    )


# --- A bound on partial derivatives of such a number (row 5, A12, A13, A18). ---


def drift_statement(tangents: Data, unknown: str) -> tuple[Data, int, int, int]:
    """The definitions of `tangents` in a statement of numbers, and the number of drift's unknown
    at (a, b)."""
    told = statement_of(tangents, "it_grows_with_the_speed")
    statement: Data = {
        "rule": "numbers",
        "open": "a bound of the gathered time",
        "given": [],
        "always": [],
        "start": [],
        "throughout": [],
        "goal": [],
        "witness": [],
        "follows": copy.deepcopy(told["follows"]),
        "atoms": copy.deepcopy(told["atoms"]),
    }
    atoms = statement["atoms"]
    number = next(n for n, one in enumerate(atoms) if "follow" in one and one["follow"][0] == 1)
    atoms[number]["follow"][1] = statement["follows"][1]["unknowns"].index(
        named(statement, unknown)
    )
    atoms[number]["follow"][3] = None
    return statement, number, named(statement, "a"), named(statement, "b")


def bound_files(
    statement: Data, number: int, a: int, b: int, most: int, *, of: int = 1
) -> list[Data]:
    """The bound of order `most` of the number, in b (or in a, with `of=0`): alone, under
    same_for_all, and as both claims of two under one choice."""
    files = _bounded_under_a_choice(statement, number, a, b)
    for data in files:
        for one in data["statements"][0]["atoms"]:
            if "partials" in one:
                one["partials"]["orders"] = [0, most]
                one["partials"]["of"] = [of]
    return files


def answers(files: list[Data]) -> list[list[str]]:
    return [[one.split(": ", 1)[1] for one in certificates.check(data).problems] for data in files]


def last_lines(files: list[Data]) -> set[str]:
    found = set()
    for data in files:
        checked = certificates.check(data)
        assert checked.problems == []
        [(_, [lines], _)] = checked.resting
        found.add(lines[-1])
    return found


def test_a_bound_of_order_k_of_a_nested_number_is_taken(tangents: Data) -> None:
    """The bound of section 3 of the design, b = K_d = 3, of drift.z: alone, under same_for_all
    with one claim and with two (A18: the statement around takes it, the one inside asks it)."""
    files = bound_files(*drift_statement(tangents, "z"), 3)
    assert last_lines(files) == {
        "so: drift.z(a, b) and each of its partial derivatives in b through order 3 has a value, "
        "not above H and not below -H"
    }


def test_a_bound_past_the_order_of_a_nested_number_is_refused(tangents: Data) -> None:
    """A12 and A18: b = K_d + 1, refused by the statement inside in each file."""
    files = bound_files(*drift_statement(tangents, "z"), 4)
    assert answers(files) == [[base_past(4, "drift")]] * 3


def test_a_bound_of_a_tangents_number_is_of_one_order_less(tangents: Data) -> None:
    """A13 (review F1): drift.dz is C^(K - 1). Taken at b = K_d - 1, refused at b = K_d, in each
    file."""
    statement, number, a, b = drift_statement(tangents, "dz")
    assert {
        line.split(" and each")[0] for line in last_lines(bound_files(statement, number, a, b, 2))
    } == {"so: drift.dz(a, b)"}
    files = bound_files(statement, number, a, b, 3)
    assert answers(files) == [[tangent_past(3, "drift.dz", 3)]] * 3
    # Past the order of the motion too, its words name the order a tangent's number needs.
    assert (
        answers(bound_files(statement, number, a, b, 4)) == [[tangent_past(4, "drift.dz", 3)]] * 3
    )


def test_a_bound_of_a_tangents_number_of_order_one_needs_a_definition_of_order_two(
    tangents: Data,
) -> None:
    """At K_d = 2, b = 1 is taken and b = 2 refused; at K_d = 1, `_HELD` refuses it, as it did
    (review F8), in each file."""
    statement, number, a, b = drift_statement(tangents, "dz")
    statement["follows"][0]["order"] = 2
    statement["follows"][1]["order"] = 2
    assert len(last_lines(bound_files(statement, number, a, b, 1))) == 1
    assert (
        answers(bound_files(statement, number, a, b, 2)) == [[tangent_past(2, "drift.dz", 2)]] * 3
    )
    for one in statement["follows"]:
        del one["order"]
    assert answers(bound_files(statement, number, a, b, 1)) == [[HELD]] * 3


def turn_statement(data: Data, unknown: str = "m") -> tuple[Data, int, int, int]:
    """The definition of a `turn` program in a statement of numbers, and the number of its
    unknown at (a, b)."""
    told = statement_of(data, "a_number")
    statement: Data = {
        "rule": "numbers",
        "open": "a bound of the gathered push",
        **{part: [] for part in ("given", "always", "start", "throughout", "goal", "witness")},
        "follows": copy.deepcopy(told["follows"]),
        "atoms": copy.deepcopy(told["atoms"]),
    }
    number = next(n for n, one in enumerate(statement["atoms"]) if "follow" in one)
    place = statement["follows"][0]["unknowns"].index(named(statement, unknown))
    statement["atoms"][number]["follow"][1] = place
    return statement, number, named(statement, "a"), named(statement, "b")


def test_a_bound_of_order_two_of_a_field_holding_number() -> None:
    """The K_d = 2 template of a number of a definition that holds F of order 2."""
    statement, number, a, b = turn_statement(written(turn(2, 2)))
    assert last_lines(bound_files(statement, number, a, b, 2)) == {
        "so: turn.m(a, b) and each of its partial derivatives in b through order 2 has a value, "
        "not above H and not below -H"
    }
    assert answers(bound_files(statement, number, a, b, 3)) == [[base_past(3, "turn")]] * 3


@pytest.mark.parametrize("order", [2, 3])
def test_the_tangent_of_a_gathered_field_is_bounded_one_order_short(order: int) -> None:
    """The sharp case of review F1: `(m, F(x1))` along x1 with F of order K, so turn.m at the end
    is 2 pi F(x1), C^K, and turn.dm is 2 pi F'(x1), C^(K - 1) and no more. In x1, in each file:
    turn.dm is taken at b = K - 1 and refused at b = K, and turn.m taken at b = K and refused at
    b = K + 1."""
    data = written(turn(order, order, "F(x1)", along=True))

    def files(unknown: str, most: int) -> list[Data]:
        statement, number, a, b = turn_statement(data, unknown)
        return bound_files(statement, number, a, b, most, of=0)

    assert last_lines(files("dm", order - 1)) == {
        f"so: turn.dm(a, b) and each of its partial derivatives in a through order {order - 1} "
        "has a value, not above H and not below -H"
    }
    assert answers(files("dm", order)) == [[tangent_past(order, "turn.dm", order)]] * 3
    assert last_lines(files("m", order)) == {
        f"so: turn.m(a, b) and each of its partial derivatives in a through order {order} has a "
        "value, not above H and not below -H"
    }
    assert answers(files("m", order + 1)) == [[base_past(order + 1, "turn")]] * 3


# --- The prover asks a bound's template what the checker asks, in its words (A25). ---

BOUNDED = """
C = unknown("C")


@theorem(example=[a == 1, b == 1, C == 1])
def bounded():
    with stated("the gathered time and its slopes in the speed are at most C"):
        return show(partials_at_most({number}, of=[b], orders=(0, {most}), bound=C))
"""


@pytest.mark.parametrize(
    ("number", "most", "words"),
    [
        ("drift.end(dz)(a, b)", 3, tangent_past(3, "drift.dz", 3)),
        ("drift.end(dz)(a, b)", 4, tangent_past(4, "drift.dz", 3)),
        ("drift.end(z)(a, b)", 4, base_past(4, "drift")),
    ],
    ids=["tangent", "tangent past the motion", "base"],
)
def test_the_prover_refuses_a_bound_past_the_order(number: str, most: int, words: str) -> None:
    """A tangent's number past the motion's order too is refused in the words of the order that
    it needs, as the checker refuses it (`bounded_partials._ask_template`)."""
    program = nested(3, 3, along=True) + BOUNDED.format(number=number, most=most)
    assert problem(program) == words


def test_the_prover_takes_a_bound_within_the_order_to_its_example() -> None:
    """Within the order the template is taken, and the prover checks the example it is given: no
    theorem of `meets` can show the partials of a tangent's number there, which no step gives a
    value (review F2, ADR 153)."""
    program = nested(3, 3, along=True) + BOUNDED.format(number="drift.end(dz)(a, b)", most=2)
    assert problem(program) == (
        "theorem 'bounded' fails at its example: the example a = 1, b = 1, C = 1, as no theorem "
        "of `meets` shows it there"
    )


def test_the_prover_keeps_its_words_for_a_definition_of_order_one() -> None:
    program = nested(None, None, along=True) + BOUNDED.format(number="drift.end(z)(a, b)", most=1)
    assert problem(program) == HELD


# --- The prover's twins of the bound tests above, now that a stated claim of such a number needs
# no instance (ADR 152): the prover writes a bound of order 1, and the file it wrote is changed to
# each count at its boundary and checked by the second checker. It writes one of order 2 or more
# too (ADR 153), in `test_stated_orders_of_defined_numbers.py`. ---

STATED_BOUND = BOUNDED.replace("@theorem(example=[a == 1, b == 1, C == 1])", "@theorem")


def bounded_by_the_prover(program: str) -> tuple[Data, Data, Data]:
    """The file that the prover writes of `program`, its stated bound, and that bound's atom."""
    data = written(program)
    statement = statement_of(data, "bounded")
    [bound] = [one["partials"] for one in statement["atoms"] if "partials" in one]
    return data, statement, bound


def bounded_words(data: Data) -> str:
    return resting_words(data, "bounded")[-1]


def test_the_prover_writes_a_bound_of_order_one_of_a_nested_number() -> None:
    """Twin of the nested bound tests: drift of order 3 holds top's numbers. The prover's file
    of b = 1 is read with its words; changed to b = 3 it is taken, to b = 4 refused, and with
    the motions of order 1 refused by `_HELD`."""
    data, statement, bound = bounded_by_the_prover(
        nested(3, 3, along=True) + STATED_BOUND.format(number="drift.end(z)(a, b)", most=1)
    )
    assert bounded_words(data) == (
        "so: drift.z(a, b) and each of its partial derivatives in b through order 1 has a value, "
        "not above C and not below -C"
    )
    bound["orders"] = [0, 3]
    assert bounded_words(data).startswith(
        "so: drift.z(a, b) and each of its partial derivatives in b through order 3 has a value"
    )
    bound["orders"] = [0, 4]
    assert refusal(data) == base_past(4, "drift")
    bound["orders"] = [0, 1]
    for one in statement["follows"]:
        del one["order"]
    assert refusal(data) == HELD


def test_the_prover_writes_a_bound_of_order_one_of_a_gathered_field() -> None:
    """Twin of the sharp field case: turn of order 2 gathers F(x1), along x1. The prover's file
    of turn.m in a at b = 1 is read; changed to b = 2 it is taken and to b = 3 refused; with the
    number made turn.dm, b = 1 is taken and b = 2 refused, one order short."""
    data, statement, bound = bounded_by_the_prover(
        turn(2, 2, "F(x1)", along=True)
        + STATED_BOUND.format(number="turn.end(m)(a, b)", most=1).replace("of=[b]", "of=[a]")
    )
    assert bounded_words(data) == (
        "so: turn.m(a, b) and each of its partial derivatives in a through order 1 has a value, "
        "not above C and not below -C"
    )
    bound["orders"] = [0, 2]
    assert "through order 2" in bounded_words(data)
    bound["orders"] = [0, 3]
    assert refusal(data) == base_past(3, "turn")
    [number] = [one for one in statement["atoms"] if "follow" in one]
    number["follow"][1] = statement["follows"][0]["unknowns"].index(named(statement, "dm"))
    bound["orders"] = [0, 1]
    assert bounded_words(data).startswith("so: turn.dm(a, b) and each of its partial derivatives")
    bound["orders"] = [0, 2]
    assert refusal(data) == tangent_past(2, "turn.dm", 2)


def test_a_bound_at_every_point_holds_no_such_number() -> None:
    """A premise's bound is of a polynomial in its slots and jets of fields alone (ADR 147):
    `total` is worked out as the atom is read, so a template that holds a number of a motion of
    order 3, which a claim may bound, is refused at every point whatever the order."""
    _, statement, _ = bounded_by_the_prover(
        nested(3, 3, along=True) + STATED_BOUND.format(number="drift.end(z)(a, b)", most=1)
    )
    with _opened(_Budget(10**9, "too much")):
        s = _read_statement(statement)
        [bound] = [one.bound for one in s.atoms if one.bound is not None]
        assert not bound.total
        bounded_partials._ask_template(s.atoms, bound, at_every_point=False, follows=s.follows)
        with pytest.raises(Refused) as refused:
            bounded_partials._ask_template(s.atoms, bound, at_every_point=True, follows=s.follows)
    assert str(refused.value) == bounded_partials._AT_EVERY_POINT


@pytest.mark.parametrize("example", ["", "(example=[a == 1, b == 1, C == 1, eps == 1])"])
def test_a_stated_bound_of_such_a_number_under_a_premise_needs_an_example(example: str) -> None:
    """Under a premise at every point the prover asks its instance all the same (ADR 150, 152):
    with no example it has none. An example meets what is given, and the bound of the nested
    number, which no theorem of `meets` can serve, is not worked out there (ADR 153, part 2)."""
    premise = """
qq, eps = unknown("qq"), unknown("eps")
G = field("G", "1", of=[qq], order=1)
C = unknown("C")


@theorem{example}
def bounded():
    with given(eps > 0):
        with everywhere([G(qq)**2 <= eps**2], at=[qq], example=[(G, 0)]):
            with stated("the gathered time and its slopes in the speed are at most C"):
                return show(partials_at_most(drift.end(z)(a, b), of=[b], orders=(0, 1), bound=C))
"""
    program = nested(3, 3, along=True) + premise.format(example=example)
    if example:
        assert bounded_words(written(program)).startswith(
            "so: drift.z(a, b) and each of its partial derivatives in b through order 1"
        )
    else:
        assert problem(program) == (
            "unproved theorem 'bounded' speaks of unknowns but has no checked instance; give one "
            "with `@theorem(example=[x == 2, ...])`"
        )


# --- Where its statement is used: a held field stands for itself (A24, review F3). ---


def impulse_of_order_two(*claims: Any, follows: Any = None) -> Data:
    """`impulse` of ADR 146's tests, of order 2 over F of order 2, with the open claims that tie
    impulse.p(a) to F(a), and a bound of order 2 of impulse.p at a."""
    definition = {**IN_THE_RATES, "order": 2}
    atoms = [*copy.deepcopy(IMPULSE_ATOMS)]
    n = len(atoms)
    atoms += [
        {"name": "as"},
        {"follow": [0, 0, [[term(1, (n, 1))]], None]},
        {"name": "H"},
        {
            "partials": {
                "slots": [n],
                "of": [0],
                "orders": [0, 2],
                "formulas": [[term(1, (n + 1, 1))]],
                "at": [[term(1, (5, 1))]],
            }
        },
    ]
    return numbers_statement([definition], atoms, **dict(claims))


BOUND = [">=", [term(1, (12, 1)), term(-1, (13, 1))]]
TIED = [
    [">=", [term(1, (7, 1)), term(-1, (6, 1))]],
    [">=", [term(1, (6, 1)), term(-1, (7, 1))]],
]


def used_with(f_of_a: list[Any], total: list[Any]) -> Data:
    as_it_is: list[Any] = [None] * 14
    for n in (5, 6, 7, 12, 13):
        as_it_is[n] = [term(1, (n, 1))]
    first = copy.deepcopy(as_it_is)
    first[6] = f_of_a
    return impulse_of_order_two(
        ("always", [[">=", total], BOUND]),
        (
            "proofs",
            [
                [
                    ["use", 0, 0, first, [], []],
                    ["use", 0, 1, as_it_is, [], []],
                    ["sum", ">=", total, [["1", [0], []], ["1", [1], []]]],
                ],
                [["use", 0, 2, as_it_is, [], []]],
            ],
        ),
    )


def test_a_used_bound_of_a_field_holding_number_keeps_its_field() -> None:
    """A24: the open claims and the bound, used as they are, give `0 >= 0` and the bound; with F(a)
    put in as F(a) + 1 they would give `-1 >= 0`, refused by the general rule of `Placed`."""
    open_claim = impulse_of_order_two(("open", "true of every F"), ("always", [*TIED, BOUND]))
    taken = two_statements(open_claim, used_with([term(1, (6, 1))], []))
    checked = certificates.check(taken)
    assert checked.problems == []
    [lines] = [lines for name, [lines], _ in checked.resting if name == "used"]
    assert lines[-1] == (
        "so: 0 >= 0 and impulse.p(a) and each of its partial derivatives in a through order 2 has "
        "a value, not above H and not below -H"
    )
    shifted = two_statements(open_claim, used_with([term(1, (6, 1)), term(1)], [term(-1)]))
    assert certificates.check(shifted).problems == [SAME_FIELD]


@pytest.mark.parametrize("where", ["inner", "under one choice"])
def test_a_used_bound_keeps_its_field_where_the_definitions_are_inside(where: str) -> None:
    """A24 around same_for_all: `Placed` reads the definitions of the statement inside."""
    open_claim = impulse_of_order_two(("open", "true of every F"), ("always", [*TIED, BOUND]))
    data = two_statements(open_claim, used_with([term(1, (6, 1)), term(1)], [term(-1)]))
    with _opened(_Budget(10**9, "too much")):
        there, here = (_read_statement(one) for one in data["statements"])
        assert there.follows[0].order == 2
        around = replace(there, follows=[], held=frozenset())
        inside = {
            "inner": replace(around, inner=there),
            "under one choice": replace(around, under_one_choice=[replace(there, inner=there)]),
        }[where]
        run = Run(here.atoms, [inside])
        run.definitions = here.follows
        run.exist |= set(range(len(here.atoms)))
        first = data["statements"][1]["proofs"][0][0][3]
        with pytest.raises(Refused) as refused:
            Placed(run, inside, [*first[:7], *([None] * 7)])
    assert str(refused.value) == "a field in a motion may stand only for the same field"


# --- Work (ADR 129): nothing new without the feature, and nothing that depends on K. ---


@pytest.mark.parametrize(
    ("program", "units"),
    [
        ("drift", [1169, 11364]),
        ("tangents", [1169, 19419]),
        ("only", [8963]),
    ],
)
def test_a_definition_of_order_one_spends_as_before(program: str, units: list[int]) -> None:
    """The units of ADR 145's and 146's programs, as on the base (feat/wave-5 341aef0e2)."""
    text = {
        "drift": nested(None, None),
        "tangents": nested(None, None, along=True),
        "only": turn(2, None),
    }[program]
    assert [one.units for one in report(written(text))] == units


def test_the_work_of_a_definition_does_not_depend_on_its_order(tangents: Data) -> None:
    def of_order(order: int) -> list[int]:
        data = copy.deepcopy(tangents)
        for one in statement_of(data, "it_grows_with_the_speed")["follows"]:
            one["order"] = order
        return [one.units for one in report(data)]

    assert of_order(12) == of_order(3)


# --- What stays as it was at any order (A15, A16, A21, A22). ---


def partial_of(tangents: Data, alpha: int) -> Data:
    """An open bound of order 2 in b of drift.z, used as it is, and then `partial` of order `alpha`
    in b: the replay goes through the number by `_follow_steps`. The first derivative of the number
    in b is an atom at the slots and at (a, b), as the replay asks."""
    statement, number, a, b = drift_statement(tangents, "z")
    [open_claim, _, _] = bound_files(statement, number, a, b, 2)
    shown = open_claim["statements"][0]
    atoms = shown["atoms"]
    bound = next(n for n, one in enumerate(atoms) if "partials" in one)
    jet = copy.deepcopy(atoms[bound - 2 if "follow" in atoms[bound - 2] else bound - 1])
    jet["follow"][3] = 1
    at_members = copy.deepcopy(atoms[number])
    at_members["follow"][3] = 1
    atoms += [jet, at_members]
    using = copy.deepcopy(shown)
    using.pop("open")
    h = named(using, "H")
    mapping: list[Any] = [None] * len(atoms)
    for n in (a, b, h, bound):
        mapping[n] = [term(1, (n, 1))]
    using["proofs"] = [[["use", 0, 0, mapping, [], []], ["partial", 0, 0, [alpha]]]]
    using["always"] = [[">=", [term(1, (h, 1))]]]
    using.pop("construction", None)
    return add_normalized_construction(
        {
            "format": 2,
            "theorems": [
                {"name": "below_h", "file": "", "shows": [0]},
                {"name": "used", "file": "", "shows": [1]},
            ],
            "statements": [shown, using],
        }
    )


@pytest.mark.parametrize(
    ("alpha", "words"),
    [
        (
            1,
            "a partial derivative of a bound is made of what may have no value at its members: "
            "show first that each atom of the formula there, and each one over a root or a log, e "
            "to a power and derivative of a number that a motion defines in its partial, has one",
        ),
        (
            2,
            "the change of a derivative of a number that a motion defines is a derivative of one "
            "order more, which no step gives a value yet, so far",
        ),
    ],
    ids=["first", "second"],
)
def test_no_partial_goes_through_such_a_number(tangents: Data, alpha: int, words: str) -> None:
    """A16: of order 1 the jet has no value, which no step gives such a number; A15: of order 2
    the replay is refused by the chain rule, at any order of the definition (W5-K)."""
    problems = certificates.check(partial_of(tangents, alpha)).problems
    assert [one.split(": ", 1)[1] for one in problems] == [words]


def test_ends_of_such_a_definition_is_refused_at_any_order() -> None:
    """A21: `_NO_ENDS_NESTED`, of a definition of order 3 that holds one of order 3."""
    from test_definitions_inside_rates import SUMS_ALONG, the_ends_step

    data = written(SUMS_ALONG)
    statement = statement_of(data, "the_time_in_the_air_adds_up")
    for one in statement["follows"]:
        one["order"] = 3
    assert certificates.check(data).problems == []
    the_ends_step(statement)[1] = 1
    assert refusal(data) == (
        "a definition whose rates hold another's numbers has no `ends` yet: its `goes` would be "
        "a lasts_for with such a rate, which takes none"
    )


def test_a_field_in_the_time_is_refused_at_any_order() -> None:
    """A22: ADR 146 rule 1, in the words of order 1."""
    words = problem(turn(2, None, end="at_time=2 * pi_angle + F(x1)"))
    assert problem(turn(3, 3, end="at_time=2 * pi_angle + F(x1)")) == words
    assert "time" in words


def test_a_question_holds_no_such_definition_at_any_order() -> None:
    """A22: ADR 145 rule 10 and ADR 146 rule 6."""
    from test_definitions_inside_rates import NO_SIDE_NO as NESTED_NO
    from test_fields_inside_a_definition import NO_SIDE_NO, QUESTION

    assert problem(turn(3, 3).replace(ONLY, QUESTION)) == NO_SIDE_NO
    question = QUESTION.replace("turn.end(m)(a, b)", "drift.end(z)(a, b)").replace(
        "gathered push", "gathered time"
    )
    program = nested(3, 3).split("@theorem\ndef the_gathered_time")[0] + question
    assert problem(program) == NESTED_NO


def test_a_chosen_field_is_in_no_definition_at_any_order() -> None:
    """A22: ADR 146 rule 5."""
    from test_fields_inside_a_definition import CHOSEN, PINNING

    pinned = """

@theorem
def pinned():
    with stated("there is F with which zz never moves"):
        return same_for_all(
            [F], of=[],
            show=lambda: claimed_everywhere([F(q) ** 2 <= 1], at=[q], show=lambda: goes(
                [(a, 0), (b, 0), (zz, turn.end(s)(a, b))], [b > 0, zz == 0],
                [ending("e", says(always=[zz == 0]))], example=[a == 1, b == 1, zz == 0])),
        )
"""
    program = PINNING.replace("until=F(x) + s - 1 >= 0,", "until=F(x) + s - 1 >= 0, order=2,")
    assert "order=2" in program
    assert problem(program + pinned) == CHOSEN
