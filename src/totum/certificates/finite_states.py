"""Finite Boolean graphs and finite Markov chains: reachability, components, and flux bounds.

Checks `check_state_certificate` (a graph's reachable states and strongly connected components,
walked again), `check_markov_certificate` (finite Markov equations, or a finite-state projection
flux bound, with exact fractions), and the rule `finite_states`, a claim in one fixed graph with
its entire state space and transitions. Each sum and product of two fractions is charged to the
current budget before it is made (ADR 129), and the states that can reach a target are found by
one search back from the targets, over each step of the chain once.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Iterable, Mapping, Sequence
from fractions import Fraction
from graphlib import CycleError, TopologicalSorter

from .core import Json, Refused, _ask, _read_number
from .rational import _read_rationals, _total
from .statements import Statement
from .work import _multiply_numbers, bounded_by_size

_FiniteState = tuple[bool, ...]


@bounded_by_size
def check_state_certificate(data: object) -> bool:
    """Check a Boolean graph's reachable states and strongly connected components."""
    try:
        _check_state_graph(data)
    except Refused, CycleError:
        return False
    return True


@bounded_by_size
def check_markov_certificate(data: object) -> bool:
    """Check finite Markov equations or a finite-state projection flux bound exactly."""
    try:
        _check_markov_certificate(data)
    except Refused, CycleError, TypeError, ValueError, ZeroDivisionError:
        return False
    return True


def _check_markov_certificate(data: object) -> None:
    """Check a finite Markov solution or a finite-state projection flux bound."""
    if isinstance(data, dict) and data.get("kind") == "finite_state_projection":
        _check_finite_state_projection_certificate(data)
        return
    fields = {"kind", "transition", "targets", "values"}
    _ask(isinstance(data, dict) and set(data) == fields, "a Markov certificate has four fields")
    assert isinstance(data, dict)
    _ask(
        data["kind"] in ("absorption", "hitting_time", "stationary"),
        "the Markov claim has a known kind",
    )
    raw_rows = data["transition"]
    _ask(isinstance(raw_rows, list) and 1 <= len(raw_rows) <= 4096, "a chain has 1 to 4096 states")
    assert isinstance(raw_rows, list)
    rows: list[tuple[Fraction, ...]] = []
    for raw in raw_rows:
        values = _read_rationals(raw, "transition row")
        _ask(len(values) == len(raw_rows), "the transition matrix is square")
        _ask(all(value >= 0 for value in values), "transition probabilities are nonnegative")
        _ask(_total(values) == 1, "each transition row sums to one")
        rows.append(values)
    targets = data["targets"]
    _ask(isinstance(targets, list), "a Markov claim has a target list")
    assert isinstance(targets, list)
    _ask(
        (data["kind"] == "stationary" and not targets)
        or (data["kind"] != "stationary" and bool(targets)),
        "stationarity has no targets; other Markov claims have targets",
    )
    _ask(
        all(type(target) is int and 0 <= target < len(rows) for target in targets)
        and len(set(targets)) == len(targets),
        "targets are distinct valid state indices",
    )
    boundary = set(targets)
    values = _read_rationals(data["values"], "solution")
    _ask(len(values) == len(rows), "the solution has one value per state")
    if data["kind"] == "stationary":
        _ask(all(value >= 0 for value in values), "stationary probabilities are nonnegative")
        _ask(_total(values) == 1, "stationary probabilities sum to one")
        _ask(
            all(
                values[target]
                == _total(
                    _multiply_numbers(values[state], rows[state][target])
                    for state in range(len(rows))
                )
                for target in range(len(rows))
            ),
            "the distribution is unchanged by one transition",
        )
        return
    reached = _reaching(rows, boundary)
    if data["kind"] == "absorption":
        _ask(
            all(values[state] == 0 for state in set(range(len(rows))) - reached),
            "states that cannot reach a target have zero absorption probability",
        )
        _ask(
            all(Fraction(0) <= value <= 1 for value in values),
            "absorption probabilities are between zero and one",
        )
        _ask(
            all(values[state] == 1 for state in boundary),
            "target states have absorption probability one",
        )
        _ask(
            all(
                values[state]
                == _total(_multiply_numbers(p, values[target]) for target, p in enumerate(row))
                for state, row in enumerate(rows)
                if state not in boundary
            ),
            "absorption probabilities satisfy the first-step equations",
        )
    else:
        _ask(
            reached == set(range(len(rows))),
            "every state can reach a target with positive probability",
        )
        _ask(all(value >= 0 for value in values), "expected hitting times are nonnegative")
        _ask(all(values[state] == 0 for state in boundary), "target states have hitting time zero")
        _ask(
            all(
                values[state]
                == 1 + _total(_multiply_numbers(p, values[target]) for target, p in enumerate(row))
                for state, row in enumerate(rows)
                if state not in boundary
            ),
            "expected hitting times satisfy the first-step equations",
        )


def _reaching(rows: Sequence[Sequence[Fraction]], targets: Iterable[int]) -> set[int]:
    """The states that reach a target by steps of chance above zero, the targets with them.

    It is the least set that holds the targets and each state with such a step into it, which a
    search back from the targets finds, over each step of the chain once. Growing the set by a pass
    over every state, again and again, found the same set, with work cubic in the states: 300 in a
    line took seconds.
    """
    into: list[list[int]] = [[] for _ in rows]
    for state, row in enumerate(rows):
        for target, p in enumerate(row):
            if p > 0:
                into[target].append(state)
    reached = set(targets)
    waiting = list(reached)
    while waiting:
        for state in into[waiting.pop()]:
            if state not in reached:
                reached.add(state)
                waiting.append(state)
    return reached


def _check_finite_state_projection_certificate(data: dict[object, object]) -> None:
    """Check a supplied outward-rate premise and its exact integrated flux bound."""
    fields = {"kind", "outward_rates", "initial", "duration", "bound"}
    _ask(set(data) == fields, "a finite-state projection certificate has five fields")
    rates = _read_rationals(data["outward_rates"], "outward rate bounds")
    _ask(1 <= len(rates) <= 4096, "a projection certificate has 1 to 4096 retained states")
    _ask(all(rate >= 0 for rate in rates), "outward rate bounds are nonnegative")
    initial = _read_rationals(data["initial"], "initial distribution")
    _ask(len(initial) == len(rates), "the initial distribution matches the retained states")
    _ask(all(value >= 0 for value in initial), "initial probabilities are nonnegative")
    _ask(_total(initial) == 1, "initial probabilities sum to one")
    duration = _read_number(data["duration"], "duration")
    _ask(duration >= 0, "duration is nonnegative")
    bound = _read_number(data["bound"], "bound")
    _ask(bound == min(Fraction(1), max(rates) * duration), "the outward flux bound is exact")


def _state_bits(data: object) -> _FiniteState:
    """Read a bounded list of Boolean state coordinates from the file."""
    _ask(
        isinstance(data, list) and 1 <= len(data) <= 64 and all(type(bit) is bool for bit in data),
        "a state has from one to 64 Boolean coordinates",
    )
    assert isinstance(data, list)
    return tuple(data)


def _graph_visit(
    graph: Mapping[_FiniteState, set[_FiniteState]],
    starts: set[_FiniteState],
    within: set[_FiniteState],
) -> set[_FiniteState]:
    """Every vertex reached by following the permitted edges."""
    found = starts.copy()
    waiting = list(starts)
    while waiting:
        neighbors = (graph[waiting.pop()] & within) - found
        found.update(neighbors)
        waiting.extend(neighbors)
    return found


def _check_state_graph(data: Json) -> tuple[set[_FiniteState], set[frozenset[_FiniteState]]]:
    """Check complete reachability and an SCC partition from independently verified criteria."""
    words = {"states", "transitions", "starts", "reachable", "components", "asynchronous"}
    _ask(isinstance(data, dict) and set(data) == words, "a finite graph has a complete state table")
    _ask(type(data["asynchronous"]) is bool, "a graph is asynchronous or synchronous")
    for name in words - {"asynchronous"}:
        _ask(isinstance(data[name], list), f"{name!r} has to be a list")
    _ask(1 <= len(data["states"]) <= 4096, "a graph has from one to 4096 states")
    states = {_state_bits(state) for state in data["states"]}
    _ask(len(states) == len(data["states"]), "a state is listed twice")
    _ask(
        len({len(state) for state in states}) == 1, "all states have the same number of coordinates"
    )
    starts = {_state_bits(state) for state in data["starts"]}
    _ask(starts <= states and len(starts) == len(data["starts"]), "each start names one state")
    forward: dict[_FiniteState, set[_FiniteState]] = {state: set() for state in states}
    reverse: dict[_FiniteState, set[_FiniteState]] = {state: set() for state in states}
    for pair in data["transitions"]:
        _ask(isinstance(pair, list) and len(pair) == 2, "a transition joins two states")
        left, right = (_state_bits(state) for state in pair)
        _ask(left in states and right in states, "a transition names an unknown state")
        _ask(right not in forward[left], "a transition is listed twice")
        if data["asynchronous"]:
            _ask(
                sum(a != b for a, b in zip(left, right, strict=True)) <= 1,
                "an asynchronous step changes at most one coordinate",
            )
        forward[left].add(right)
        reverse[right].add(left)
    reachable = _graph_visit(forward, starts, states)
    recorded = {_state_bits(state) for state in data["reachable"]}
    _ask(
        reachable == recorded and len(recorded) == len(data["reachable"]),
        "the written reachable states disagree with the transitions",
    )

    membership: dict[_FiniteState, int] = {}
    parts: list[set[_FiniteState]] = []
    for index, listed in enumerate(data["components"]):
        _ask(isinstance(listed, list) and bool(listed), "every component has states")
        part = {_state_bits(state) for state in listed}
        _ask(
            len(part) == len(listed) and part <= states and not part & membership.keys(),
            "a component partition lists each state exactly once",
        )
        representative = {next(iter(part))}
        _ask(
            _graph_visit(forward, representative, part)
            == _graph_visit(reverse, representative, part)
            == part,
            "each component is connected in both directions",
        )
        membership.update(dict.fromkeys(part, index))
        parts.append(part)
    _ask(membership.keys() == states, "the components must cover every state")
    ordered = TopologicalSorter[int]()
    attractors = []
    for index, part in enumerate(parts):
        outgoing = {membership[target] for state in part for target in forward[state] - part}
        ordered.add(index, *outgoing)
        if not outgoing:
            attractors.append(frozenset(part))
    ordered.prepare()  # Any cycle means its components should have been one component.
    return reachable, set(attractors)


def _check_finite_statement(s: Statement, data: Json, _before: Sequence[Statement]) -> None:
    """Check a claim in one fixed graph, with its entire state space and transitions."""
    _ask(
        not any((s.atoms, s.given, s.start, s.throughout, s.goal, s.always, s.rates, s.fixed)),
        "a finite graph claim uses the explicit graph alone",
    )
    graph = data["graph"]
    reachable, attractors = _check_state_graph(graph)
    states = {_state_bits(state) for state in graph["states"]}
    starts = {_state_bits(state) for state in graph["starts"]}

    def bits(state: _FiniteState) -> str:
        return "".join("1" if value else "0" for value in state)

    def table(states: Iterable[_FiniteState]) -> str:
        return "{" + ", ".join(bits(state) for state in sorted(states)) + "}"

    match data["finite_claim"]:
        case ["reachable" | "unreachable" as kind, target]:
            target = _state_bits(target)
            _ask(bool(starts), "a reachability claim needs starting states")
            _ask(target in states, "the target must be in the state table")
            is_reached = kind == "reachable"
            _ask((target in reachable) == is_reached, "the claim contradicts the reachable states")
            verb = "can" if is_reached else "cannot"
            conclusion = f"{bits(target)} {verb} be reached from {table(starts)}"
        case ["invariant", list() as allowed]:
            accepted = {_state_bits(state) for state in allowed}
            _ask(len(accepted) == len(allowed) and accepted <= states, "the predicate lists states")
            _ask(starts == states and states <= accepted, "the predicate is false in a state")
            conclusion = f"every state satisfies the predicate with true states {table(accepted)}"
        case ["attractors", list() as claimed]:
            _ask(
                all(isinstance(part, list) and part for part in claimed), "an attractor has states"
            )
            parts = {frozenset(_state_bits(state) for state in part) for part in claimed}
            _ask(
                parts == attractors and len(parts) == len(claimed), "the terminal components differ"
            )
            shown = ", ".join(sorted(table(part) for part in attractors))
            conclusion = f"the attractors are {shown}"
        case _:
            raise Refused("there is no such claim about a finite graph")
    edges = sorted(
        f"{bits(_state_bits(a))} -> {bits(_state_bits(b))}" for a, b in graph["transitions"]
    )
    mode = "asynchronous" if graph["asynchronous"] else "synchronous"
    s.explicit_words = [
        f"{mode} states: {table(states)}",
        f"transitions: {', '.join(edges) if edges else 'none'}",
        conclusion,
    ]
