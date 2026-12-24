"""Work fluctuations in a finite Markov chain in contact with one heat bath.

Give one row of positive rational Boltzmann weights for each choice of the
energies. The state set stays fixed. Start in the Gibbs distribution for
the initial weights. Each forward step first switches the energies at the
occupied state, then applies a transition reversible for the new weights.
The reverse experiment starts in the final Gibbs distribution and undoes
these operations in reverse order. States are even under time reversal.

The weights encode exp(-energy / (k T)), so their ratio at the occupied state
is exp(-work / (k T)). No evaluation of a logarithm or exponential is needed.
See Crooks, Physical Review E 60, 2721 (1999), doi:10.1103/PhysRevE.60.2721.

The thermodynamic uncertainty relation is about a different process: a Markov jump process in
continuous time, run in its steady state, and a current that counts jumps. Its relative spread
after a time t, epsilon^2, times the entropy it produces in that time, in units of k_B, is at least
2 (`thermodynamic_uncertainty_relation`). `biased_walk_uncertainty` and `biased_walk_production`
give both for the simplest such process, a walk that steps forwards and backwards at fixed rates.

A chain run in its steady state makes entropy more often than it destroys it, by exactly e^a for
an entropy a, in runs of any length, once the entropy counts the stationary distribution at the
ends (`steady_paths_make_entropy_more_often_than_they_destroy_it`, Lebowitz and Spohn 1999).
"""

from fractions import Fraction as _Fraction
from itertools import pairwise as _pairwise
from itertools import product as _product

_weight_i, _weight_j, _forward, _reverse = (
    unknown(name) for name in ("weight_i", "weight_j", "forward", "reverse")
)
_edge = (_weight_i, _weight_j, _forward, _reverse)


def _edge_range(weight_i, weight_j, forward, reverse):
    """Both weights are positive and both transition probabilities are in [0, 1]."""
    return weight_i > 0, weight_j > 0, forward >= 0, forward <= 1, reverse >= 0, reverse <= 1


@law(when=_edge_range, over=_edge, source="Crooks, Physical Review E 60, 2721 (1999)")
def detailed_balance(weight_i, weight_j, forward, reverse):
    """At equilibrium the probability moved along an edge equals that moved back."""
    return weight_i * forward == weight_j * reverse


def _protocol_range(weights, chains):
    """The rows have positive rational Boltzmann weights on one nonempty state set,
    with one detailed-balanced Markov step per switch at one bath temperature.
    """
    if not isinstance(weights, (list, tuple)) or not isinstance(chains, (list, tuple)):
        return False
    if not weights or len(weights) != len(chains) + 1:
        return False
    if any(not isinstance(row, (list, tuple)) for row in weights):
        return False
    size = len(weights[0])
    if not size or any(len(row) != size for row in weights):
        return False
    if any(
        isinstance(w, bool) or not isinstance(w, (int, _Fraction)) or w <= 0
        for row in weights
        for w in row
    ):
        return False
    if any(not isinstance(chain, MarkovChain) or chain.size != size for chain in chains):
        return False
    for row, chain in zip(weights[1:], chains, strict=True):
        p = chain.transition.rows
        if any(
            not detailed_balance(row[i], row[j], p[i][j], p[j][i])
            for i in range(size)
            for j in range(i + 1, size)
        ):
            return False
    return True


def _path_range(weights, chains, path):
    """The protocol is in the Jarzynski range, with one valid state index per weight row."""
    return (
        _protocol_range(weights, chains)
        and isinstance(path, (list, tuple))
        and len(path) == len(weights)
        and all(type(i) is int and 0 <= i < len(weights[0]) for i in path)
    )


def _expected_work_factor(weights, chains, initial_partition):
    """Sum forward probabilities times exp(-work / (k T)) by final state."""
    weighted = [w / initial_partition for w in weights[0]]
    size = len(weighted)
    for old, new, chain in zip(weights[:-1], weights[1:], chains, strict=True):
        p = chain.transition.rows
        switched = [weighted[i] * new[i] / old[i] for i in range(size)]
        weighted = [sum(switched[i] * p[i][j] for i in range(size)) for j in range(size)]
    return sum(weighted)


@law(
    when=_protocol_range,
    source="Jarzynski, Phys. Rev. Lett. 78, 2690 (1997), doi:10.1103/PhysRevLett.78.2690",
)
def jarzynski(weights, chains):
    """The forward mean of exp(-work / (k T)) equals the final over initial partition sum.

    The weighted initial mass is w_0(i) / Z_0. A switch multiplies it by
    w_next(i) / w_old(i). Each subsequent transition preserves w_next:
    detailed balance moves the weight across the edge and the outgoing
    row at each arrival state sums to one. Inductively the weighted mass
    at any state is its current weight divided by Z_0. Sum over all states.

    The accompanying certificates prove the arbitrary-length arithmetic
    invariants. A single law derivation over the variable-size protocol
    waits on extending indexed folds (#286) to nested, dependent ranges
    and letting the law declarations of #349 express those folds.
    """
    initial_partition = sum(weights[0])
    return _expected_work_factor(weights, chains, initial_partition) == (
        sum(weights[-1]) / initial_partition
    )


def _path_weights(weights, chains, path, initial_partition, final_partition):
    """Compute probability of each direction and the forward exponential work factor."""
    forward = weights[0][path[0]] / initial_partition
    reverse = weights[-1][path[-1]] / final_partition
    work_factor = 1
    for old, new, chain, i, j in zip(
        weights[:-1], weights[1:], chains, path[:-1], path[1:], strict=True
    ):
        p = chain.transition.rows
        forward *= p[i][j]
        reverse *= p[j][i]
        work_factor *= new[i] / old[i]
    return forward, reverse, work_factor


@law(
    when=_path_range,
    source="Crooks, Phys. Rev. E 60, 2721 (1999), doi:10.1103/PhysRevE.60.2721",
)
def crooks(weights, chains, path):
    """Forward path probability times exp(-work / (k T)) equals reverse path probability
    times the final over initial partition sum.

    Reversing the path negates its work. Paths with the same work can be
    added to recover the probability relation for work itself. The
    cross-multiplied form includes zero-probability paths.

    The path certificate proves telescoping for any number of switches.
    Binding that induction to a variable-size protocol in a law declaration
    waits on extending #349 beyond scalar polynomial laws.
    """
    initial_partition, final_partition = sum(weights[0]), sum(weights[-1])
    forward, reverse, work = _path_weights(
        weights, chains, path, initial_partition, final_partition
    )
    return forward * work * initial_partition == reverse * final_partition


_initial, _weight, _left, _right, _ratio = (
    unknown(name) for name in ("initial_weight", "weight", "left", "right", "work_factor")
)


@theorem
def weighted_paths_telescope():
    """At each switch and reversible transition, the path products telescope.

    Left accumulates the initial weight and each forward probability
    times its work factor. Right accumulates the reverse probabilities.
    """
    return repeats(
        [(_left, _left * _ratio * _forward), (_right, _right * _reverse), (_weight, _weight_j)],
        start=[(_left, _initial), (_right, 1), (_weight, _initial)],
        keeps=[_left == _right * _weight],
        new=[_ratio, _weight_i, _weight_j, _forward, _reverse],
        each=[_weight * _ratio == _weight_i, _weight_i * _forward == _weight_j * _reverse],
    )


_mass, _outgoing, _partition = (
    unknown(name) for name in ("weighted_incoming", "outgoing_probability", "initial_partition")
)


@theorem
def detailed_balance_preserves_switched_weights():
    """Accumulate any number of sources arriving at a fixed destination.

    The first per-source equality describes the exponential work tilt
    after the switch, before moving. The second is detailed balance.
    The accumulated mass equals the destination weight divided by the
    initial partition sum once the outgoing probabilities reach one.
    """
    source_mass = unknown("switched_source_mass")
    return repeats(
        [(_mass, _mass + source_mass * _forward), (_outgoing, _outgoing + _reverse)],
        start=[(_mass, 0), (_outgoing, 0)],
        keeps=[_partition * _mass == _weight_j * _outgoing],
        new=[source_mass, _weight_i, _forward, _reverse],
        each=[
            _partition * source_mass == _weight_i,
            _weight_i * _forward == _weight_j * _reverse,
        ],
    )


@theorem
def a_switch_replaces_the_old_boltzmann_weight():
    """Multiplying by the work factor replaces the weight at every fixed state."""
    before, after = unknown("before"), unknown("after")
    with given(_partition * before == _weight, _weight * _ratio == after):
        return show(_partition * before * _ratio == after)


@theorem
def summing_weighted_masses_gives_the_partition_ratio():
    """Any number of weighted masses sum to the final over initial partition sum."""
    total_weight = unknown("total_weight")
    one_mass, one_weight = unknown("one_mass"), unknown("one_weight")
    with given(_partition > 0):
        return repeats(
            [(_mass, _mass + one_mass), (total_weight, total_weight + one_weight)],
            start=[(_mass, 0), (total_weight, 0)],
            keeps=[_partition * _mass == total_weight],
            new=[one_mass, one_weight],
            each=[_partition * one_mass == one_weight],
        )


@theorem
def work_on_a_reversible_chain():
    """Two nontrivial switches preserve the work identities, including an absent path."""
    weights = ((1, 3), (2, 1), (1, 4))
    first = markov_chain(((exact("3/4"), exact("1/4")), (exact("1/2"), exact("1/2"))))
    second = markov_chain(((1, 0), (0, 1)))
    chains = (first, second)
    return (
        jarzynski(weights, chains)
        and _expected_work_factor(weights, chains, 4) == exact("5/4")
        and _path_weights(weights, chains, (0, 1, 1), 4, 5) == (exact("1/16"), exact("2/5"), 8)
        and crooks(weights, chains, (0, 1, 1))
        and crooks(weights, chains, (0, 1, 0))
        and not crooks.applies(weights, chains, (0, 1))
        and not jarzynski.applies(((1, 3), (1, 2), weights[-1]), chains)
        and not detailed_balance.applies(0, 1, 0, 0)
    )


# The thermodynamic uncertainty relation. Barato and Seifert, Thermodynamic Uncertainty Relation for
# Biomolecular Processes, Phys. Rev. Lett. 114, 158101 (2015), doi:10.1103/PhysRevLett.114.158101,
# arXiv:1502.05944, equations 1 to 4. Entropy is counted in units of k_B, so k_B = 1.


def _rates(forward, backward):
    """Refuse jump rates that are not both quantities per time above zero."""
    for name, rate in (("forward", forward), ("backward", backward)):
        if not (isinstance(rate, Quantity) and rate.dimension == quantity("1 s^-1").dimension):
            raise ChemError(f"the {name} rate must be a quantity per time: it is {rate!r}")
        if not rate > 0 * rate:
            raise ChemError(f"the {name} rate must be above zero: it is {rate}")


def biased_walk_uncertainty(forward, backward, time):
    """epsilon^2 = (k+ + k-) / ((k+ - k-)^2 t): the squared relative spread of the net number of
    steps of a walk after a time t, equation 1. It needs k+ and k- to differ."""
    _rates(forward, backward)
    if forward == backward:
        raise ChemError("a walk with equal rates goes nowhere on average: its spread is unbounded")
    if not time > 0 * time:
        raise ChemError(f"the time must be above zero: it is {time}")
    return (forward + backward) / ((forward - backward) ** 2 * time)


def biased_walk_production(forward, backward):
    """sigma = (k+ - k-) ln(k+ / k-): the entropy that the walk produces per time, in units of k_B.

    Local detailed balance makes k+ / k- = exp(A / k_B T) for the affinity A, so this is
    (k+ - k-) A / T, equations 2 and 3. It is zero only when the walk is at rest on average."""
    _rates(forward, backward)
    return (forward - backward) * log(forward / backward)


def _a_spread_and_a_cost(dissipation, uncertainty):
    """The entropy produced and the squared relative spread are both above zero."""
    for name, x in (("dissipation", dissipation), ("uncertainty", uncertainty)):
        plain = isinstance(x, int | type(exact(1))) and not isinstance(x, bool)
        if not (plain or (isinstance(x, Quantity) and x.dimension == pi.dimension)):
            raise ChemError(f"the {name} must be a plain number: it is {x!r}")
    return dissipation > 0 and uncertainty > 0


@law(
    when=_a_spread_and_a_cost,
    source=(
        "Barato and Seifert, Phys. Rev. Lett. 114, 158101 (2015), "
        "doi:10.1103/PhysRevLett.114.158101, equation 4; derived for every Markov jump process "
        "in a steady state by Gingrich, Horowitz, Perunov and England, Phys. Rev. Lett. 116, "
        "120601 (2016), doi:10.1103/PhysRevLett.116.120601"
    ),
)
def thermodynamic_uncertainty_relation(dissipation, uncertainty):
    """A precise current costs entropy: sigma t epsilon^2 >= 2, in units of k_B.

    `dissipation` is the entropy sigma t produced in a time t, and `uncertainty` the squared
    relative spread epsilon^2 of a current that counts jumps, over the same time. It holds for a
    Markov jump process with finitely many states in its steady state, whose rates are each zero
    only with their reverse. Barato and Seifert proved it near equilibrium and for one cycle of
    states, and Gingrich et al. for every such process. It does not hold for a count of the time
    spent in a state, nor for a process that is driven in time.
    """
    return dissipation * uncertainty >= 2


@theorem
def a_biased_walk_pays_a_coth_a_over_two():
    """Barato and Seifert's equation 4: for the walk, sigma t epsilon^2 = A coth(A / 2) >= 2, with
    A = ln(k+ / k-). At k+ = 2 per second and k- = 1 per second, after any time, it is 3 ln 2,
    about 2.079, and coth(A / 2) is (k+ + k-) / (k+ - k-) = 3."""
    forward, backward = quantity("2 s^-1"), quantity("1 s^-1")
    affinity = log(forward / backward)
    costs = []
    for time in (quantity("1 s"), quantity("7 s")):
        dissipation = biased_walk_production(forward, backward) * time
        costs.append(dissipation * biased_walk_uncertainty(forward, backward, time))
    coth = (exp(affinity) + 1) / (exp(affinity) - 1)
    return (
        agrees(costs[0], costs[1])
        and agrees(costs[0], affinity * coth)
        and agrees(costs[0], 3 * log(2))
        and thermodynamic_uncertainty_relation(costs[0], exact(1))
    )


@theorem
def one_percent_costs_at_least_20000_kt():
    """ "Reaching an uncertainty of, e.g., one percent requires at least 20000 k_B T of free
    energy" (Barato and Seifert): an epsilon of 1/100 is allowed with 20000 k_B of entropy and
    refused with less. A walk close to equilibrium comes within 0.01% of the bound."""
    near = biased_walk_production(quantity("101 s^-1"), quantity("100 s^-1")) * quantity("1 s")
    spread = biased_walk_uncertainty(quantity("101 s^-1"), quantity("100 s^-1"), quantity("1 s"))
    return (
        thermodynamic_uncertainty_relation(20000, exact("1/10000"))
        and not thermodynamic_uncertainty_relation(19999, exact("1/10000"))
        and near * spread < 2 + exact("1e-4")
    )


@theorem
def a_walk_at_rest_has_no_cost_and_no_bound():
    """A case on each side of the range: the law applies to a walk that moves on average, and not
    to one with no entropy produced or no spread."""
    return (
        thermodynamic_uncertainty_relation.applies(exact("3/2"), exact("3/2"))
        and not thermodynamic_uncertainty_relation.applies(0, exact("3/2"))
        and not thermodynamic_uncertainty_relation.applies(exact("3/2"), 0)
    )


# A Markov chain run in its steady state: `steps[i][j]` is the chance of a step from i to j, and
# `stationary` the distribution the chain keeps. The entropy a path produces, in units of k_B, is
# the log of its probability over that of the same path run backwards (Lebowitz and Spohn 1999,
# eq. 2.20). Its odds, the exponential of that entropy, are exact fractions here.
def _steps_are_undoable(steps, stationary, length):
    """Every row of `steps` is a distribution, `stationary` is positive and kept by the steps, the
    paths have a whole positive number of steps, and a step that can happen can also be undone."""
    size = len(steps)
    return (
        isinstance(length, int)
        and length > 0
        and len(stationary) == size
        and all(len(row) == size and sum(row) == 1 and min(row) >= 0 for row in steps)
        and sum(stationary) == 1
        and min(stationary) > 0
        and all(
            sum(stationary[i] * steps[i][j] for i in range(size)) == stationary[j]
            for j in range(size)
        )
        and all((steps[i][j] > 0) == (steps[j][i] > 0) for i in range(size) for j in range(size))
    )


def _probability(steps, start, path):
    """The chance of a path whose first state is drawn from `start`."""
    chance = start[path[0]]
    for i, j in _pairwise(path):
        chance *= steps[i][j]
    return chance


def entropy_odds(steps, stationary, path, *, boundary=True):
    """exp(entropy produced along `path`): its steady-state probability over its reverse's.

    With `boundary=False` this is only the flow of entropy to the surroundings, the product of
    p(i, j) / p(j, i) over the steps (Lebowitz and Spohn's W, eq. 2.19). The two differ by
    stationary(last) / stationary(first).
    """
    forward = _probability(steps, stationary, path)
    backward = _probability(steps, stationary, path[::-1])
    if not boundary:
        return forward / backward * stationary[path[-1]] / stationary[path[0]]
    return forward / backward


def _odds_tally(steps, stationary, length, boundary):
    """The total chance of the paths of `length` steps, gathered by their odds."""
    tally = {}
    for path in _product(range(len(steps)), repeat=length + 1):
        chance = _probability(steps, stationary, path)
        if chance:
            odds = entropy_odds(steps, stationary, path, boundary=boundary)
            tally[odds] = tally.get(odds, 0) + chance
    return tally


def _symmetric(tally):
    """Each odds r carries r times the chance of the odds 1/r."""
    return all(tally.get(1 / odds, 0) * odds == chance for odds, chance in tally.items())


@law(
    when=_steps_are_undoable,
    source=(
        "Lebowitz and Spohn, J. Stat. Phys. 95, 333 (1999), eqs. 2.18-2.20, arXiv:cond-mat/9811220"
    ),
)
def steady_paths_make_entropy_more_often_than_they_destroy_it(steps, stationary, length):
    """In a steady state, producing an entropy a (in units of k_B) over a run of `length` steps is
    e^a times as likely as destroying it: P(+a) = e^a P(-a), for every length, not only long ones.

    This is the Gallavotti-Cohen symmetry in the form Lebowitz and Spohn give it for a Markov
    chain. It needs every step that can happen to be undoable (their assumption): a step that can
    never go back would make an infinite entropy, and the law says nothing there.
    """
    return _symmetric(_odds_tally(steps, stationary, length, True))


# A three-state chain that circles one way more than the other; it keeps 3/10, 3/10 and 2/5.
_circling = [
    [exact(0), exact("2/3"), exact("1/3")],
    [exact("1/3"), exact(0), exact("2/3")],
    [exact("1/2"), exact("1/4"), exact("1/4")],
]
_circling_keeps = [exact("3/10"), exact("3/10"), exact("2/5")]


@theorem
def a_circling_chain_obeys_the_symmetry_at_every_length_checked():
    """Runs of 1, 2, 3 and 4 steps all satisfy P(+a) = e^a P(-a)."""
    law = steady_paths_make_entropy_more_often_than_they_destroy_it
    return all(law(_circling, _circling_keeps, length) for length in (1, 2, 3, 4))


@theorem
def the_entropy_given_to_the_surroundings_alone_breaks_the_symmetry_in_a_short_run():
    """Leave out the stationary boundary term and short runs break the symmetry: the flow to the
    surroundings matches the produced entropy only as the run grows long (Lebowitz and Spohn,
    "up to boundary terms")."""
    return not any(
        _symmetric(_odds_tally(_circling, _circling_keeps, length, False)) for length in (1, 2, 3)
    )


@theorem
def a_step_that_cannot_be_undone_is_outside_the_symmetry():
    """The circling chain is inside; a chain that steps 0 -> 1 -> 2 -> 0 and never back is not."""
    one_way = [
        [exact(0), exact(1), exact(0)],
        [exact(0), exact(0), exact(1)],
        [exact(1), exact(0), exact(0)],
    ]
    third = exact("1/3")
    law = steady_paths_make_entropy_more_often_than_they_destroy_it
    return law.applies(_circling, _circling_keeps, 2) and not law.applies(
        one_way, [third, third, third], 2
    )


@theorem
def a_ring_walked_forwards_two_times_in_three_doubles_the_odds_each_step():
    """Three states in a ring, a step forwards with chance 2/3 and back with 1/3, kept evenly.
    A step forwards produces log 2 and has odds 2; one step back has odds 1/2; and the chance of
    the first, 2/3, is twice the chance of the second, 1/3."""
    third, two_thirds = exact("1/3"), exact("2/3")
    ring = [[0, two_thirds, third], [third, 0, two_thirds], [two_thirds, third, 0]]
    even = [third, third, third]
    return (
        entropy_odds(ring, even, (0, 1)) == 2
        and entropy_odds(ring, even, (1, 0)) == exact("1/2")
        and _odds_tally(ring, even, 1, True) == {2: two_thirds, exact("1/2"): third}
        and steady_paths_make_entropy_more_often_than_they_destroy_it(ring, even, 5)
    )
