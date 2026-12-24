"""Spins in a row, each linked to its neighbours: magnets small enough to be solved.

A state is a dictionary from the directions of all spins, such as (0, 1, 0), to an amplitude. 0 is
up and 1 is down, as for `qubits`. The chain is closed into a ring, and energies are in units of the
link.

The last part of the program leaves the spins behind for a wire of spinless fermions that can pair,
written with Majorana operators. Its ends keep one of those operators free while the chemical
potential stays within twice the hop, and that wire is the Ising ring of the earlier part seen
through the Jordan-Wigner map.
"""

from itertools import product as _product

from totum.numbers.units import as_quantity, middle

_angular = use("angular_momentum")
_counting = use("counting")
_ladder = use("ladder_states")
_m = use("matrices")
_superposition = use("superposition")

# The exact amplitudes 1 and 0.
_one, _none = turn(0), turn(0) * 0
_half = exact("1/2")


def _ring(size):
    """The pairs of neighbours. Two spins are linked once."""
    if size < 2:
        raise ChemError("a ring has at least two spins")
    return [(0, 1)] if size == 2 else [(k, (k + 1) % size) for k in range(size)]


def _must_be_plain(x):
    """Nothing, if `x` is a plain number; otherwise a `ChemError`: energies
    here have no unit."""
    number = as_quantity(x)
    if number is None or number.dimension != quantity("1").dimension:
        raise ChemError(f"energies here are plain numbers, in units of the link, unlike {x}")


def swapping(state, coupling=1):
    """The energy J S.S added over all neighbours, applied to a state (Heisenberg).

    For two spins one half, S.S is half of swapping them, less a quarter. With a positive
    coupling, neighbours would rather be opposite.
    """
    _must_be_plain(coupling)
    if len({len(spins) for spins in state}) > 1:
        raise ChemError("the parts of this state do not all have the same number of spins")
    total = {}
    for spins, x in state.items():
        if not set(spins) <= {0, 1}:
            raise ChemError(f"each spin is 0 for up or 1 for down, unlike {spins}")

        # Each link gives the state with the two spins swapped, times 1/2, and
        # the state as it is, times -1/4.
        for a, b in _ring(len(spins)):
            other = list(spins)
            other[a], other[b] = spins[b], spins[a]
            other = tuple(other)
            for name, part in ((other, x * _half), (spins, x * -(_half**2))):
                total[name] = total.get(name, 0 * part) + part * coupling
    return {spins: x for spins, x in total.items() if not _m.is_zero(x)}


def one_flipped(size, waves):
    """One spin down among many up, spread out as a wave that fits the ring `waves` times."""
    _counting.no_truth_values(size=size, waves=waves)
    if not isinstance(waves, int) or isinstance(waves, bool):
        raise ChemError(f"only a whole number of waves fits into a ring, not {waves}")
    return {
        tuple(int(j == k) for j in range(size)): turn(exact(waves * k) / size) for k in range(size)
    }


def _has_two_neighbours(size, waves, coupling):
    """The ring has at least three spins, so each has two neighbours."""
    _must_be_plain(coupling)
    return size >= 3


@law(
    when=_has_two_neighbours,
    source=(
        "F. Bloch, Zur Theorie des Ferromagnetismus, Z. Phys. 61, 206 (1930), "
        "doi:10.1007/BF01339661"
    ),
)
def flips_travel(size, waves, coupling):
    """In a ring of aligned spins, a single flip moves as a wave (Bloch).

    Its energy above the aligned state is -J (1 - cos k), which is above zero if J is negative.
    """
    state = one_flipped(size, waves)

    # Each of the n links of the aligned ring has S.S = 1/4. The flip adds -(1 -
    # cos k), with k a share `waves / size` of a whole turn.
    level = exact(size) / 4 - (1 - turn(exact(waves) / size).re)
    moved = _ladder.scaled(state, level * coupling * _one)
    return swapping(state, coupling) == _ladder.added(moved)  # This drops what is zero.


# The Ising chain: neighbours would rather be equal, and a field across them flips each.


def _wave_energy(share, field):
    """Half the energy of one wave. `share` is how far its phase turns from spin to spin."""
    return sqrt(1 + field**2 - 2 * field * cos(2 * pi * share))


def _cold_enough(size, field):
    """The ring has from 3 to 7 spins, and the field is not below zero."""
    return isinstance(size, int) and 3 <= size <= 7 and field >= 0


def _cool_the_ring(size, field):
    """Start with every spin along the field, and take away what has more energy, step by step.

    Each step multiplies the state by a number less the energy. What is left in the end is the
    state of least energy, and its average energy is the answer. It is an estimate: the numbers are
    rounded, and 60 steps leave an error of up to 1e-8, in a ring of 7 near a field of 1.
    """
    # Each pattern of spins is a number, one bit for each spin. That number XOR
    # itself turned by one place has a 1 for each pair of neighbours that
    # differ. A pair that is equal lowers the energy by 1, and one that differs
    # raises it by 1.
    names = range(2**size)
    links = [bin(n ^ (n >> 1 | (n & 1) << size - 1)).count("1") for n in names]
    inner = [exact(2 * broken - size) for broken in links]

    # The field flips one spin at a time: it links each pattern to those one bit
    # away.
    flips = [1 << k for k in range(size)]
    strength = middle(field) if isinstance(field, Quantity) else exact(field)

    # The highest energy is as far above 0 as the lowest is below. So what is left of the lowest
    # grows most for any number above 0, and the best one is a share of the whole range.
    top, state = size * (1 + strength) / 4, [exact(1)] * len(names)

    def energy(now):
        """The energy applied to a state: the links, less the field times
        each flip of it."""
        return [
            middle(inner[n] * now[n] - strength * sum(now[n ^ flip] for flip in flips))
            for n in names
        ]

    # Each step keeps the part of least energy the most, and scales the largest
    # number back to 1, so that the numbers stay small.
    for _ in range(60):
        turned_ = energy(state)
        state = [middle(top * x - y) for x, y in zip(state, turned_, strict=True)]
        largest = max(state)
        state = [middle(x / largest) for x in state]

    # The average energy of what is left.
    turned_ = energy(state)
    return sum(x * y for x, y in zip(state, turned_, strict=True)) / sum(x * x for x in state)


@reduction(
    of=_cool_the_ring,
    when=_cold_enough,
    tried=[(5, exact(1)), (4, exact("3/5")), (6, exact(2)), (3, exact(0))],
    within=exact("1e-6"),
)
def lowest_energy(size, field):
    """The least energy of a ring of spins that want to be equal, in a field across them.

    Written as fermions, the spins do not feel each other at all. Each wave that fits adds its own
    energy (Jordan and Wigner, Pfeuty).

    The field has no direction below zero here. If it is reversed, a ring with an odd number of
    spins has its lowest state among those with other waves, which this sum leaves out.
    """
    return -sum(_wave_energy(exact(2 * k + 1) / (2 * size), field) for k in range(size))


def gap(field):
    """The energy of the first step up in an endless chain. It vanishes where the field is 1.

    It is the energy of the cheapest wave (Pfeuty, Ann. Phys. 57, 79, 1970).
    """
    _must_be_plain(field)
    return 2 * abs(1 - abs(field))


# A wire of spinless fermions on a superconductor: hopping, a pairing term, and a
# chemical potential. Written with Majorana operators, two of them can stay out of
# the energy altogether, one at each end.

_KITAEV = (
    "A. Yu. Kitaev, Unpaired Majorana fermions in quantum wires, Phys. Usp. 44, 131 (2001), "
    "doi:10.1070/1063-7869/44/10S/S29"
)


def _band_square(share, hop, pairing, chemical):
    """The square of that energy: (2 w cos q + mu)^2 + 4 |Delta|^2 sin^2 q, a polynomial.

    Where the band closes this is zero, and its rounding can leave it a hair below zero, so
    a closed band is read from the square and never from the root of it.
    """
    _counting.no_truth_values(share=share, hop=hop, pairing=pairing, chemical=chemical)
    for number in (hop, pairing, chemical):
        _must_be_plain(number)
    phase = 2 * pi * share
    return (2 * hop * cos(phase) + chemical) ** 2 + 4 * pairing**2 * sin(phase) ** 2


def band_energy(share, hop, pairing, chemical):
    """The energy of one wave along such a wire, turning `share` of a whole turn per site.

    sqrt((2 w cos q + mu)^2 + 4 |Delta|^2 sin^2 q), for a hop w, a pairing Delta and a
    chemical potential mu, all in units of the link. It is the energy of one particle, so
    the pairing drops out at the ends of the band, where the wave turns by nothing or by half.
    """
    return sqrt(_band_square(share, hop, pairing, chemical))


def majorana_couplings(sites, hop, pairing, chemical):
    """The matrix A of the energy, written as (i/4) sum A_lm c_l c_m over Majorana operators.

    Each site j holds two of them, c_(2j-1) and c_(2j), so a wire of n sites has 2 n. The
    chemical potential links the two on one site, the pairing and the hop together link
    c_(2j) to c_(2j+1) with w + |Delta| and c_(2j-1) to c_(2j+2) with |Delta| - w.
    """
    _counting.no_truth_values(sites=sites, hop=hop, pairing=pairing, chemical=chemical)
    if not isinstance(sites, int) or isinstance(sites, bool) or sites < 2:
        raise ChemError(f"a wire has at least two sites, unlike {sites}")
    for number in (hop, pairing, chemical):
        _must_be_plain(number)
    rows = [[exact(0)] * (2 * sites) for _ in range(2 * sites)]

    def link(one, other, strength):
        """One term of the energy, the same both ways round but for its sign."""
        rows[one][other] += strength
        rows[other][one] -= strength

    for j in range(sites):
        link(2 * j, 2 * j + 1, -chemical)
        if j + 1 < sites:
            link(2 * j + 1, 2 * j + 2, hop + abs(pairing))
            link(2 * j, 2 * j + 3, abs(pairing) - hop)
    return rows


def _free_operators(sites, hop, pairing, chemical):
    """Which Majorana operators do not appear in the energy at all: their row is zero."""
    rows = majorana_couplings(sites, hop, pairing, chemical)
    return [place for place, row in enumerate(rows) if all(_m.is_zero(x) for x in row)]


def _a_gapped_wire(unpaired, hop, pairing, chemical):
    """The hop and the pairing are above zero, and the chemical potential is not twice the
    hop, where the band closes."""
    _counting.no_truth_values(hop=hop, pairing=pairing, chemical=chemical)
    for number in (hop, pairing, chemical):
        _must_be_plain(number)
    return hop > 0 and pairing > 0 and abs(chemical) != 2 * hop


@law(when=_a_gapped_wire, source=_KITAEV)
def the_ends_keep_an_operator_free(unpaired: bool, hop, pairing, chemical):
    """A long paired wire leaves one Majorana operator free at each end exactly while |mu| < 2 w.

    Above that the two operators of each site pair with each other and nothing is left over;
    below it they pair across sites, and the one at each far end has no partner. The ends
    then carry a state that costs nothing, which is why the wire is said to remember a bit.

    The wire is taken long, as in Kitaev's phases. Only at mu = 0 and |Delta| = w are the end
    operators free in a wire of any length. Elsewhere in the phase each end mode leaks into
    the wire, with a tail that falls off exponentially, so a finite wire's end state costs an
    energy that vanishes only as the wire grows.

    A wire with no pairing is refused: it is a plain metal, whose ends keep nothing, and so
    is one at |mu| = 2 w, where the band closes and no end mode is localized.
    """
    return unpaired == (abs(chemical) < 2 * hop)


@theorem
def two_spins_make_a_singlet_and_a_triplet():
    """The same -3/4 and 1/4 that `angular_momentum` gives for two spins one half."""
    # The singlet changes sign when the spins are swapped; the triplet does not.
    singlet = {(0, 1): _m.root(1 / 2), (1, 0): -_m.root(1 / 2)}
    triplet = {(0, 1): _m.root(1 / 2), (1, 0): _m.root(1 / 2)}
    low, high = _angular.dot(_half, _half, 0), _angular.dot(_half, _half, 1)
    return (
        (low, high) == (-3 / 4, 1 / 4)
        and swapping(singlet) == _ladder.scaled(singlet, low)
        and swapping(triplet) == _ladder.scaled(triplet, high)
    )


@theorem
def four_spins_share_their_pairs():
    """The lowest state of a ring of four has energy -2, below the -3/2 of two separate pairs.

    It is a superposition of both ways to pair them up. Counting the levels of the whole ring of 16
    states shows that none lies below it, and one at it.
    """

    def paired(a, b, c, d):
        """A singlet on spins a and b, times a singlet on spins c and d."""
        state = {}
        for (x, s), (y, t) in _product(((0, 1), (1, -1)), repeat=2):
            spins = [0] * 4
            spins[a], spins[b], spins[c], spins[d] = x, 1 - x, y, 1 - y
            state[tuple(spins)] = _one * (s * t)
        return state

    # Pair the ring up as 0-1 and 2-3, or as 0-3 and 2-1, and add the two.
    one, other = paired(0, 1, 2, 3), paired(0, 3, 2, 1)
    both = _ladder.added(one, other)

    # The energy of the whole ring as a 16 by 16 matrix: a column for each
    # pattern of spins.
    names = list(_product((0, 1), repeat=4))
    columns = [swapping({name: _one}) for name in names]
    ring = _m.Matrix([column.get(name, _none) for column in columns] for name in names)

    # Count the levels just below -2 and just above it: none, then one.
    near = exact("1/1000")
    return (
        swapping(both) == _ladder.scaled(both, -2)
        and swapping(one) != _ladder.scaled(one, -3 / 2)
        and [_m.levels_below(ring, -2 + shift) for shift in (-near, near)] == [0, 1]
    )


@theorem
def a_flip_in_a_magnet_is_a_wave():
    """Checked in rings of 4 to 8 spins, for waves that fit up to three times."""
    return all(
        flips_travel(size, waves, -1) for size, waves in ((4, 0), (4, 1), (5, 2), (6, 3), (8, 1))
    ) and not flips_travel.applies(2, 1, -1)


@theorem
def opposite_neighbours_are_not_the_lowest_state():
    """Up, down, up, down looks like the best order, but swapping makes it something else."""
    order = {(0, 1, 0, 1): _one}
    average = _superposition.overlap(order, swapping(order))
    return average == -1 and swapping(order) != _ladder.scaled(order, average)


@theorem
def the_order_is_lost_where_the_field_matches_the_link():
    """The gap closes there, and nowhere else. This is a change of phase without any heat.

    `gap` is compared with the energy of each of 24 waves, and is that of the cheapest one. That
    these waves are all there is rests on `lowest_energy`, which adds them up.
    """
    fields = [exact(x) for x in ("0", "9/10", "1", "11/10", "3")]
    waves = {field: [2 * _wave_energy(exact(k) / 24, field) for k in range(24)] for field in fields}
    return [field for field in fields if gap(field) == 0] == [1] and all(
        agrees(energies[0], gap(field))
        and all(agrees(energy, gap(field)) or energy > gap(field) for energy in energies)
        for field, energies in waves.items()
    )


@theorem
def at_that_point_each_spin_has_energy_minus_four_over_pi():
    """In rings of 10 and of 40 spins the rest is about pi / (6 n^2), and so ever smaller.

    At a field of 1, a wave has half the energy 2 |sin(pi s)| for a share s, and the mean of that
    over a whole round is 4 / pi.
    """

    def left(size):
        """How far the energy of each spin, in a ring of this size, lies from
        -4 / pi."""
        shares = [exact(2 * k + 1) / (2 * size) for k in range(size)]
        each = -sum(_wave_energy(share, exact(1)) for share in shares) / size
        return each + 4 / pi

    # Four times as many spins leave a sixteenth of the rest, as 1 / n^2 says.
    return abs(left(10)) < exact("0.006") and abs(left(10) / left(40) - 16) < exact("0.1")


@theorem
def a_ring_that_is_too_large_to_follow_is_refused():
    """The raw physics follows 2^n states, so the formula was only compared for up to 7 spins."""
    return not lowest_energy.applies(40, exact(1)) and not lowest_energy.applies(5, exact(-1))


@theorem
def a_matched_wire_leaves_one_operator_free_at_each_end():
    """At mu = 0 and w = |Delta| the first and last Majorana operators drop out of the energy.

    Checked in wires of 4 and of 6 sites: exactly two of the 2 n rows are zero, the first and
    the last, which are the operators of the two far ends. Raising the chemical potential past
    2 w pairs every operator up again and leaves no row zero. This is the pairing Kitaev draws.
    """
    matched = [_free_operators(sites, 1, 1, 0) == [0, 2 * sites - 1] for sites in (4, 6)]
    return (
        all(matched)
        and _free_operators(4, 1, 1, 3) == []
        and the_ends_keep_an_operator_free(True, 1, 1, 0)
        and the_ends_keep_an_operator_free(False, 1, 1, 3)
    )


@theorem
def the_band_closes_only_at_its_ends_and_only_where_the_phases_meet():
    """With w = 1 and |Delta| = 1/2 the band closes at mu = -2 for a wave that turns by
    nothing, and at mu = 2 for one that turns by half, and nowhere between.

    At mu = 1 every one of 24 waves costs something, so the wire is gapped, and the law calls
    its ends free. The pairing cannot hold the band open at its two ends, where the wave fits
    the chain either way round: there only the hop and the chemical potential are left.
    """
    half = exact("1/2")
    inside = [band_energy(exact(k) / 24, 1, half, 1) for k in range(24)]
    return (
        agrees(_band_square(0, 1, half, -2), 0)
        and agrees(_band_square(half, 1, half, 2), 0)
        and all(energy > 0 for energy in inside)
        and the_ends_keep_an_operator_free(True, 1, half, 1)
    )


@theorem
def a_matched_wire_is_the_ising_chain_in_a_field():
    """With w = |Delta| = 1 and mu = -2 h, the wave energies are those of the Ising ring in a
    field h, twice `_wave_energy`, and the ends are free exactly in the ordered phase h < 1.

    This is the Jordan-Wigner map that `lowest_energy` already rests on, read the other way:
    the field of the spin chain is the chemical potential of the wire, halved, and the link is
    the hop. The gap of the spin chain closes at h = 1, which is where |mu| reaches 2 w.
    """
    shares = [exact(k) / 8 for k in range(8)]
    fields = [exact(0), exact("1/2"), exact(1), exact(2)]
    same = all(
        agrees(band_energy(share, 1, 1, -2 * field), 2 * _wave_energy(share, field))
        for field in fields
        for share in shares
    )
    ordered = [
        field
        for field in fields
        if the_ends_keep_an_operator_free.applies(True, 1, 1, -2 * field)
        and the_ends_keep_an_operator_free(True, 1, 1, -2 * field)
    ]
    return (
        same
        and ordered == [0, exact("1/2")]
        and [field for field in fields if gap(field) == 0] == [1]
    )


@theorem
def a_wire_with_no_pairing_or_a_closed_band_is_refused():
    """A wire whose pairing is zero is a plain metal, and one at |mu| = 2 w has no gap to
    hold an end mode in place. Neither is a phase, so the law does not speak about them.
    """
    return (
        not the_ends_keep_an_operator_free.applies(True, 1, 0, 0)
        and not the_ends_keep_an_operator_free.applies(True, 1, 1, 2)
        and the_ends_keep_an_operator_free.applies(True, 1, 1, 0)
    )


# The Yang-Baxter equation and the six-vertex model. A two-by-two R acts on two spins; its weights
# a, b, c are those of the six arrows-in-a-row vertices: a when both spins keep their direction and
# agree, b when they keep it and differ, c when they swap.

_SIX_VERTEX = (
    "Reshetikhin, Lectures on the integrability of the 6-vertex model, arXiv:1010.5031 (2010),"
    " section 6.5.1, eq. 50; Faddeev, How algebraic Bethe ansatz works for integrable model,"
    " arXiv:hep-th/9605187 (1996), eq. 37; Yang, Phys. Rev. Lett. 19, 1312 (1967)"
)


def _six_vertex(a, b, c):
    """The four-by-four R of a vertex with weights a, b, c, on the states (up, up), (up, down),
    (down, up), (down, down) of the line it joins and the spin it meets."""
    zero = 0 * a
    return [[a, zero, zero, zero], [zero, b, c, zero], [zero, c, b, zero], [zero, zero, zero, a]]


def anisotropy(a, b, c):
    """Baxter's Delta = (a^2 + b^2 - c^2) / (2 a b): what two weight sets must share to commute."""
    if a == 0 * a or b == 0 * b:
        raise ChemError("Delta needs a and b both nonzero")
    return (a**2 + b**2 - c**2) / (2 * a * b)


def _multiply(left, right):
    """The product of two square matrices given as lists of rows."""
    size = len(left)
    return [
        [sum(left[i][k] * right[k][j] for k in range(size)) for j in range(size)]
        for i in range(size)
    ]


def _on_two_of_three(r, first, second):
    """R acting on spins `first` and `second` of three, as an eight-by-eight matrix."""
    rows = []
    for out in _product((0, 1), repeat=3):
        row = []
        for into in _product((0, 1), repeat=3):
            other = 3 - first - second
            if out[other] != into[other]:
                row.append(0 * r[0][0])
            else:
                row.append(r[2 * out[first] + out[second]][2 * into[first] + into[second]])
        rows.append(row)
    return rows


def transfer_matrix(weights, sites):
    """The row-to-row transfer matrix of a ring of `sites` spins: the trace over the line of the
    product of one R for each spin it meets, a 2^sites square matrix."""
    if not isinstance(sites, int) or isinstance(sites, bool) or sites < 1:
        raise ChemError(f"a ring needs a whole number of spins from 1 up: it has {sites}")
    r = _six_vertex(*weights)
    states = list(_product((0, 1), repeat=sites))
    rows = []
    for out in states:
        row = []
        for into in states:
            total = 0 * r[0][0]
            for lines in _product((0, 1), repeat=sites):
                term = 1
                for k in range(sites):
                    term = term * r[2 * lines[k] + out[k]][2 * lines[(k + 1) % sites] + into[k]]
                total = total + term
            row.append(total)
        rows.append(row)
    return rows


def _same_delta(first, second, sites):
    """Both weight sets have a and b nonzero, so that Delta is defined, and they share it."""
    for a, b, _c in (first, second):
        if isinstance(a, bool) or isinstance(b, bool) or a == 0 * a or b == 0 * b:
            return False
    return anisotropy(*first) == anisotropy(*second)


@law(when=_same_delta, source=_SIX_VERTEX)
def transfer_matrices_commute(first, second, sites):
    """Two six-vertex transfer matrices with the same Delta commute, on a ring of any size.

    This is what the Yang-Baxter equation buys: a whole family of commuting operators, so the
    model is integrable. Two weight sets with different Delta are refused: they belong to
    different models, and their transfer matrices do not commute in general.
    """
    one, two = transfer_matrix(first, sites), transfer_matrix(second, sites)
    return _multiply(one, two) == _multiply(two, one)


@theorem
def yang_s_r_matrix_solves_the_yang_baxter_equation():
    """R(u) = u + eta P, P the swap, is the six-vertex R with a = u + eta, b = u, c = eta. For every
    u, v and eta, R12(u - v) R13(u) R23(v) = R23(v) R13(u) R12(u - v) (Faddeev, eq. 37 with eta
    = i); and its Delta is 1 at every u, the Heisenberg magnet."""
    u, v, eta = unknown("u"), unknown("v"), unknown("eta")

    def r(x):
        return _six_vertex(x + eta, x, eta)

    with given(eta > 0, u > v, v > 0):
        left = _multiply(
            _multiply(_on_two_of_three(r(u - v), 0, 1), _on_two_of_three(r(u), 0, 2)),
            _on_two_of_three(r(v), 1, 2),
        )
        right = _multiply(
            _multiply(_on_two_of_three(r(v), 1, 2), _on_two_of_three(r(u), 0, 2)),
            _on_two_of_three(r(u - v), 0, 1),
        )
        equal = all(show(left[i][j] == right[i][j]) for i in range(8) for j in range(8))
        a, b = u + eta, u
        delta = show((a**2 + b**2 - eta**2) / (2 * a * b) == 1)
    return equal and delta


@theorem
def six_vertex_transfer_matrices_with_one_delta_commute():
    """On a ring of four spins, Yang's weights at u = 1 and u = 3 (eta = 1, Delta = 1) give
    commuting transfer matrices; so do (1, 1, 1) and (8, 3, 7), both with Delta = 1/2. Weights
    with Delta = 1 and Delta = 1/2 do not commute, and the law refuses them. (On rings of two or
    three spins even those happen to commute; four is the smallest ring that tells them apart.)"""
    yang_one = (exact(2), exact(1), exact(1))
    yang_three = (exact(4), exact(3), exact(1))
    half_one = (exact(1), exact(1), exact(1))
    half_two = (exact(8), exact(3), exact(7))
    one, other = transfer_matrix(yang_one, 4), transfer_matrix(half_one, 4)
    return (
        anisotropy(*yang_one) == 1
        and anisotropy(*half_one) == exact("1/2")
        and anisotropy(*half_two) == exact("1/2")
        and transfer_matrices_commute(yang_one, yang_three, 4)
        and transfer_matrices_commute(half_one, half_two, 4)
        and transfer_matrices_commute.applies(yang_one, yang_three, 4)
        and _multiply(one, other) != _multiply(other, one)
        and not transfer_matrices_commute.applies(yang_one, half_one, 4)
    )


# The Kitaev honeycomb: spins one half on a honeycomb, each bond of one of three kinds, x, y and z,
# coupling only that part of the two spins.

_HONEYCOMB = (
    "Kitaev, Anyons in an exactly solved model and beyond, Ann. Phys. 321, 2 (2006),"
    " arXiv:cond-mat/0506438, section 4, eqs. 32 and 33"
)


def honeycomb_band_square(first, second, couplings):
    """|f(q)|^2, the square of the energy of the free Majorana fermions of the honeycomb with no
    vortex, f(q) = 2 (J_x e^(i q.n1) + J_y e^(i q.n2) + J_z). q.n1 and q.n2 are given as shares of
    a whole turn, so the energy is exact."""
    jx, jy, jz = couplings
    for number in couplings:
        _must_be_plain(number)
    f = 2 * (jx * turn(first) + jy * turn(second) + jz * _one)
    return (f * f.conjugate).re


def _three_bonds(gapless: bool, jx, jy, jz):
    """The couplings are plain numbers and not all of them are zero."""
    for number in (jx, jy, jz):
        _must_be_plain(number)
    return not (jx == 0 and jy == 0 and jz == 0)


@law(when=_three_bonds, source=_HONEYCOMB)
def honeycomb_phase(gapless: bool, jx, jy, jz):
    """Kitaev's honeycomb has no gap exactly where |J_x|, |J_y| and |J_z| make a triangle: none of
    them is more than the other two together.

    The spins split into Majorana fermions that hop in a field that does not move. Its lowest
    energy has no vortex (Lieb), and there the fermions have the energy |f(q)|, which is zero for
    some q exactly when the three couplings, as lengths, can close a triangle. Outside it one
    coupling wins, and the phase is gapped: a toric code. With no coupling at all there is no
    model to speak of, and it is refused.
    """
    a, b, c = abs(jx), abs(jy), abs(jz)
    return gapless == (a <= b + c and b <= a + c and c <= a + b)


_HONEYCOMB_GRID = [exact(k) / 6 for k in range(6)]


@theorem
def kitaev_s_honeycomb_closes_its_gap_inside_the_triangle():
    """With J_x = J_y = J_z the energy is zero at q.n1 = 1/3 and q.n2 = 2/3 of a turn, as Kitaev
    found. At J_z = J_x + J_y, the edge of the triangle, it is zero where both phases are half a
    turn. At J_z = 3 with J_x = J_y = 1 it is nowhere below 2 (J_z - J_x - J_y) on a grid of
    sixths of a turn, and it is 2 at that same place: a gap."""
    equal, edge, apart = (exact(1), exact(1), exact(1)), (1, 1, 2), (1, 1, 3)
    half = exact("1/2")
    gapped = [honeycomb_band_square(a, b, apart) for a in _HONEYCOMB_GRID for b in _HONEYCOMB_GRID]
    return (
        honeycomb_band_square(exact("1/3"), exact("2/3"), equal) == 0
        and honeycomb_band_square(half, half, edge) == 0
        and all(value >= 4 for value in gapped)
        and honeycomb_band_square(half, half, apart) == 4
        and honeycomb_phase(True, *equal)
        and honeycomb_phase(True, *edge)
        and honeycomb_phase(False, *apart)
        and not honeycomb_phase(True, *apart)
        and honeycomb_phase.applies(True, *equal)
        # With no bonds there is no model.
        and not honeycomb_phase.applies(True, 0, 0, 0)
    )
