"""What the quantum programs of the library refuse, rather than answer wrongly."""

import pytest

from totum import (
    ChemError,
    agrees,
    amplitude,
    exact,
    measured,
    pi,
    quantity,
    source,
    sqrt,
    turn,
    use,
)

HALF = exact("1/2")
NM = quantity("1 nm")


def test_only_a_square_matrix_can_keep_chances() -> None:
    """One row of a unitary matrix times its own dagger is also 1, though it loses a state."""
    m = use("matrices")
    assert not m.unitary(m.Matrix([[1, 0]]))
    assert not m.unitary(m.column(1, 0))
    assert m.unitary(m.identity(2))


@pytest.mark.parametrize("rows", [[[0, -1], [1, 0]], [[0, 1], [0, 0]], [[1, 2]]])
def test_only_what_can_be_measured_has_levels_and_an_average(rows: list[list[int]]) -> None:
    """The first has the values i and -i, and used to be given one near 0 with a tight bound."""
    m = use("matrices")
    matrix = m.Matrix(rows)
    refused = "equal to its own dagger"
    with pytest.raises(ChemError, match=refused):
        m.eigenvalue(matrix, 0, exact("-1/3"), HALF)
    with pytest.raises(ChemError, match=refused):
        m.levels_below(matrix, HALF)
    with pytest.raises(ChemError, match=refused):
        m.average(matrix, m.column(1, 0))


def test_the_average_of_a_beam_counts_how_much_of_it_there_is() -> None:
    """States need not be normalized here: `polarization` follows how much light is left."""
    m = use("matrices")
    assert m.average(m.identity(2), m.column(2, 0)) == 4


def test_a_spin_that_is_not_normalized_has_no_chances() -> None:
    spin, superposition = use("spin"), use("superposition")
    three = {"up": amplitude(3), "down": amplitude(0)}
    with pytest.raises(ChemError, match="chances add up to 9, not 1"):
        spin.measure(three, 0)
    pair = {("up", "down"): amplitude(2), ("down", "up"): amplitude(0)}
    with pytest.raises(ChemError, match="use normalized"):
        spin.correlation(pair, 0, 0)
    assert agrees(spin.measure(superposition.normalized(three), 0)["up"], 1)


@pytest.mark.parametrize(("start", "end"), [(0, 2), (1, 0), (-1, 1)])
def test_a_box_has_no_chances_outside_its_walls(start: int, end: int) -> None:
    with pytest.raises(ChemError, match="between 0 and the width"):
        use("wells").chance_in_box(1, NM, start * NM, end * NM)


def test_a_well_without_a_bottom_has_no_lowest_level() -> None:
    """With x^4 pulling outwards the energy falls forever, so no bound can be proven."""
    with pytest.raises(ChemError, match="no lowest level"):
        use("perturbation").lowest_energy(exact("-1/100"))


def test_a_complex_state_overlaps_itself_with_a_positive_size() -> None:
    state = {0: amplitude(0, 1), 1: amplitude(1, 2)}
    assert use("perturbation").overlap(state, state) == 6


def test_an_exact_complex_state_overlaps_itself_with_a_positive_size() -> None:
    p = use("perturbation")
    state = {0: turn(exact("1/4")), 1: turn(0)}
    assert p.overlap(state, state) == 2
    assert p.mean_energy(state, 0) == 1


def test_the_tables_of_a_search_must_be_symmetric() -> None:
    variation, one = use("variation"), [[exact(1), exact(0)], [exact(0), exact(1)]]
    with pytest.raises(ChemError, match="must be symmetric"):
        variation.lowest_energy([[exact(0), exact(2)], [exact(0), exact(0)]], one)
    root = sqrt(2)
    found = variation.lowest_energy([[exact(0), root], [root * 1, exact(0)]], one)
    assert abs(found + root) < exact("1e-9")


def test_a_wave_in_a_box_must_end_at_the_walls() -> None:
    """One and a half bumps solve the equation inside, but break off at the far wall."""
    schrodinger, calculus = use("schrodinger"), use("calculus")

    def broken(x: object) -> object:
        return calculus.sine(3 * x / 2)  # type: ignore[operator]

    assert schrodinger.stationary(broken, lambda x: 0, exact("9/8"), [(exact("5/7"),)])
    assert not schrodinger.ends_at_walls(broken, [(exact(0),), (pi,)])


def test_a_lone_electron_makes_half_a_bond() -> None:
    conjugation = use("conjugation")
    rows = conjugation.chain(2)
    assert abs(conjugation.bond_order(rows, 1, 0, 1) - HALF) < exact("1e-9")
    assert abs(conjugation.bond_order(rows, 3, 0, 1) - HALF) < exact("1e-9")
    with pytest.raises(ChemError, match="cannot hold 5 electrons"):
        conjugation.bond_order(rows, 5, 0, 1)


def test_the_current_of_two_junctions_falls_as_a_cosine() -> None:
    """A quarter of a step leaves 1 / sqrt(2) of the current, and not its square, a half."""
    metals = use("superconductivity")
    step = metals.flux_quantum
    assert agrees(metals.two_junction_current(step / 4), 1 / sqrt(2))
    assert agrees(metals.two_junction_current(step * 0), 1)


def test_a_level_is_found_even_if_the_search_lands_right_on_it() -> None:
    """Halving -1 to 1 starts at 0, which is a level here, and an entry that hides one."""
    m = use("matrices")
    for matrix, levels in (
        (m.diagonal(exact("-1/2"), 0, HALF), (-HALF, 0, HALF)),
        (m.Matrix([[0, HALF], [HALF, 0]]), (-HALF, HALF)),
    ):
        for k, level in enumerate(levels):
            found = m.eigenvalue(matrix, k, exact(-1), exact(1))
            assert abs(found - level) < exact("1e-6")


@pytest.mark.parametrize("number", [263, 10**18 + 9, 2 * (10**9 + 7) * (10**9 + 9)])
def test_an_exact_root_of_a_large_prime_is_refused_at_once(number: int) -> None:
    with pytest.raises(ChemError, match=r"has a prime over 257 in it, .* use sqrt"):
        use("matrices").root(number)


def test_an_exact_root_is_found_however_large_the_square_in_it() -> None:
    root = use("matrices").root
    assert root(257) ** 2 == 257
    assert root(2 * (10**9 + 7) ** 2) == (10**9 + 7) * root(2)


def test_states_whose_amplitudes_have_units_overlap() -> None:
    """The amplitude of a particle in a place is one over the root of a length."""
    state = {
        "left": amplitude(quantity("0 m"), quantity("3 m")),
        "right": amplitude(quantity("4 m")),
    }
    superposition = use("superposition")
    assert superposition.overlap(state, state) == quantity("25 m^2")
    assert superposition.overlap(state, {"elsewhere": turn(0)}).probability == 0


def test_entries_that_are_both_about_zero_are_held_against_the_whole_matrix() -> None:
    """Alone, nothing says how small their errors should be. Next to a 1 it is clear."""
    m = use("matrices")
    tiny, wide = sqrt(2) ** 2 - 2, measured("0.0(1)", source("test-quantum-a-test", "A test"))
    good = m.Matrix([[1, tiny], [tiny, -1]])
    assert m.same(good, good.dagger) and m.observable(good)
    assert m.same(good * amplitude(0, 1), good * amplitude(0, 1))
    assert not m.same(good, m.Matrix([[1, exact("1e-20")], [tiny, -1]]))
    for vague in (m.Matrix([[1, wide], [wide, -1]]), m.Matrix([[tiny]])):
        with pytest.raises(ChemError, match="too uncertain"):
            m.same(vague, vague)


def test_a_driven_junction_steps_by_whole_flux_quanta_times_the_frequency() -> None:
    """At 70 GHz the second step is twice the first, a step and a half is not a step, and an
    undriven junction has no steps at all."""
    metals = use("superconductivity")
    law, drive = metals.shapiro_steps, quantity("70 GHz")
    first = metals.shapiro_step(1, drive)
    assert law.applies(2 * first, 2, drive)
    assert law(2 * first, 2, drive)
    assert not law(3 * first / 2, 1, drive)
    assert law(-first, -1, drive)
    assert not law.applies(first, 1, quantity("0 Hz"))
    with pytest.raises(ChemError, match="step is a whole number"):
        metals.shapiro_step(exact("3/2"), drive)


@pytest.mark.library_program("bulk/superconductivity")
def test_the_pauli_field_breaks_the_pairs_only_when_there_is_a_gap() -> None:
    """A gap of one meV breaks its pairs near 12 T; twice that field breaks them too, and a
    metal with no gap has no pairs to break."""
    metals = use("superconductivity")
    law, gap = metals.clogston_chandrasekhar_limit, quantity("1 meV")
    field = metals.pauli_field(gap)
    assert quantity("12 T") < field < quantity("12.5 T")
    assert law.applies(field, gap)
    assert law(field, gap)
    assert not law(2 * field, gap)
    assert not law.applies(field, quantity("0 J"))
