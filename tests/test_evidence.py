"""What passing claims say they rest on, and when agreement is too weak to count."""

from collections.abc import Callable
from fractions import Fraction
from pathlib import Path

import pytest

from totum import (
    ChemError,
    Quantity,
    agrees,
    amplitude,
    cos,
    exp,
    log,
    measured,
    quantity,
    sin,
    source,
    sqrt,
)
from totum.checking.checker import check, check_file
from totum.cli import main

NONE = (0,) * 7
source("scale-example", "A scale")
HEADER = """from totum import *
G = measured("6.67430(15)e-11 m^3 kg^-1 s^-2", "nist-codata-2022")
"""
WEIGHED = measured("2.00(1)", "scale-example")


def rests_on(claim: str) -> tuple[bool, bool]:
    """Whether a claim rests on measurements, and on agreement."""
    result = check(f"{HEADER}assert {claim}\n")
    assert result.ok, result.problems
    [evidence] = result.evidence
    return evidence.measured, evidence.agreement


@pytest.mark.parametrize(
    ("claim", "expected"),
    [
        ("mass(water) == exact('18.015')", (False, False)),
        ("sqrt(2) < 2", (False, False)),
        ("agrees(1, 1)", (False, False)),
        ("agrees(sqrt(2) ** 2, 2)", (False, True)),
        ("G < quantity('1 m^3 kg^-1 s^-2')", (True, False)),
        ("agrees(G, G)", (True, True)),
        # Finding a difference is not the weak answer, so it is not agreement.
        ("not agrees(G, 2 * G)", (True, False)),
        ("G.most < 1", (True, False)),
        ("amplitude(G / G, 0).probability > 0", (True, False)),
    ],
)
def test_a_claim_says_what_it_rests_on(claim: str, expected: tuple[bool, bool]) -> None:
    assert rests_on(claim) == expected


@pytest.mark.parametrize(
    "work",
    [
        lambda x: x + 1,
        lambda x: 1 - x,
        lambda x: 1 + x,
        lambda x: -x,
        lambda x: abs(-x),
        lambda x: x * 3,
        lambda x: sqrt(2) * x,
        lambda x: sqrt(2) + x,
        lambda x: x * 0,
        lambda x: x**0,
        lambda x: x**-2,
        lambda x: 1 / x,
        lambda x: x / quantity("1 m"),
        lambda x: sqrt(x),
        lambda x: exp(x),
        lambda x: exp(x * 0),
        lambda x: log(x),
        lambda x: sin(x),
        lambda x: cos(x * 0),
        lambda x: cos(x * 10**6),
        lambda x: log(x**0),
        lambda x: sqrt(x**0),
        lambda x: -(x**0) + 1,
        lambda x: 1 / (x**0 * 3),
        lambda x: amplitude(x, 1).probability,
    ],
)
def test_nothing_forgets_that_a_number_was_measured(work: Callable[[Quantity], Quantity]) -> None:
    assert work(WEIGHED).measured
    assert not work(Quantity(Fraction(2), NONE, Fraction(3, 100))).measured


def test_evidence_lists_every_source_a_theorem_rests_on(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    program = tmp_path / "combined.totum.py"
    program.write_text(
        "from totum import *\n"
        "source('test-evidence-source', 'The evidence test reference', year=2026)\n"
        "source('test-evidence-second', 'A second test reference')\n"
        "reading = measured('1.00(1) m', 'test-evidence-source')\n"
        "other = measured('1.00(1) m', 'test-evidence-second')\n"
        "@theorem\n"
        "def bounded_reading():\n"
        "    return reading + other < quantity('3 m')\n"
    )
    result = check_file(program)
    assert result.ok, result.problems
    [theorem] = result.theorems
    assert {one.key for one in theorem.evidence.sources} == {
        "test-evidence-source",
        "test-evidence-second",
    }
    assert main(["--evidence", str(program)]) == 0
    assert capsys.readouterr().out.splitlines()[-2:] == [
        "    source: A second test reference",
        "    source: The evidence test reference 2026",
    ]


def test_evidence_lists_measurement_context_used_by_a_theorem() -> None:
    result = check(
        "from totum import *\n"
        "source('test-evidence-calibration', 'A calibration')\n"
        "reading = measured('1.00(1) m', 'test-evidence-calibration', "
        "temperature=quantity('293 K'), ph=7, sample='gauge A')\n"
        "@theorem\ndef bounded_reading():\n"
        "    return reading < quantity('2 m')\n"
    )
    assert result.ok, result.problems
    [theorem] = result.theorems
    assert {str(context) for context in theorem.evidence.contexts} == {
        "temperature 293 K, pH 7, sample gauge A"
    }
    assert "context: temperature 293 K, pH 7, sample gauge A" in str(theorem.evidence)


def test_the_command_counts_and_lists_the_evidence(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    program = tmp_path / "pull.totum.py"
    program.write_text(
        HEADER
        + "assert 1 + 1 == 2\n\n@theorem\ndef gravity_is_itself():\n    return agrees(G, G)\n"
    )
    assert main(["--evidence", str(program)]) == 0
    assert capsys.readouterr().out == (
        f"{program}: ok (1 assertions, 1 theorems; resting 1 on measurements, 1 on agreement)\n"
        "  assert 1 + 1 == 2: rests on nothing but its own numbers [computed]\n"
        "  theorem 'gravity_is_itself': rests on measurements and agreement [computed, law]\n"
        "    source: CODATA recommended values 2022\n"
    )


def test_agreement_fails_once_the_errors_are_too_wide_to_mean_anything() -> None:
    def about(value: int, error: str) -> Quantity:
        return Quantity(Fraction(value), NONE, Fraction(error))

    assert agrees(about(100, "9"), 105)
    assert agrees(about(100, "4"), about(100, "5"))
    with pytest.raises(ChemError, match=r"100 ± 11 and 105 are too uncertain .* over a tenth"):
        agrees(about(100, "10.6"), 105)
    with pytest.raises(ChemError, match="too uncertain"):
        agrees(about(100, "6"), about(100, "6"))
    with pytest.raises(ChemError, match="too uncertain"):
        agrees(about(0, "1"), about(0, "1"))
    # However wide the errors, numbers that differ are known to differ.
    assert not agrees(about(100, "50"), 200)


def test_a_program_can_say_how_much_uncertainty_it_accepts() -> None:
    rough = Quantity(Fraction(100), NONE, Fraction(30))
    assert agrees(rough, 120, within=31)
    with pytest.raises(ChemError, match="add up to 30, and `within` allows only 20"):
        agrees(rough, 120, within=20)
    assert not agrees(rough, 200, within=20)
    # Zero has no size to compare an error with, so only `within` can set a limit.
    noise = Quantity(Fraction(0), NONE, Fraction(5))
    assert agrees(noise, 0)
    with pytest.raises(ChemError, match="`within` allows only 1"):
        agrees(noise, 0, within=1)
    with pytest.raises(ChemError, match="cannot use `within`: the units are a plain number and m"):
        agrees(rough, 100, within=quantity("1 m"))


REPOSITORY = Path(__file__).parent.parent
REST_ON_MEASURED_TABLES = {
    "src/lib/chemistry/molecules.totum.py": [
        "listed_bonds_add_up_to_measured_molecules",
        "fluorines_share_a_carbon_more_tightly",
        "silicon_and_hydrogen_are_refused",
    ],
    "examples/strange_mixtures.totum.py": ["wrong_about_the_cube", "wrong_about_vinegar"],
    "examples/experiments/glow_of_the_universe.totum.py": [
        "the_sky_has_the_colours_of_a_black_body",
        "nothing_thinned_the_light_out",
        "others_found_the_same_temperature",
    ],
    "src/lib/nuclei/nuclear_matter.totum.py": [
        "neutrons_alone_never_hold_together",
        "one_in_twenty_is_a_proton",
        "prex_2_finds_more_skin_on_lead_than_the_droplet_gives_in_any_matter_that_nuclei_allow",
        "crex_finds_on_calcium_48_the_skin_that_the_droplet_gives",
    ],
    "src/lib/astronomy/neutron_stars.totum.py": [
        "the_force_more_than_doubles_what_neutrons_can_hold",
        "a_heavy_pulsar_rules_out_the_softest_matter",
        "a_heavier_pulsar_asks_for_still_stiffer_matter",
        "a_pulsar_nearby_has_the_size_that_nuclei_foretell",
        "the_waves_of_gw170817_allow_the_stiff_star_of_1_4_suns_and_not_the_soft",
    ],
    "src/lib/astronomy/distances.totum.py": [
        "stars_that_pulse_more_slowly_are_brighter",
        "pulsing_stars_and_eclipses_agree_on_the_next_galaxy",
        "the_universe_grows_faster_and_faster",
    ],
    "examples/experiments/galaxies_that_flee.totum.py": [
        "far_galaxies_flee_faster",
        "the_slope_is_the_one_that_hubble_found",
        "it_was_more_than_six_times_too_steep",
        "the_universe_came_out_younger_than_the_earth",
    ],
    "examples/experiments/first_exoplanet.totum.py": [
        "one_period_stands_out",
        "chance_does_not_make_such_a_wave",
        "the_planet_is_a_giant_next_to_its_star",
        "the_wave_is_not_the_whole_story",
    ],
}


@pytest.mark.parametrize(("program", "names"), REST_ON_MEASURED_TABLES.items())
def test_claims_compared_with_published_tables_say_they_rest_on_measurements(
    program: str, names: list[str]
) -> None:
    """These tables were once entered as exact, which hid that they were measured."""
    result = check_file(REPOSITORY / program)
    assert result.problems == []
    evidence = {theorem.name: theorem.evidence for theorem in result.theorems}
    assert [name for name in names if not evidence[name].measured] == []


def test_the_summary_counts_the_claims_that_rest_on_the_trig_circle(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    program = tmp_path / "circle.totum.py"
    program.write_text(
        "from totum import *\n\n@theorem\ndef the_circle():\n    u = angle('u')\n"
        "    return show(sin(u)**2 + cos(u)**2 == 1)\n"
    )
    assert main([str(program)]) == 0
    assert f"{program}: ok (1 theorems; resting 1 on the trig circle)\n" == capsys.readouterr().out
