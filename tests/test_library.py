import ast
import json
import subprocess
import sys
from copy import deepcopy
from pathlib import Path
from types import SimpleNamespace
from typing import Any, cast

import library_partitions
import pytest
from library_observations import Called, Observations, Tried
from test_law_graph import check_law_graph
from test_law_inventory import check_law_inventory
from test_truth_values import check_truth_value_calls
from test_world import check_ranges, check_reductions

from totum import (
    ChemError,
    Fe,
    H,
    He,
    N,
    O,
    Quantity,
    acetylene,
    agrees,
    ammonia,
    amplitude,
    benzene,
    carbon_monoxide,
    certificates,
    dna,
    ethylene,
    exact,
    formaldehyde,
    hydrogen,
    law,
    markov_chain,
    measured,
    methane,
    nitrogen,
    oxygen,
    pi,
    protein,
    quantity,
    reaction,
    read_smiles,
    source,
    use,
    water,
)
from totum import (
    theorem as check_theorem,
)
from totum.certificates.work import Spent, recording
from totum.checking import library
from totum.checking.checker import _allows_import, check, check_file
from totum.checking.library import LIBRARY, check_once
from totum.cli import main
from totum.numbers.tables import read_csv_table
from totum.prover.witness.book import Book

HEADER = "from totum import *\n"


def test_library_imports_only_the_allowlist() -> None:
    """Check import statements even in functions that the checked cases do not run."""
    root = Path(__file__).resolve().parents[1]
    outside = []
    for folder in ("src/lib", "examples"):
        programs = sorted((root / folder).rglob("*.totum.py"))
        assert programs, folder
        for path in programs:
            for node in ast.walk(ast.parse(path.read_text(encoding="utf-8"), filename=str(path))):
                if isinstance(node, ast.Import):
                    allowed = all(_allows_import(name.name) for name in node.names)
                elif isinstance(node, ast.ImportFrom):
                    allowed = not node.level and _allows_import(
                        node.module or "", tuple(name.name for name in node.names)
                    )
                else:
                    continue
                if not allowed:
                    outside.append(f"{path.relative_to(root)}:{node.lineno}: {ast.unparse(node)}")
    assert not outside, "imports outside the allowlist:\n" + "\n".join(outside)


def test_collection_groups_library_checks_without_running_programs() -> None:
    root = Path(__file__).resolve().parents[1]
    result = subprocess.run(
        [
            sys.executable,
            "-c",
            """
from unittest.mock import patch

import pytest
from totum.checking import library


def refuse(path):
    raise AssertionError(f"test collection checked {path}")


class Collection:
    def pytest_collection_finish(self, session):
        audits = session.items[:4]
        assert all(item.name.startswith("test_library_partition[") for item in audits)
        enzyme_audit = next(
            item for item in audits
            if any(path.name == "enzymes.totum.py"
                   for path in item.callspec.params["library_partition"][1])
        )
        enzyme_spot = next(
            item for item in session.items
            if item.name == "test_every_listed_turnover_is_below_the_diffusion_limit"
        )
        for item in (enzyme_audit, enzyme_spot):
            assert item.get_closest_marker("xdist_group") is not None
        assert enzyme_audit.get_closest_marker("xdist_group").args == (
            enzyme_spot.get_closest_marker("xdist_group").args
        )


with patch.object(library, "check_file", refuse):
    raise SystemExit(pytest.main(["--collect-only", "-qq"], plugins=[Collection()]))
""",
        ],
        cwd=root,
        capture_output=True,
        text=True,
        check=False,
    )
    assert result.returncode == 0, result.stdout + result.stderr


@pytest.mark.library_program(argument="path")
@pytest.mark.parametrize(
    ("path", "names"),
    [
        (
            "bulk/hovering_drops",
            {
                "the_positive_gap_is_unique_and_scales_as_the_square_root_of_radius",
                "the_mass_balance_integrates_to_the_lifetime_at_any_two_radii",
            },
        ),
        ("bulk/viscous_flow", {"uniform_injection_gives_the_mean_load_of_a_round_gap"}),
        ("bulk/diffusion", {"the_cloud_solves_the_diffusion_equation_everywhere"}),
        (
            "bulk/markov_fluctuations",
            {
                "a_switch_replaces_the_old_boltzmann_weight",
                "detailed_balance_preserves_switched_weights",
                "summing_weighted_masses_gives_the_partition_ratio",
                "weighted_paths_telescope",
            },
        ),
        (
            "bulk/settling",
            {
                "every_closed_grid_step_keeps_the_total_amount",
                "divergence_of_the_sector_current_is_the_lamm_rate",
                "the_sharp_front_follows_the_radial_drift",
                "svedberg_mass_follows_from_a_common_mobility",
                "zero_flux_fixes_the_equilibrium_logarithmic_slope",
                "equilibrium_exponent_in_molar_units",
            },
        ),
        (
            "bulk/elasticity",
            {
                "gravity_is_balanced_by_a_stress_gradient",
                "radial_moment_of_a_disk",
                "a_uniform_twist_has_only_tangential_shear",
                "the_rayleigh_cubic_matches_the_squared_secular_equation",
                "plane_wave_momentum_residual_factors",
                "the_rayleigh_cubic_has_one_sub_shear_root",
                "griffith_balances_released_energy_against_two_new_surfaces",
            },
        ),
        (
            "chemistry/kinetics",
            {
                "zero_order_concentration_is_linear",
                "first_and_second_order_concentrations_obey_their_rates",
                "third_order_concentration_obeys_its_rate",
                "a_fixed_partner_gives_the_bimolecular_rate_at_every_time",
            },
        ),
        ("nuclei/decay", {"exponential_decay_has_its_rate_at_every_time"}),
        (
            "cosmos/curved_spacetime",
            {
                "the_metric_gives_the_radial_effective_potential",
                "the_photon_sphere_is_the_only_circular_light_orbit",
                "the_last_stable_orbit_is_at_six_masses",
            },
        ),
        (
            "chemistry/electrochemistry",
            {
                "cell_voltage_falls_as_the_reaction_quotient_rises",
                "cell_voltage_is_zero_exactly_at_equilibrium",
                "one_electron_current_is_zero_exactly_at_nernst_voltage",
            },
        ),
        (
            "bulk/charged_crowds",
            {
                "sheets_conserve_number_momentum_and_energy",
                "smooth_collisionless_flow_preserves_phase_space",
            },
        ),
        (
            "chemistry/electrode_kinetics",
            {"a_tafel_step_multiplies_the_retained_branch_by_the_chosen_factor"},
        ),
        (
            "chemistry/glowing_molecules",
            {
                "first_step_determines_every_arrival_probability",
                "one_step_preserves_kashas_bounds",
                "a_step_exit_is_bounded_by_its_rate_over_the_downward_rate",
                "kashas_budgets_give_the_glow_share",
                "the_same_race_and_all_earlier_rungs_preserve_the_crossing_ratio",
            },
        ),
        ("genetics/dna_melting", {"more_strands_melt_higher"}),
        ("genetics/jukes_cantor", {"transition_probabilities_obey_the_forward_equation"}),
        (
            "life/membrane_transport",
            {
                "gates_stay_between_zero_and_one",
                "ghk_voltage_follows_the_weighted_concentrations",
            },
        ),
        (
            "bulk/statistical_mechanics",
            {
                "the_cold_contour_sum_is_at_most_one_eighth",
                "the_minus_marginals_bound_the_mean_product",
            },
        ),
    ],
)
def test_library_models_have_replayable_universal_proofs(path: str, names: set[str]) -> None:
    result = check_once(LIBRARY / f"{path}.totum.py")
    assert not result.problems
    book = Book()
    for theorem in result.theorems:
        if theorem.name in names:
            assert book.add(theorem), theorem.name
    checked = certificates.check(book.data())
    assert not checked.problems
    assert {name for name, _ in checked.theorems} == names


def test_johnson_nyquist_replays_from_classical_voltage_fluctuations() -> None:
    program = check_once(LIBRARY / "fields" / "noise.totum.py")
    assert not program.problems
    [johnson] = [law for law in program.laws if law.name == "johnson_nyquist"]
    book = Book()
    book.add_law(johnson)
    data = book.data()
    premise, conclusion = data["laws"]
    assert premise["name"] == "classical_voltage_fluctuation"
    assert conclusion["standing"] == "derived"
    assert [index for index, _ in conclusion["uses"]] == [0]
    assert not certificates.check(data).problems

    noise = use("noise")
    boltzmann = use("constants").boltzmann
    resistance, temperature, band = quantity("1 kohm"), quantity("300 K"), quantity("10 kHz")
    variance = 4 * boltzmann * temperature * resistance * band
    assert noise.thermal_noise(resistance, temperature, band) == variance
    assert noise.johnson_nyquist(variance, resistance, temperature, band, band)
    assert not noise.johnson_nyquist(2 * variance, resistance, temperature, band, band)
    with pytest.raises(ChemError, match="highest frequency is so low"):
        noise.johnson_nyquist(variance, resistance, temperature, band, quantity("10 THz"))


def test_fluctuation_laws_cover_empty_and_multistep_reversible_protocols() -> None:
    fluctuation = use("markov_fluctuations")
    identity = markov_chain(((1, 0, 0), (0, 1, 0), (0, 0, 1)))
    mix = markov_chain(
        ((exact("1/2"), exact("1/2"), 0), (exact("1/4"), exact("3/4"), 0), (0, 0, 1))
    )
    weights = ((1, 3, 2), (4, 1, 6), (1, 2, 5), (2, 4, 8))
    chains = (identity, mix, identity)
    assert fluctuation.jarzynski(weights, chains)
    assert fluctuation.crooks(weights, chains, (0, 0, 1, 1))
    assert fluctuation.crooks(weights, chains, (0, 1, 1, 1))
    assert fluctuation.jarzynski((weights[0],), ())
    assert fluctuation.crooks((weights[0],), (), (1,))
    with pytest.raises(ChemError, match="one valid state index per weight row"):
        fluctuation.crooks(weights, chains, (0, 0, 1, 3))


def test_fluctuation_laws_refuse_stationarity_without_detailed_balance() -> None:
    fluctuation = use("markov_fluctuations")
    cycle = markov_chain(((0, 1, 0), (0, 0, 1), (1, 0, 0)))
    weights = ((1, 2, 3), (1, 1, 1))
    cycle.stationary((exact("1/3"),) * 3)
    assert not fluctuation.jarzynski.applies(weights, (cycle,))
    with pytest.raises(ChemError, match="one detailed-balanced Markov step per switch"):
        fluctuation.jarzynski(weights, (cycle,))


def test_a_biased_walk_never_beats_the_uncertainty_relation() -> None:
    fluctuation = use("markov_fluctuations")
    for forward, backward in (("2", "1"), ("1", "5"), ("1000", "1")):
        fast, slow = quantity(f"{forward} s^-1"), quantity(f"{backward} s^-1")
        time = quantity("3 s")
        cost = fluctuation.biased_walk_production(fast, slow) * time
        spread = fluctuation.biased_walk_uncertainty(fast, slow, time)
        assert fluctuation.thermodynamic_uncertainty_relation(cost, spread)


def test_the_uncertainty_relation_refuses_walks_at_rest_and_wrong_units() -> None:
    fluctuation = use("markov_fluctuations")
    rate = quantity("1 s^-1")
    with pytest.raises(ChemError, match="goes nowhere on average"):
        fluctuation.biased_walk_uncertainty(rate, rate, quantity("1 s"))
    with pytest.raises(ChemError, match="the backward rate must be above zero"):
        fluctuation.biased_walk_production(rate, 0 * rate)
    with pytest.raises(ChemError, match="the forward rate must be a quantity per time"):
        fluctuation.biased_walk_production(exact(2), rate)
    with pytest.raises(ChemError, match="the dissipation must be a plain number"):
        fluctuation.thermodynamic_uncertainty_relation(quantity("1 J"), exact(1))


@pytest.mark.xdist_group("library")
@pytest.mark.library_program("biochemistry/enzymes")
def test_an_enzyme_without_a_measured_turnover_gets_no_rate() -> None:
    enzymes = use("enzymes")
    with pytest.raises(ChemError, match=r"no measured turnover.*unlisted"):
        enzymes.turnover("unlisted")


@pytest.mark.library_program("biochemistry/enzymes")
def test_every_listed_turnover_is_below_the_diffusion_limit() -> None:
    enzymes = use("enzymes")
    result = check_once(LIBRARY / "biochemistry" / "enzymes.totum.py")
    assert not result.problems
    [proved] = [
        theorem
        for theorem in result.theorems
        if theorem.name == "every_listed_turnover_is_below_the_diffusion_limit"
    ]
    book = Book()
    assert book.add(proved)
    checked = certificates.check(book.data())
    assert not checked.problems
    [(name, statements)] = checked.theorems
    assert name == proved.name
    assert len(statements) == len(enzymes.turnovers) > 0
    for enzyme, statement in zip(enzymes.turnovers, statements, strict=True):
        assert any(
            line.startswith("so:") and f"({enzyme} kcat)" in line and f"({enzyme} Km)" in line
            for line in statement
        )


@pytest.mark.library_program("biochemistry/enzymes")
def test_every_enzyme_constant_names_its_organism_temperature_and_ph() -> None:
    enzymes = use("enzymes")
    assert enzymes.turnovers
    for name in enzymes.turnovers:
        turnover = enzymes.turnover(name)
        michaelis = enzymes.michaelis_constant(name)
        assert turnover.dimension == quantity("1 s^-1").dimension
        assert michaelis.dimension == quantity("1 mol/L").dimension
        assert turnover.contexts == michaelis.contexts
        for constant in (turnover, michaelis):
            assert constant.measured
            assert constant.sources
            [context] = constant.contexts
            assert context.sample and "Escherichia coli" in context.sample
            assert context.temperature is not None and context.temperature > 0
            assert context.ph is not None


def test_a_chemostat_at_steady_state_grows_at_the_dilution_rate() -> None:
    names = {
        "a_chemostat_at_steady_state_grows_at_the_dilution_rate",
        "growth_is_bounded_by_medium_uptake",
    }
    result = check_file(LIBRARY / "cells" / "cells_growth.totum.py")
    assert not result.problems
    assert not result.unproved
    book = Book()
    for claim in result.theorems:
        if claim.name in names:
            assert book.add(claim), claim.name
    checked = certificates.check(book.data())
    assert not checked.problems
    assert {name for name, _ in checked.theorems} == names


def test_a_fitted_constant_cannot_be_tested_against_the_data_it_was_fitted_to() -> None:
    growth = use("cells_growth")
    cells = LIBRARY / "cells"
    monod = read_csv_table(cells / "growth_monod.csv", "franchini-2015-growth").rows[0]
    pirt = read_csv_table(cells / "growth_pirt.csv", "esquerre-2014-growth").rows[0]
    with pytest.raises(ChemError, match="a fit cannot be tested on data it used"):

        @check_theorem
        def compares_to_calibration_dilution() -> bool:
            predicted = cast(Quantity, growth.monod_growth(quantity("0.54 mg/L")))
            return predicted == monod["chemostat dilution"]

    with pytest.raises(ChemError, match="a fit cannot be tested on data it used"):

        @check_theorem
        def compares_to_training_uptake() -> bool:
            predicted = cast(Quantity, growth.pirt_uptake(pirt["growth"]))
            return predicted == pirt["uptake"]


def test_growth_fits_use_their_stated_ranges() -> None:
    growth = use("cells_growth")
    assert growth.monod_growth(quantity("12 ug/L")) == quantity("0 h^-1")
    assert growth.monod_growth(quantity("0.54 mg/L")) > quantity("0 h^-1")
    with pytest.raises(ChemError, match="at least 12 ug/L"):
        growth.monod_growth(quantity("11 ug/L"))

    assert growth.pirt_uptake(quantity("0.40 h^-1")) > growth.pirt_uptake(quantity("0.10 h^-1"))
    for rate in ("0.09 h^-1", "0.41 h^-1"):
        with pytest.raises(ChemError, match=r"from 0.10 to 0.40 h\^-1"):
            growth.pirt_uptake(quantity(rate))


def test_growth_yield_comparison_uses_independent_measurements() -> None:
    result = check_file(LIBRARY / "cells" / "cells_growth.totum.py")
    assert not result.problems
    [comparison] = [
        claim
        for claim in result.theorems
        if claim.name == "the_carbon_yield_bounds_an_independent_measurement"
    ]
    assert {source.key for source in comparison.evidence.sources} == {
        "folsom-carlson-2015-carbon",
        "sauer-1999-growth",
    }


def test_adenosine_is_conserved_for_every_flux() -> None:
    result = check_file(LIBRARY / "cells" / "cells_metabolism.totum.py")
    assert not result.problems
    assert not result.unproved
    names = {
        "test_adenosine_is_conserved_for_every_flux",
        "nicotinamide_is_conserved_for_every_flux",
        "phosphate_is_conserved_for_every_flux",
        "carbon_is_conserved_by_internal_fluxes",
        "carbon_changes_only_by_exchange",
        "adenosine_changes_by_atp_exchange",
    }
    book = Book()
    for theorem in result.theorems:
        if theorem.name in names:
            assert theorem.evidence.unknowns, theorem.name
            assert book.add(theorem), theorem.name
    checked = certificates.check(book.data())
    assert not checked.problems
    assert {name for name, _ in checked.theorems} == names
    assert any(
        theorem.name == "open_atp_exchange_breaks_adenosine_conservation"
        for theorem in result.theorems
    )


def test_no_single_reaction_spans_the_combined_cofactor_pool() -> None:
    model = use("cells_metabolism").core_network
    pool = [model.species.index(name) for name in ("atp", "adp", "amp", "nad", "nadh")]
    assert all(not all(left[i] or right[i] for i in pool) for left, right in model.reactions)


def test_the_core_network_reuses_the_glycolysis_reactions_of_the_pathways_program() -> None:
    core = use("ecoli_core")
    pathways = use("pathways")
    model = core.core_network
    names = ("HEX1", "PGI", "PFK", "FBA", "TPI", "GAPD", "PGK", "PGM", "ENO", "PYK")
    assert tuple(core.glycolysis_reactions) == names
    for identifier, (step, _) in zip(names, pathways.glycolysis, strict=True):
        assert core.glycolysis_reactions[identifier] is step
        left, right = model.reactions[core.reaction_ids.index(identifier)]
        for counts, side in ((left, step.reactants), (right, step.products)):
            assert {
                species: n for species, n in zip(model.composition, counts, strict=True) if n
            } == side.amounts


def test_the_core_network_cites_every_reaction_and_exchange() -> None:
    core = use("ecoli_core")
    model = core.core_network
    assert len(model.species) == 73
    assert len(model.exchange_columns) == 20
    assert len(core.reaction_ids) == len(model.reactions) == 135
    assert sum(not name.endswith("_reverse") for name in core.reaction_ids) == 96
    assert len(set(core.reaction_ids)) == len(core.reaction_ids)
    assert set(core.reaction_sources) == set(core.reaction_ids)
    for identifier, sources in core.reaction_sources.items():
        assert sources, identifier
        reaction_id = identifier.removesuffix("_reverse")
        source_id = "FORt" if reaction_id == "FORti" else reaction_id
        source_model = "iML1515" if reaction_id in {"HEX1", "GLCt2pp"} else "e_coli_core"
        assert f"https://biggdata.ucsd.edu/models/{source_model}/reactions/{source_id}" in sources
    for index, entry in model.exchange_columns:
        assert core.reaction_ids[index] == "EX_" + entry.species


def test_the_core_network_proofs_replay_from_certificates() -> None:
    result = check_once(LIBRARY / "cells" / "ecoli_core.totum.py")
    assert not result.problems
    assert not result.unproved
    names = {
        "adenylates_are_conserved",
        "aerobic_glucose_biomass_requires_five_model_genes",
        "nicotinamide_cofactors_are_conserved",
        "carbon_moves_only_through_exchanges",
        "phosphorus_moves_only_through_exchanges",
        "lactate_yield_is_at_most_two_per_glucose",
        "the_nitrogen_free_medium_cannot_supply_glutamate",
    }
    book = Book()
    for theorem in result.theorems:
        if theorem.name in names:
            assert book.add(theorem), theorem.name
    checked = certificates.check(book.data())
    assert not checked.problems
    assert {name for name, _ in checked.theorems} == names


@pytest.mark.library_program("earth/rotating_flow")
def test_the_equator_has_no_geostrophic_balance() -> None:
    """At the equator f is zero, and dividing by it would invent a wind out of nothing."""
    flow = use("rotating_flow")
    assert flow.coriolis_parameter(flow.earth_spin, 0 * pi) == quantity("0 s^-1")
    with pytest.raises(ChemError, match="the turning must be above zero"):
        flow.geostrophic_speed(quantity("1e-3 Pa/m"), quantity("1 kg m^-3"), quantity("0 s^-1"))
    with pytest.raises(ChemError, match="the turning must be above zero"):
        flow.rossby_number(quantity("10 m/s"), quantity("0 s^-1"), quantity("1e6 m"))
    with pytest.raises(ChemError, match="the turning must be above zero"):
        flow.thermal_wind_shear(quantity("1e-5 K/m"), quantity("273 K"), quantity("0 s^-1"))


@pytest.mark.library_program("earth/rotating_flow")
def test_a_southern_latitude_turns_the_other_way_and_is_refused_as_a_range() -> None:
    """f is negative south of the equator, where the balance runs the other way round.

    The laws here are written for a positive f, so the southern hemisphere is outside their range
    rather than silently mirrored.
    """
    flow = use("rotating_flow")
    south = flow.coriolis_parameter(flow.earth_spin, -pi / 4)
    assert south < quantity("0 s^-1")
    gradient, density = quantity("1e-3 Pa/m"), quantity("1 kg m^-3")
    assert not flow.geostrophic_balance.applies(quantity("10 m/s"), gradient, density, south)
    with pytest.raises(ChemError, match="the turning must be above zero"):
        flow.geostrophic_speed(gradient, density, south)


@pytest.mark.library_program("earth/rotating_flow")
def test_the_balanced_wind_and_the_rossby_number_need_real_quantities() -> None:
    flow = use("rotating_flow")
    turning = quantity("1.0313e-4 s^-1")
    with pytest.raises(ChemError, match="the pressure gradient must be above zero"):
        flow.geostrophic_speed(quantity("-1e-3 Pa/m"), quantity("1 kg m^-3"), turning)
    with pytest.raises(ChemError, match="the density must be above zero"):
        flow.geostrophic_speed(quantity("1e-3 Pa/m"), quantity("0 kg m^-3"), turning)
    with pytest.raises(ChemError, match="the length must be above zero"):
        flow.rossby_number(quantity("10 m/s"), turning, quantity("0 m"))
    with pytest.raises(ChemError, match="the temperature must be above zero"):
        flow.thermal_wind_shear(quantity("1e-5 K/m"), quantity("0 K"), turning)


def test_one_layer_greenhouse_at_most_doubles_t4() -> None:
    result = check_file(LIBRARY / "earth" / "greenhouse.totum.py")
    assert not result.problems
    [proved] = [
        theorem
        for theorem in result.theorems
        if theorem.name == "one_layer_greenhouse_at_most_doubles_t4"
    ]
    book = Book()
    assert book.add(proved), "the one-layer bound must have a proof for every case"
    checked = certificates.check(book.data())
    assert not checked.problems
    [(name, statements)] = checked.theorems
    assert name == proved.name

    given_range = "given: emission >= 0 and absorptivity >= 0 and -absorptivity + 1 >= 0"
    # Replay the two nonnegative gaps, ground minus emission and twice emission minus ground.
    assert [
        given_range,
        "so: (1/2) * emission * absorptivity * (1 / (-(1/2) * absorptivity + 1)) >= 0",
    ] in statements
    assert [
        given_range,
        "so: -emission * absorptivity * (1 / (-(1/2) * absorptivity + 1))"
        " + emission * (1 / (-(1/2) * absorptivity + 1)) >= 0",
    ] in statements


def test_a_gene_sequence_reaches_its_reaction_through_translation(
    capsys: pytest.CaptureFixture[str],
) -> None:
    path = LIBRARY / "cells" / "cells_gene_reactions.totum.py"
    result = check_once(path)
    assert not result.problems
    [proved] = [
        theorem
        for theorem in result.theorems
        if theorem.name == "the_adh1_gene_enables_ethanol_oxidation"
    ]
    book = Book()
    assert book.add(proved, str(path))
    data = book.data()
    checked = certificates.check(data)
    assert not checked.problems
    [(name, [steps])] = checked.theorems
    assert name == proved.name
    assert any(step.startswith("exact translation: ") for step in steps)
    assert any(step.startswith("exact Boolean rule: ") and "enabled" in step for step in steps)
    assert any(step.startswith("cited: 'Saccharomyces cerevisiae") for step in steps)

    assert main(["--certified", "--evidence", str(path)]) == 0
    output = capsys.readouterr().out
    assert "[certified]" in output
    assert "exact translation: the 'ADH1' coding sequence ATGTCTATC" in output
    assert "exact Boolean rule:" in output
    assert "cited: 'Saccharomyces cerevisiae" in output

    for index, changed, reason in (
        (1, "M", "translation differs"),
        (2, "", "give the citation of each protein's function"),
    ):
        tampered = deepcopy(data)
        [entry] = tampered["statements"][0]["gene_reaction"]["genes"].values()
        entry[index] = changed
        [problem] = certificates.check(tampered).problems
        assert reason in problem

    tampered = deepcopy(data)
    tampered["statements"][0]["gene_reaction"]["enabled"] = False
    [problem] = certificates.check(tampered).problems
    assert "Boolean gene rule gives a different result" in problem


def test_a_made_up_genetic_code_and_gene_do_not_read_as_adh1() -> None:
    """Every codon read as alanine, with a gene CCCGGGTAA and a protein MA, once gave the words
    of the real ADH1 certificate, which say nothing of the code, the gene, or the protein."""
    path = LIBRARY / "cells" / "cells_gene_reactions.totum.py"
    result = check_once(path)
    [proved] = [t for t in result.theorems if t.name == "the_adh1_gene_enables_ethanol_oxidation"]
    book = Book()
    assert book.add(proved, str(path))
    honest = json.loads(json.dumps(book.data()))
    forged = deepcopy(honest)
    gene = forged["statements"][0]["gene_reaction"]
    gene["code"] = dict.fromkeys(gene["code"], "A") | {"TAA": "*"}
    gene["starts"] = ["CCC"]
    [entry] = gene["genes"].values()
    entry[:2] = ["CCCGGGTAA", "MA"]
    [(_, [real])] = certificates.check(honest).theorems
    [(_, [made_up])] = certificates.check(forged).theorems
    assert real != made_up
    standard = "FFLLSSSSYY**CC*WLLLLPPPPHHQQRRRRIIIMTTTTNNKKSSRRVVVVAAAADDEEGGGG"
    assert any(standard in line for line in real)
    cells = use("cells_gene_reactions")
    assert any(str(cells.adh1_gene) in line for line in real)
    assert any(str(cells.adh1) in line for line in real)


def test_a_protein_with_no_cited_function_is_refused() -> None:
    cells, code = use("cells_gene_reactions"), use("genetic_code")
    make_water = reaction(2 * hydrogen + oxygen >> 2 * water)
    with pytest.raises(ChemError, match="source"):
        cells.catalyses(protein("MA"), make_water, organism="Test organism")
    with pytest.raises(ChemError, match="source"):
        cells.catalyses(protein("MA"), make_water, organism="Test organism", source="  ")
    with pytest.raises(ChemError, match="no cited function"):
        cells.reaction_enabled(make_water, (("a",),), {"a": dna("ATGGCTTAA")}, {}, code.standard)
    with pytest.raises(ChemError, match="no cited function"):
        cells.reaction_enabled(make_water, (("a",),), {}, {}, code.standard)


def test_an_either_or_gene_rule_still_enables_its_reaction_when_one_gene_is_removed() -> None:
    cells, code = use("cells_gene_reactions"), use("genetic_code")
    make_water = reaction(2 * hydrogen + oxygen >> 2 * water)
    # Synthetic annotations exercise the rule, without asserting catalysis in a real organism.
    example = source("synthetic-gene-reaction", "Synthetic gene-reaction fixture")
    annotations = {
        gene: cells.catalyses(protein(chain), make_water, organism="Test organism", source=example)
        for gene, chain in {"a": "MA", "b": "MK", "c": "MG"}.items()
    }
    sequences = {
        "a": dna("TTGGCTTAA"),  # The standard code reads the start as methionine.
        "b": dna("ATGAAATAA"),
        "c": dna("ATGGGTTAA"),
    }
    for rule, present_sets, result in (
        ((("a",), ("b",)), (("a", "b"), ("a",), ("b",)), True),
        ((("a",), ("b",)), ((),), False),
        ((("a", "b"), ("c",)), (("a", "b"), ("c",)), True),
        ((("a", "b"), ("c",)), (("a",), ("b",)), False),
    ):
        for present in present_sets:
            assert (
                cells.reaction_enabled(
                    make_water,
                    rule,
                    {gene: sequences[gene] for gene in present},
                    annotations,
                    code.standard,
                )
                is result
            )


def test_gene_reaction_rules_refuse_a_sequence_that_disagrees_with_its_annotation() -> None:
    cells, code = use("cells_gene_reactions"), use("genetic_code")
    make_water = reaction(2 * hydrogen + oxygen >> 2 * water)
    annotation = cells.catalyses(
        protein("MA"), make_water, organism="Test organism", source="Synthetic fixture"
    )
    # This gene spells MG even though its annotation is for MA.
    with pytest.raises(ChemError, match=r"encodes|spell|translat"):
        cells.reaction_enabled(
            make_water, (("a",),), {"a": dna("ATGGGTTAA")}, {"a": annotation}, code.standard
        )


def test_gene_reaction_rules_refuse_annotations_from_different_organisms() -> None:
    cells, code = use("cells_gene_reactions"), use("genetic_code")
    make_water = reaction(2 * hydrogen + oxygen >> 2 * water)
    annotations = {
        gene: cells.catalyses(
            protein("MA"), make_water, organism=organism, source="Synthetic fixture"
        )
        for gene, organism in {"a": "First test organism", "b": "Second test organism"}.items()
    }
    with pytest.raises(ChemError, match="organism"):
        cells.reaction_enabled(make_water, (("a", "b"),), {}, annotations, code.standard)


def test_zero_profile_times_still_give_each_partition_a_library_root(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    paths = tuple(tmp_path / f"{name}.totum.py" for name in ("one", "two"))
    for path in paths:
        path.touch()
    profile = tmp_path / "profile.json"
    profile.write_text(json.dumps({path.name: {"seconds": 0} for path in paths}))
    monkeypatch.setattr(library_partitions, "LIBRARY", tmp_path)

    assert library_partitions.library_partitions(profile, len(paths)) == tuple(
        ((path,), 0.0) for path in paths
    )


def test_library_partitions_keep_every_file_even_when_basenames_match(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    paths = tuple(tmp_path / layer / "same.totum.py" for layer in ("one", "two"))
    for path in paths:
        path.parent.mkdir()
        path.touch()
    profile = tmp_path / "profile.json"
    profile.write_text("{}")
    monkeypatch.setattr(library_partitions, "LIBRARY", tmp_path)

    assert library_partitions.library_partitions(profile, 2) == tuple(
        ((path,), 1.0) for path in paths
    )


def test_library_partitions_count_shared_dependencies_once_per_worker(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    profile = tmp_path / "profile.json"
    sources = {"heavy": "", "left": 'use("heavy")', "right": 'use("heavy")', "other": ""}
    for name, code in sources.items():
        (tmp_path / f"{name}.totum.py").write_text(code)
    profile.write_text(
        json.dumps(
            {
                f"{name}.totum.py": {"seconds": seconds}
                for name, seconds in (("heavy", 10), ("left", 2), ("right", 2), ("other", 9))
            }
        )
    )
    monkeypatch.setattr(library_partitions, "LIBRARY", tmp_path)

    parts = library_partitions.library_partitions(profile, 2)
    assert [({path.name for path in roots}, seconds) for roots, seconds in parts] == [
        ({"heavy.totum.py", "left.totum.py", "right.totum.py"}, 14.0),
        ({"other.totum.py"}, 9.0),
    ]


def test_library_observations_combine_range_sides_across_workers() -> None:
    first, second = Observations(), Observations()
    probes = {("formula", "apply", f"arg{i}") for i in range(501)}
    first.record(0, {("/checkout/formula.totum.py", "form"): {True}}, probes)
    second.record(1, {("/other/formula.totum.py", "form"): {False}}, probes)
    expected = {("formula", "form")}
    with pytest.raises(AssertionError, match="missing library range cases"):
        first.verify({0}, expected)

    first.merge(json.loads(json.dumps(second.data())))
    first.verify({0, 1}, expected)


def assert_margin(spent: list[Spent]) -> None:
    """The margin gate of ADR 129: no honest statement or law comes within ten times of what it
    may spend, so that a charge added later, or a machine slower than this one, refuses none."""
    near = [one for one in spent if 10 * one.units > one.allowance]
    assert spent and not near, near[:5]


def test_library_partition(
    library_partition: tuple[int, tuple[Path, ...]],
    tried_by_the_library: Tried,
    called_by_the_library: Called,
    library_observations: Observations,
    capsys: pytest.CaptureFixture[str],
    tmp_path: Path,
) -> None:
    """Check every root's claims, replay its proofs, and audit the checked declarations, and that
    each statement checked spends at most a tenth of its allowance (ADR 129)."""
    part, roots = library_partition
    proofs = tmp_path / "proofs.json"
    with recording() as spent:
        assert main(["--no-sorry", "--proofs", str(proofs), *map(str, roots)]) == 0
    assert_margin(spent)
    printed = capsys.readouterr().out.splitlines()
    assert all(any(line.startswith(f"{root}: ok (") for line in printed) for root in roots)
    assert any(line.startswith(f"{proofs}: ok (") and "checked again" in line for line in printed)
    for root in roots:
        result = check_once(root)
        assert result.theorems, root.name
        assert not result.outside_imports, (root, sorted(result.outside_imports))

    check_ranges(roots)
    check_reductions(roots)
    check_law_graph(roots)
    check_law_inventory(roots)
    library_observations.record(
        part, tried_by_the_library, check_truth_value_calls(called_by_the_library)
    )


@pytest.mark.parametrize(
    ("program", "claims"),
    [
        (
            "epidemics",
            {
                "sir_infections_rise_above_threshold",
                "sir_infections_do_not_rise_at_or_below_threshold",
                "sir_keeps_its_logarithmic_quantity",
            },
        ),
        (
            "populations",
            {
                "logistic_growth_stays_between_zero_and_capacity",
                "logistic_growth_approaches_capacity",
                "lotka_volterra_keeps_its_logarithmic_quantity",
                "hardy_weinberg_after_one_generation",
            },
        ),
    ],
)
def test_life_models_have_replayable_proofs_for_every_case(program: str, claims: set[str]) -> None:
    result = check_file(LIBRARY / "life" / f"{program}.totum.py")
    assert not result.problems
    assert not result.left_out
    by_name = {proved.name: proved for proved in result.theorems}
    assert claims <= by_name.keys()
    book = Book()
    for name in sorted(claims):
        assert book.add(by_name[name]), name
    data = book.data()
    assert not certificates.check(data).problems
    if program == "populations":
        [convergence] = [
            theorem
            for theorem in data["theorems"]
            if theorem["name"] == "logistic_growth_approaches_capacity"
        ]
        [statement] = convergence["shows"]
        assert data["statements"][statement]["rule"] == "settles_at"


@pytest.mark.parametrize(
    ("program", "name", "rate", "coefficients"),
    [
        ("epidemics", "sir_susceptible_rate", -1, 2),
        ("epidemics", "sir_infectious_rate", 0, 2),
        ("epidemics", "sir_removed_rate", 1, 2),
        ("populations", "lotka_volterra_prey_rate", 0, 4),
        ("populations", "lotka_volterra_predator_rate", 0, 4),
    ],
)
def test_life_rate_laws_reject_coefficients_with_wrong_units(
    program: str, name: str, rate: int, coefficients: int
) -> None:
    law_ = getattr(use(program), name)
    wrong_unit = quantity("1 m")
    with pytest.raises(ChemError, match=r"holds when: .*inverse-time"):
        law_(rate * wrong_unit, 1, 1, *([wrong_unit] * coefficients))


def test_use_shares_what_a_program_defines() -> None:
    conservation = use("conservation")
    assert "atoms_are_conserved" in vars(conservation)
    assert not any(name.startswith("_") for name in vars(conservation))
    assert use("conservation") is conservation


def test_first_order_transition_weight_resolves_the_resonant_peak() -> None:
    perturbation = use("perturbation")
    hbar = quantity("1 J s")
    time = quantity("2 s")
    link = quantity("0.01 J")
    resonance = perturbation.transition_weight(link, quantity("0 J"), time, hbar)
    assert resonance == exact("0.0004")
    assert perturbation.transition_weight(link, link, 0 * time, hbar) == 0
    for duration in (time, 0 * time):
        with pytest.raises(ChemError, match="link times duration must have the units of hbar"):
            perturbation.transition_weight(quantity("1 kg"), 0 * link, duration, hbar)
    test_input = source("test-resonance-detuning", "Synthetic detuning for the resonance test")
    detuning = measured("0.00(1) J", test_input)
    peak = perturbation.transition_weight(link, detuning, time, hbar)
    assert peak.measured and agrees(peak, resonance)
    for sign in (-1, 1):
        detuning = sign * pi * hbar / time
        assert agrees(
            perturbation.transition_weight(link, detuning, time, hbar),
            4 * resonance / pi**2,
        )


@pytest.mark.library_program("quantum/driven_atoms")
def test_driven_atoms_use_angular_scattering_width_and_ordinary_ramsey_width() -> None:
    atoms = use("driven_atoms")
    drive = quantity("2 s^-1")
    decay = quantity("2 s^-1")
    assert atoms.scattering_rate(drive, quantity("0 Hz"), decay) == decay / 3
    assert atoms.optical_bloch(exact("1/4"), exact("-1/3"), exact("1/2"), drive, -drive, decay)
    assert atoms.steady_scattering(drive, quantity("0 Hz"), decay)
    assert atoms.power_broadening(drive, decay)
    assert atoms.optical_bloch(exact("1/4"), exact("1/3"), exact("1/2"), drive, -drive, decay)
    assert atoms.ramsey_width(quantity("2 s")) == quantity("0.25 Hz")
    assert atoms.ramsey_fringe(exact("1/2"), quantity("-0.125 Hz"), quantity("2 s"))
    with pytest.raises(ChemError, match=r"power_broadening.*nonzero"):
        atoms.power_broadening(drive * 0, decay)
    with pytest.raises(ChemError, match=r"light_shift.*nonzero"):
        atoms.light_shift(drive, drive * 0)
    with pytest.raises(ChemError, match=r"ramsey_linewidth.*positive"):
        atoms.ramsey_linewidth(quantity("0.25 Hz"), quantity("0 s"))


@pytest.mark.library_program("quantum/driven_atoms")
def test_the_light_shift_bound_handles_weak_and_uncertain_drives() -> None:
    atoms = use("driven_atoms")
    assert atoms.light_shift(exact("1e-30"), exact(2))
    fixture = source("synthetic-light-shift-input", "Synthetic light-shift input")
    assert atoms.light_shift(measured("1.00(1)", fixture), exact(2))


def test_chemical_conservation_laws_explain_their_model_domain() -> None:
    conservation = use("conservation")

    assert all(
        law.always
        for law in (
            conservation.atoms_are_conserved,
            conservation.charge_is_conserved,
            conservation.mass_is_conserved,
        )
    )


@pytest.mark.library_program("astronomy/neutron_stars")
def test_vacuum_braking_index_replays_from_magnetic_dipole_radiation() -> None:
    program = check_once(LIBRARY / "astronomy" / "neutron_stars.totum.py")
    assert not program.problems
    laws = {found.name: found for found in program.laws}
    braking = laws["vacuum_dipole_braking_index"]
    book = Book()
    book.add_law(braking)
    data = book.data()
    radiation, spin_down, index = data["laws"]
    assert radiation["name"] == "magnetic_dipole_radiation"
    assert radiation["standing"] == "core"
    assert spin_down["name"] == "vacuum_dipole_spin_down"
    assert index["name"] == braking.name
    assert [premise for premise, _ in spin_down["uses"]] == [0]
    assert [premise for premise, _ in index["uses"]] == [1]
    assert all(item["standing"] == "derived" and item["proof"] for item in (spin_down, index))
    assert not certificates.check(data).problems
    comparison = next(
        theorem
        for theorem in program.theorems
        if theorem.name == "the_crab_has_a_lower_braking_index_than_a_vacuum_dipole"
    )
    assert comparison.evidence.measured


def test_guided_wave_laws_check_ranges_and_replay_line_derivations(
    capsys: pytest.CaptureFixture[str], tmp_path: Path
) -> None:
    proofs = tmp_path / "guided-wave-proofs.json"
    program = LIBRARY / "fields" / "guided_waves.totum.py"
    assert main(["--no-sorry", "--proofs", str(proofs), str(program)]) == 0
    assert any(
        line.startswith(f"{proofs}: ok (") and "checked again" in line
        for line in capsys.readouterr().out.splitlines()
    )

    proof_data = json.loads(proofs.read_text(encoding="utf-8"))
    derived = {
        item["name"]
        for item in proof_data["laws"]
        if item["standing"] == "derived" and item["proof"]
    }
    assert {
        "characteristic_impedance",
        "propagation_speed",
        "reflection_coefficient",
        "quarter_wave_transformer",
    } <= derived
    rechecked = {item["name"] for item in proof_data["theorems"]}
    assert {
        "lossless_line_harmonics_obey_both_telegrapher_equations",
        "the_standing_wave_has_two_extremes",
        "the_gaussian_envelope_solves_the_paraxial_equation",
        "the_lumped_lc_matrix_converges_to_the_line_matrix",
    } <= rechecked

    ohm = use("circuits").ohm
    ohm_case = (quantity("4 V"), quantity("2 A"), quantity("2 ohm"))
    flat = quantity("0 ohm/A")
    assert ohm(*ohm_case, flat)
    assert not ohm(quantity("5 V"), *ohm_case[1:], flat)
    with pytest.raises(ChemError, match="'ohm' does not cover this case"):
        ohm(*ohm_case, quantity("1 ohm/A"))
    with pytest.raises(ChemError, match="the argument for V has the wrong unit"):
        ohm(4, 2, 2, flat)

    waves = use("guided_waves")
    inductance, capacitance = quantity("4 H/m"), quantity("1 F/m")
    impedance, speed = quantity("2 ohm"), quantity("0.5 m/s")

    assert waves.characteristic_impedance(impedance, inductance, capacitance)
    assert not waves.characteristic_impedance(2 * impedance, inductance, capacitance)
    assert waves.propagation_speed(speed, inductance, capacitance)
    assert not waves.propagation_speed.applies(speed, inductance, 0 * capacitance)
    with pytest.raises(ChemError, match="'propagation_speed' does not cover this case"):
        waves.propagation_speed(speed, inductance, 0 * capacitance)
    assert waves.reflection_coefficient(exact("1/3"), impedance, 2 * impedance)
    assert not waves.reflection_coefficient(exact("-1/3"), impedance, 2 * impedance)
    assert waves.standing_wave_ratio(2, exact("-1/3"))
    assert not waves.standing_wave_ratio.applies(2, 1)

    frequency, width = quantity("149896229 Hz"), quantity("1 m")
    args = (frequency, width, width, 1, 0)
    assert waves.rectangular_cutoff(*args, "TE")
    assert not waves.rectangular_cutoff.applies(*args, "TM")
    assert not waves.rectangular_cutoff.applies(frequency, width, width, True, 0, "TE")
    assert not waves.rectangular_cutoff.applies(width, width, width, 1, 0, "TE")
    assert not waves.cavity_mode.applies(frequency, width, width, frequency, 1, 1, 0)
    assert not waves.short_line_lc.applies(width, frequency, capacitance, inductance)
    assert not waves.standing_wave_ratio.applies(2, width)
    assert not waves.gaussian_beam.applies(
        width, width, 0, amplitude(1), width, width, 0 * width, 0 * width, 0 * frequency
    )
    assert not waves.gaussian_beam.applies(
        width, width, 0, 1, width, width, 0 * width, 0 * width, 0 * width
    )

    tiny_section = (
        quantity("1e-20 m"),
        quantity("1 GHz"),
        quantity("250 nH/m"),
        quantity("100 pF/m"),
    )
    assert waves.short_line_lc.applies(*tiny_section)
    assert waves.short_line_lc(*tiny_section)

    section = (quantity("3 mm"), *tiny_section[1:])
    reduction = waves.lumped_lc_coefficient
    assert reduction.gap(*section, (0, 0)) > exact("0.004")
    assert reduction.gap(*section, (0, 1)) < exact("0.002")
    assert not reduction.applies(*section, (0, 2))
    assert not waves.short_line_lc.applies(2 * section[0], *section[1:])


def test_use_finds_a_program_beside_the_caller(tmp_path: Path) -> None:
    (tmp_path / "local_numbers.totum.py").write_text("answer = 42\n")
    program = tmp_path / "main.totum.py"
    program.write_text(
        HEADER
        + "local = use('local_numbers')\n\n@theorem\ndef loads():\n    return local.answer == 42\n"
    )
    assert check_file(program).ok


def test_a_local_program_cannot_hide_a_library_program(tmp_path: Path) -> None:
    (tmp_path / "counting.totum.py").write_text("answer = 42\n")
    program = tmp_path / "main.totum.py"
    program.write_text(HEADER + "use('counting')\n")

    [problem] = check_file(program).problems
    assert "cannot hide the library program 'counting'" in problem.message
    assert "rename the local program" in problem.message


def test_one_run_checks_each_program_once(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    (tmp_path / "shared.totum.py").write_text("print('checking')\nanswer = 42\n")
    for name in ("a", "z"):
        (tmp_path / f"{name}.totum.py").write_text(
            HEADER + "shared = use('shared')\nassert shared.answer == 42\n"
        )
    assert main([str(tmp_path)]) == 0
    assert capsys.readouterr().out.count("checking") == 1


def test_program_timing_excludes_checks_of_its_dependencies(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    child = tmp_path / "timing_child.totum.py"
    parent = tmp_path / "timing_parent.totum.py"
    child.write_text(HEADER + "assert 1 == 1\n")
    parent.write_text(HEADER + "use('timing_child')\nassert 1 == 1\n")
    clock = iter((0.0, 2.0, 7.0, 10.0))
    monkeypatch.setattr(library, "perf_counter", lambda: next(clock))
    assert check_once(parent).ok
    assert library._check_seconds[parent] == 5.0
    assert library._check_seconds[child] == 5.0


def test_the_check_profile_records_resolved_uses_even_when_they_are_cached(
    tmp_path: Path,
) -> None:
    third = tmp_path / "profile_leaf.totum.py"
    second = tmp_path / "profile_intermediate.totum.py"
    first = tmp_path / "profile_root.totum.py"
    third.write_text("assert 1 == 1\n")
    second.write_text("use('profile_leaf')\nassert 2 == 2\n")
    first.write_text("use('profile_intermediate')\nassert 3 == 3\n")

    assert check_once(third).ok
    assert check_once(first).ok
    assert library._check_dependencies[first] == {second}
    assert library._check_dependencies[second] == {third}
    assert library._check_dependencies[third] == set()


def test_each_run_looks_at_every_program_afresh(tmp_path: Path) -> None:
    """Fixing a program must also fix the programs that use it, even if they did not change."""
    (tmp_path / "dep.totum.py").write_text("assert 1 == 2\n")
    (tmp_path / "top.totum.py").write_text(HEADER + "use('dep')\n")
    assert main([str(tmp_path / "top.totum.py")]) == 1
    (tmp_path / "dep.totum.py").write_text("assert 1 == 1\n")
    assert main([str(tmp_path / "top.totum.py")]) == 0


def test_a_run_checks_the_library_again_only_if_a_file_of_it_changed(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(library, "LIBRARY", tmp_path / "lib")
    monkeypatch.setattr(library, "_library_files", {})
    monkeypatch.setattr(library, "_checked", {})
    (tmp_path / "lib").mkdir()
    (tmp_path / "lib/dep.totum.py").write_text("print('dep')\nassert 1 == 1\n")
    (tmp_path / "lib/law.totum.py").write_text(HEADER + "print('law')\nuse('dep')\n")
    (tmp_path / "top.totum.py").write_text(HEADER + "print('top')\nuse('law')\n")

    def checked() -> list[str]:
        main([str(tmp_path / "top.totum.py")])
        return [line for line in capsys.readouterr().out.splitlines() if ":" not in line]

    assert checked() == ["top", "law", "dep"]
    assert checked() == ["top"]
    # What uses a program that changed is checked again too, though its own file is the same.
    (tmp_path / "lib/dep.totum.py").write_text("print('dep')\nassert 1 == 2\n")
    assert checked() == ["top", "law", "dep"]
    (tmp_path / "lib/dep.totum.py").unlink()
    assert checked() == ["top", "law"]


def test_a_program_that_cannot_be_read_does_not_stop_the_others(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    for name in ("a", "b"):
        (tmp_path / f"{name}.totum.py").write_text("assert 1 == 1\n")
    read_text = Path.read_text

    def read(path: Path, encoding: str | None = None) -> str:
        if path.name == "a.totum.py":
            raise PermissionError("locked")
        return read_text(path, encoding)

    monkeypatch.setattr(Path, "read_text", read)
    assert main([str(tmp_path)]) == 1
    shown = capsys.readouterr()
    assert "a.totum.py:1: error: cannot read this file: locked" in shown.err
    assert "b.totum.py: ok" in shown.out


def test_use_explains_failure(tmp_path: Path) -> None:
    (tmp_path / "bad.totum.py").write_text(HEADER + "Xx\n")
    (tmp_path / "a.totum.py").write_text(HEADER + "use('b')\n")
    (tmp_path / "b.totum.py").write_text(HEADER + "use('a')\n")
    program = tmp_path / "main.totum.py"

    program.write_text(HEADER + "use('bad')\n")
    [problem] = check_file(program).problems
    assert problem.line == 2
    assert "bad.totum.py:2: NameError: name 'Xx' is not defined" in problem.message

    program.write_text(HEADER + "use('a')\n")
    [problem] = check_file(program).problems
    assert "in a circle: a.totum.py -> b.totum.py -> a.totum.py" in problem.message

    with pytest.raises(ChemError, match=r"cannot find 'nowhere\.totum\.py'"):
        use("nowhere")


def test_use_names_the_new_suffix_for_a_program_that_still_has_the_old_one(
    tmp_path: Path,
) -> None:
    (tmp_path / "old_numbers.chem.py").write_text(HEADER)
    program = tmp_path / "main.totum.py"
    program.write_text(HEADER + "use('old_numbers')\n")
    [problem] = check_file(program).problems
    rename = (
        "programs end in '.totum.py' now: rename 'old_numbers.chem.py' to 'old_numbers.totum.py'"
    )
    assert rename in problem.message


def test_a_law_refuses_cases_outside_its_range() -> None:
    def small(x: int) -> bool:
        """x is below ten."""
        return x < 10

    @law(when=small)
    def even(x: int) -> bool:
        """Small numbers are even."""
        return x % 2 == 0

    assert even(4)
    assert not even(5)
    assert not even.applies(12)
    with pytest.raises(ChemError, match=r"'even' does not cover this case; .*: x is below ten"):
        even(12)
    with pytest.raises(ChemError, match="the range of law 'even' needs a docstring"):

        @law(when=lambda x: True)
        def even(x: int) -> bool:
            """Small numbers are even."""
            return True


def test_a_law_needs_a_statement_and_a_yes_or_no_answer() -> None:
    with pytest.raises(ChemError, match="needs a docstring"):

        @law
        def silent(x: int) -> bool:
            return x > 0

    @law
    def vague(x: int) -> bool:
        """Something about numbers."""
        return x  # type: ignore[return-value]

    assert vague.statement == "Something about numbers."
    with pytest.raises(ChemError, match="must return True or False"):
        vague(1)


SYMBOLIC_LAW = '''def positive(x):
    """The number is above zero."""
    return x > 0

@law(when=positive)
def square_is_positive(x):
    """The square of a positive number is positive."""
    return x**2 > 0
'''


def test_a_law_applied_to_unknowns_gives_a_claim_and_to_numbers_a_bool() -> None:
    result = check(
        SYMBOLIC_LAW
        + """
assert square_is_positive(2) is True

@theorem
def it():
    x = unknown("x", above=0)
    return show(square_is_positive(x + 1))
""",
        "symbolic_law.totum.py",
    )
    assert not result.problems
    [proved] = result.theorems
    book = Book()
    assert book.add(proved)
    assert not certificates.check(book.data()).problems


@pytest.mark.library_program("bulk/superconductivity")
def test_phase_transition_laws_have_certified_derivations() -> None:
    for name, laws in (
        ("order_in_three_dimensions", ("rushbrooke_equality", "widom_equality")),
        (
            "superconductivity",
            (
                "gl_thermodynamic_critical_field",
                "gl_coherence_length",
                "gl_penetration_depth",
                "gl_length_ratio",
                "gl_interface_energy",
            ),
        ),
    ):
        program = check_once(LIBRARY / "bulk" / f"{name}.totum.py")
        assert not program.problems
        by_name = {found.name: found for found in program.laws}
        for law_name in laws:
            derived = by_name[law_name]
            assert derived.standing == "derived"
            assert derived.declaration is not None and derived.declaration.proof is not None


def test_light_hadron_symmetries_follow_from_flavor_premises() -> None:
    program = check_once(LIBRARY / "particles" / "symmetries.totum.py")
    assert program.ok, program.problems
    laws = {found.name: found for found in program.laws}
    derived = {"gell_mann_nishijima", "isospin_multiplet_size"}
    book = Book()
    for name in sorted(derived):
        book.add_law(laws[name])
    replayed = certificates.check(book.data())
    assert not replayed.problems
    assert {(name, "derived") for name in derived} <= set(replayed.laws)

    model = use("symmetries")
    hadron = use("hadrons").hadron
    assert model.light_flavor_numbers(hadron(321)) == (exact("1/2"), 0, 1)
    assert model.light_flavor_numbers(hadron(3312)) == (-exact("1/2"), 1, -2)
    assert model.gell_mann_nishijima(-1, 0, 1, 2)
    assert not model.gell_mann_nishijima(0, 0, 1, 2)
    with pytest.raises(ChemError, match="does not cover this case"):
        model.gell_mann_nishijima(0, 0, 0, 4)

    families = {
        name: (isospin, tuple(model.light_flavor_numbers(member)[0] for member in members))
        for name, isospin, members in model.light_isospin_multiplets()
    }
    half = exact("1/2")
    assert families["lambda"] == (0, (0,))
    assert families["sigma"] == (1, (-1, 0, 1))
    assert families["delta"] == (3 * half, (-3 * half, -half, half, 3 * half))
    with pytest.raises(ChemError, match="does not cover this case"):
        model.isospin_multiplet_size(1, 1, 1)
    with pytest.raises(ChemError, match="only up, down, and strange constituents"):
        model.light_flavor_numbers(hadron(411))


def test_nernst_zero_current_certificate_replays_with_the_kinetic_premise() -> None:
    program = check_once(LIBRARY / "chemistry" / "electrode_kinetics.totum.py")
    assert program.ok, program.problems
    [nernst] = [found for found in program.laws if found.name == "nernst_zero_current"]
    book = Book()
    book.add_law(nernst)
    replayed = certificates.check(book.data())
    assert not replayed.problems
    assert ("butler_volmer", "core") in replayed.laws
    assert ("nernst_zero_current", "derived") in replayed.laws

    scale = quantity("2 A/m^2")
    assert nernst(scale, 2, 6, 3)
    assert not nernst(scale, 2, 6, 4)
    with pytest.raises(ChemError, match="does not cover this case"):
        nernst(0 * scale, 2, 6, 3)


def test_tafel_ranges_admit_only_the_dominant_current_branch() -> None:
    model = use("electrode_kinetics")
    scale = quantity("1 A/m^2")
    assert model.anodic_tafel(99 * scale, scale, 1, 1, 100)
    assert not model.anodic_tafel(98 * scale, scale, 1, 1, 100)
    assert not model.anodic_tafel(101 * scale, scale, 1, 1, 100)
    assert model.cathodic_tafel(-99 * scale, scale, 1, 100, 1)
    assert not model.cathodic_tafel(-98 * scale, scale, 1, 100, 1)
    assert not model.cathodic_tafel(-101 * scale, scale, 1, 100, 1)
    with pytest.raises(ChemError, match="does not cover this case"):
        model.anodic_tafel(98 * scale, scale, 1, 1, 99)
    with pytest.raises(ChemError, match="does not cover this case"):
        model.cathodic_tafel(-98 * scale, scale, 1, 99, 1)


def test_marcus_derivations_replay_from_the_quadratic_surfaces() -> None:
    program = check_once(LIBRARY / "chemistry" / "electrode_kinetics.totum.py")
    assert program.ok, program.problems
    by_name = {found.name: found for found in program.laws}
    names = {
        "marcus_inverted",
        "bell_evans_polanyi",
        "bronsted",
        "hammond_endergonic",
        "hammond_exergonic",
    }
    book = Book()
    for name in sorted(names):
        book.add_law(by_name[name])
    replayed = certificates.check(book.data())
    assert not replayed.problems
    assert ("marcus_surface", "core") in replayed.laws
    assert {(name, "derived") for name in names} <= set(replayed.laws)


@pytest.mark.parametrize("argument", ['unknown("x")', '-unknown("x", above=0)'])
def test_a_symbolic_law_refuses_an_unproved_range(argument: str) -> None:
    result = check(
        SYMBOLIC_LAW
        + f"""
@theorem
def it():
    return show(square_is_positive({argument}))
""",
        "symbolic_law.totum.py",
    )
    [problem] = result.problems
    assert "range of law 'square_is_positive' is not proved" in problem.message
    assert "does not hold in every case" in problem.message


def test_a_law_without_a_range_can_explain_why_it_holds_everywhere() -> None:
    @law(always="An exact identity of rational arithmetic.")
    def identity(number: int) -> bool:
        """Adding zero leaves a number unchanged."""
        return number + 0 == number

    assert identity.always == "An exact identity of rational arithmetic."
    assert identity.when is None
    assert identity(4)


@pytest.mark.parametrize("reason", ["", "  ", 1])
def test_an_everywhere_law_needs_a_nonempty_text_reason(reason: object) -> None:
    with pytest.raises(ChemError, match=r"everywhere reason.*must be nonempty text"):

        @law(always=cast(str, reason))
        def identity(x: int) -> bool:
            """The identity function gives its input back."""
            return x == x


def test_a_law_cannot_have_both_a_computed_range_and_an_everywhere_reason() -> None:
    def small(x: int) -> bool:
        """x is below ten."""
        return x < 10

    with pytest.raises(ChemError, match="both a range and an everywhere reason"):
        law(when=small, always="An identity.")


def test_whole_numbers_in_a_series_never_turn_into_floats() -> None:
    calculus = use("calculus")
    (x,) = calculus.variables(0, order=2)
    terms = sorted((1 / (3 - x) / 7).terms.values())
    assert terms == [exact("1/189"), exact("1/63"), exact("1/21")]
    assert not any(isinstance(term, float) for term in terms)


@pytest.mark.parametrize(
    ("charge", "unpaired", "message"),
    [(-1, 0, "3 electrons cannot leave 0 unpaired"), (-3, 1, "more electrons than places")],
)
def test_a_molecule_refuses_electrons_that_do_not_fit(
    charge: int, unpaired: int, message: str
) -> None:
    orbitals = use("molecular_orbitals")
    with pytest.raises(ChemError, match=message):
        orbitals.in_pairs(H, H, exact("1.4"), charge=charge, unpaired=unpaired)


def test_a_molecule_refuses_atoms_without_orbitals() -> None:
    with pytest.raises(ChemError, match="no orbitals here for Fe"):
        use("molecular_orbitals").alone(Fe, 4)


def test_an_atom_refuses_two_electrons_in_one_place() -> None:
    atoms = use("many_electrons")
    with pytest.raises(ChemError, match="cannot share an orbital and a spin"):
        atoms.lowest(He, {(1, 0): 2}, places={(1, 0): ([0, 0], [])})


def test_the_bound_on_molecular_integrals_is_honest() -> None:
    """The same table, with the atoms renamed, differs by less than both bounds allow."""
    gaussians = use("gaussian_orbitals")
    places = [(0, 0, 0), (exact("1.4"), exact("0.3"), exact("1.1"))]
    shells = [gaussians.Shell(p, [exact("0.9")], [1], [1]) for p in places]
    one = gaussians.Integrals(shells, [(1, p) for p in places])
    two = gaussians.Integrals(shells[::-1], [(1, p) for p in places[::-1]])
    half = one.count // 2
    turned = [(i + half) % one.count for i in range(one.count)]
    for i, a in enumerate(turned):
        for j, b in enumerate(turned):
            assert abs(one.energies[i][j] - two.energies[a][b]) <= one.off + two.off
            push = one.pushes[one.pair[i][j]][one.pair[0][j]]
            other = two.pushes[two.pair[a][b]][two.pair[turned[0]][b]]
            assert abs(push - other) <= one.off + two.off


def _far_shells() -> tuple[Any, list[Any], list[Any]]:
    """Four s shells on a line, in two pairs that are 8 Bohr radii apart."""
    gaussians = use("gaussian_orbitals")
    places = [(0, 0, 0), (0, 0, 1), (0, 0, 9), (0, 0, 10)]
    shells = [gaussians.Shell(p, [exact("0.9")], [1], [1]) for p in places]
    return gaussians, shells, [(1, p) for p in places]


def test_screening_leaves_out_only_pushes_that_stay_within_their_bounds() -> None:
    """Each left-out entry is zero, and the whole one is no further than `left_out`."""
    gaussians, shells, nuclei = _far_shells()
    whole = gaussians.Integrals(shells, nuclei)
    screened = gaussians.Integrals(shells, nuclei, screen=exact("1e-9"))
    assert screened.dropped and len(screened.dropped) < screened.blocks
    assert screened.computed == whole.off
    assert screened.off == max(screened.computed, screened.left_out)
    assert screened.overlaps == whole.overlaps and screened.energies == whole.energies
    for i, j, bound in screened.dropped:
        for p in screened._cells[i]:
            for q in screened._cells[j]:
                assert screened.pushes[p][q] == 0
                assert abs(whole.pushes[p][q]) <= bound + whole.off
    for row, other in zip(whole.pushes, screened.pushes, strict=True):
        for x, y in zip(row, other, strict=True):
            assert abs(x - y) <= screened.off + whole.off


def test_the_gaps_of_screening_cover_what_sums_of_pushes_lose() -> None:
    """For sums over every entry, the block by block bounds hold, and beat one bound for all."""
    gaussians, shells, nuclei = _far_shells()
    whole = gaussians.Integrals(shells, nuclei)
    screened = gaussians.Integrals(shells, nuclei, screen=exact("1e-9"))
    one, count = 1 << 128, whole.count
    shape = [[(i * 7 + j * 3 + 1) % 5 - 2 for j in range(count)] for i in range(count)]
    cloud = [
        (one * (shape[i][j] + shape[j][i]) // 8, 0) for i in range(count) for j in range(count)
    ]

    # Each place of a pair of functions once: its cloud, both orders added.
    places = [(0, 0)] * len(whole.pushes)
    for i in range(count):
        for j in range(count):
            x, e = places[whole.pair[i][j]]
            places[whole.pair[i][j]] = x + cloud[i * count + j][0], e

    def pushed(t: Any) -> Any:
        return (
            sum(
                a * b * c
                for row, (a, _) in zip(t.pushes, places, strict=True)
                for c, (b, _) in zip(row, places, strict=True)
            )
            >> 256
        )

    assert abs(pushed(whole) - pushed(screened)) <= screened.coulomb_gap(places)

    # The push of (i, k) on (j, m), times the cloud at (i, j) and at (k, m).
    def swapped(t: Any) -> Any:
        return (
            sum(
                t.pushes[t.pair[i][k]][t.pair[j][m]]
                * cloud[i * count + j][0]
                * cloud[k * count + m][0]
                for i in range(count)
                for j in range(count)
                for k in range(count)
                for m in range(count)
            )
            >> 256
        )

    assert abs(swapped(whole) - swapped(screened)) <= screened.exchange_gap(cloud)

    # A push between orbitals, which are other mixtures of the functions.
    shapes = [
        [(one * (3 * i + k * k + 1) % 7 - 3 * one) // 4 for k in range(count)] for i in range(3)
    ]

    def between(t: Any, p: int, q: int, r: int, s: int) -> Any:
        return (
            sum(
                shapes[p][a]
                * shapes[q][b]
                * shapes[r][c]
                * shapes[s][d]
                * t.pushes[t.pair[a][b]][t.pair[c][d]]
                for a in range(count)
                for b in range(count)
                for c in range(count)
                for d in range(count)
            )
            >> 512
        )

    gap = screened.orbital_gap(shapes, 0)
    for p, q, r, s in ((0, 0, 0, 0), (0, 1, 2, 1), (2, 2, 1, 0)):
        assert abs(between(whole, p, q, r, s) - between(screened, p, q, r, s)) <= gap
    assert gap < screened.left_out * count**4


def test_screening_refuses_what_is_not_a_number_of_hartrees() -> None:
    gaussians, shells, nuclei = _far_shells()
    for bad in (0, -1, 0.5, "1e-9"):
        with pytest.raises(ChemError, match="`screen` is a number of hartrees above 0 or None"):
            gaussians.Integrals(shells, nuclei, screen=bad)


def test_the_function_of_boys_refuses_what_it_cannot_bound() -> None:
    gaussians = use("gaussian_orbitals")
    for m, t in ((13, 1), (0, -1)):
        with pytest.raises(ChemError, match="boys needs m from 0 to 12"):
            gaussians.boys(m, exact(t))


def test_rings_need_three_atoms_and_an_even_number_for_the_rule() -> None:
    rings = use("conjugation")
    with pytest.raises(ChemError, match="at least 3 atoms"):
        rings.ring(2)
    with pytest.raises(ChemError, match="even number of atoms"):
        rings.aromatic(5)


def test_correlation_agrees_with_an_independent_program() -> None:
    """Every arrangement in a small set of orbitals, as computed once with PySCF 2.15."""
    orbitals, correlation = use("molecular_orbitals"), use("electron_correlation")
    water = orbitals.water("104.478", exact("1.80998"))
    for molecule, expected in (
        (orbitals.in_pairs(N, N, exact("2.074353")), "-107.652533"),
        (orbitals.in_pairs(O, O, exact("2.281844"), unpaired=2), "-147.743928"),
        (water, "-75.012508"),
    ):
        mixture = correlation.correlated(molecule, exact("1e-6"))
        assert abs(mixture.energy - exact(expected)) < exact("2e-6")


def test_the_richer_orbitals_agree_with_an_independent_program() -> None:
    """The same for one orbital each, with d functions, for a nitrogen atom."""
    atom = use("molecular_orbitals").Molecule([(N, (0, 0, 0))], unpaired=3, rich=True)
    assert abs(atom.energy - exact("-54.3854425")) < exact("1e-6")


def test_a_search_for_arrangements_explains_what_is_wrong() -> None:
    orbitals, correlation = use("molecular_orbitals"), use("electron_correlation")
    found = correlation.Orbitals(orbitals.in_pairs(H, H, exact("1.4")), 0)
    with pytest.raises(ChemError, match="do not fit in 2 orbitals"):
        correlation.Mixture(found, (3, 0), exact(1))
    with pytest.raises(ChemError, match="electrons in different places"):
        correlation.Mixture(found, (2, 0), exact(1), start=((0, 0), ()))
    with pytest.raises(ChemError, match="use a larger cutoff"):
        correlation.Mixture(found, (1, 1), exact("1e-6"), limit=1)


def test_coupled_clusters_agree_with_an_independent_program() -> None:
    """One and two electrons at a time, and then three, as computed once with PySCF 2.15."""
    orbitals, clusters = use("molecular_orbitals"), use("coupled_clusters")
    for molecule, pairs, triples in (
        (orbitals.in_pairs(N, N, exact("2.074353")), "-107.6486464", "-0.00171271"),
        (orbitals.water("104.478", exact("1.80998")), "-75.0123908", "-0.00006749"),
    ):
        found = clusters.Clusters(molecule)
        assert abs(found.energy - exact(pairs)) < exact("3e-7")
        assert abs(found.triples() - exact(triples)) < exact("1e-8")


def test_coupled_clusters_explain_what_they_cannot_do() -> None:
    orbitals, clusters = use("molecular_orbitals"), use("coupled_clusters")
    hydrogen = orbitals.in_pairs(H, H, exact("1.4"))
    with pytest.raises(ChemError, match="electrons that are all in pairs"):
        clusters.Clusters(orbitals.Molecule([(H, (0, 0, 0))], unpaired=1))
    with pytest.raises(ChemError, match="empty orbitals for them"):
        clusters.Clusters(orbitals.Molecule([(He, (0, 0, 0))]))
    with pytest.raises(ChemError, match="not solved after 1 rounds"):
        clusters.Clusters(hydrogen, rounds=1)


def test_mirrors_copy_integrals_without_changing_them(monkeypatch: pytest.MonkeyPatch) -> None:
    """With p and d functions, which may change their sign in a mirror."""
    orbitals = use("molecular_orbitals")
    table = type(orbitals.in_pairs(H, H, exact("1.4")).integrals)
    places = [(1, 0, exact("0.3")), (-1, 0, exact("0.3")), (0, exact("0.5"), exact("-1.2"))]
    shells = [s for place in places for s in orbitals.brought(O, place, rich=True)[2:]]
    copied, mirrors = table(shells, []), table.mirrors
    assert len(mirrors(copied)) == 2
    monkeypatch.setattr(table, "mirrors", lambda self: mirrors(self)[:1])
    direct = table(shells, [])
    for row, other in zip(copied.pushes, direct.pushes, strict=True):
        assert all(abs(x - y) <= 2 * copied.off for x, y in zip(row, other, strict=True))


def test_sums_over_indices_explain_what_is_wrong() -> None:
    tensors = use("tensors")
    table = tensors.Table((2, 3), [tensors.ONE] * 6)
    with pytest.raises(ChemError, match="do not fill"):
        tensors.Table((2, 3), [0] * 5)
    with pytest.raises(ChemError, match="cannot be added"):
        table + tensors.sums("ij -> ji", table)
    with pytest.raises(ChemError, match="does not name the 2 indices"):
        tensors.sums("ijk -> kji", table)
    with pytest.raises(ChemError, match="'k' has two sizes"):
        tensors.sums("ik, kj -> ij", table, table)
    with pytest.raises(ChemError, match="must keep the indices that it names once"):
        tensors.sums("ik, jk -> ik", table, table)
    with pytest.raises(ChemError, match="too large to multiply"):
        tensors.sums("ik, jk -> ij", table.times(128), table)
    with pytest.raises(ChemError, match=r"2\^7 or more"):
        tensors.sums("ik, jk -> ij", table.times(100), table)


def test_tables_multiply_alike_wherever_their_zeros_are() -> None:
    """With only the last column empty, it was once left out of the result."""
    tensors = use("tensors")
    left = tensors.Table((2, 3), [(k + 1) * tensors.ONE for k in range(6)])
    for pattern in range(2**9):
        right = [pattern >> k & 1 for k in range(9)]
        found = tensors.sums("ik, kj -> ij", left, tensors.Table((3, 3), right)).entries
        assert found == [
            sum((i * 3 + k + 1) * right[k * 3 + j] for k in range(3))
            for i in range(2)
            for j in range(3)
        ]


def test_the_bound_on_pushes_holds_without_inner_orbitals() -> None:
    """For H2 with one function each, symmetry gives the lowest orbital: a + b, made of size 1."""
    molecule = use("molecular_orbitals").in_pairs(H, H, exact("1.4"))
    table = molecule.integrals
    found = use("electron_correlation").Orbitals(molecule, 0)
    one = 2**128
    total = sum(
        table.pushes[table.pair[i][j]][table.pair[k][m]]
        for i in (0, 1)
        for j in (0, 1)
        for k in (0, 1)
        for m in (0, 1)
    )
    size = exact(sum(map(sum, table.overlaps))) / one
    push = exact(total) / one / size**2
    assert abs(found.push[0][0] - push * 2**64) <= found.off


def test_a_part_of_a_table_can_skip_entries() -> None:
    tensors = use("tensors")
    table = tensors.Table((5, 4), list(range(20)))
    assert table.part(slice(1, None, 2), slice(None, None, 3)).entries == [4, 7, 12, 15]
    assert table.part(slice(-2, None), slice(1, 3)).entries == [13, 14, 17, 18]
    with pytest.raises(ChemError, match="from low to high"):
        table.part(slice(None, None, -1), slice(None))


def test_one_product_cannot_carry_off_the_energy_of_a_decay() -> None:
    """Alone, a product would have to take all the energy with no momentum, which only a
    particle at rest can, and a photon cannot be at rest."""
    particles, interactions = use("particles"), use("interactions")
    assert not interactions.can_decay(particles.neutral_pion, [particles.photon])
    assert not interactions.can_decay(particles.neutral_pion, [])


def test_a_particle_lighter_than_its_products_has_no_momentum_to_give_them() -> None:
    particles, interactions = use("particles"), use("interactions")
    with pytest.raises(ChemError, match=r"electron is lighter than .*muon.*photon.*cannot split"):
        interactions.momentum_of_two_products(particles.electron, particles.muon, particles.photon)


def _body(name: str, mass: str) -> SimpleNamespace:
    return SimpleNamespace(name=name, mass=quantity(mass))


def test_a_particle_just_as_heavy_as_its_products_leaves_them_at_rest() -> None:
    interactions = use("interactions")
    whole, one, two = _body("whole", "3 kg"), _body("one", "1 kg"), _body("two", "2 kg")
    assert interactions.momentum_of_two_products(whole, one, two) == quantity("0 kg m/s")
    with pytest.raises(ChemError, match="whole is lighter than one and two together"):
        interactions.momentum_of_two_products(_body("whole", "2.9 kg"), one, two)


def test_a_particle_with_no_mass_cannot_be_split_at_rest() -> None:
    interactions = use("interactions")
    with pytest.raises(ChemError, match="photon has no mass, so it is never at rest"):
        interactions.momentum_of_two_products(
            _body("photon", "0 kg"), _body("a", "0 kg"), _body("b", "0 kg")
        )


def test_masses_too_close_to_tell_apart_are_refused_not_guessed() -> None:
    particles, interactions = use("particles"), use("interactions")
    with pytest.raises(ChemError, match=r"cannot tell .* their bounds overlap"):
        interactions.momentum_of_two_products(particles.muon, particles.muon, particles.photon)


def test_leaning_orbitals_for_hydrogen_need_the_rich_set() -> None:
    """They belong to the richer set, and only hydrogen gets more of them."""
    orbitals = use("molecular_orbitals")
    place = (0, 0, 0)
    with pytest.raises(ChemError, match="only the rich orbitals have functions that lean"):
        orbitals.brought(H, place, leaning=True)
    count = {
        (atom, leaning): len(orbitals.brought(atom, place, rich=True, leaning=leaning))
        for atom in (H, O)
        for leaning in (False, True)
    }
    assert count[H, True] == count[H, False] + 1
    assert count[O, True] == count[O, False]


def test_hydrogen_with_leaning_orbitals_matches_another_program() -> None:
    """One orbital for both electrons in 6-31G**, as computed once with PySCF 2.15."""
    orbitals = use("molecular_orbitals")
    distance = orbitals.steps(exact("0.741") * orbitals.angstrom)
    found = orbitals.in_pairs(H, H, distance, rich=True, leaning=True)
    assert abs(found.energy - exact("-1.1312825")) < exact("1e-6")


@pytest.mark.library_program("chemistry/reaction_heats")
def test_the_heat_of_a_reaction_turns_around_with_it() -> None:
    heats = use("reaction_heats")
    make = reaction(nitrogen + 3 * hydrogen >> 2 * ammonia)
    there, back = (heats.heat(r, dodging=False) for r in (make, make.reverse()))
    assert there.value == -back.value


def test_the_heat_of_a_reaction_says_what_it_cannot_work_out(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """It says so before solving any molecule, which may take a minute."""
    heats = use("reaction_heats")

    def solved(*_: object) -> None:
        raise AssertionError("it should refuse before it solves anything")

    monkeypatch.setitem(heats.heat.__globals__, "still", solved)
    with pytest.raises(ChemError, match="the shape of C6H6 is not listed here, only those of H2, "):
        heats.heat(3 * acetylene >> 1 * benzene)
    with pytest.raises(ChemError, match="not balanced: N2 \\+ H2 -> NH3"):
        heats.heat(nitrogen + hydrogen >> 1 * ammonia)


def test_measured_heats_include_four_more_gases_at_absolute_zero() -> None:
    """Use the CCCBDB 0 K entries and the sourced methane heat in balanced reactions."""
    heats = use("reaction_heats")
    cases = [
        (acetylene + hydrogen >> 1 * ethylene, "-166.970"),
        (ethylene + 2 * hydrogen >> 2 * methane, "-194.052"),
        (carbon_monoxide + hydrogen >> 1 * formaldehyde, "8.951"),
        (formaldehyde + 2 * hydrogen >> methane + water, "-200.573"),
        (read_smiles("C#N") + 3 * hydrogen >> methane + ammonia, "-237.857"),
    ]
    for equation, expected in cases:
        measured_heat = heats.measured_heat(equation)
        assert measured_heat.value == quantity(f"{expected} kJ/mol").value
        assert measured_heat.measured
        assert measured_heat.error > 0


@pytest.mark.library_program("chemistry/reaction_heats")
def test_electronic_heat_can_compare_acetylene_and_ethylene() -> None:
    """Record the signed difference seen with few orbitals, in kJ/mol."""
    heats = use("reaction_heats")
    hydrogenation = acetylene + hydrogen >> 1 * ethylene
    difference = heats.off_by(hydrogenation, wide=False)
    kj_per_mol = quantity("1 kJ/mol").value
    assert -13 * kj_per_mol < difference.value < -12 * kj_per_mol


def test_wide_orbitals_and_pairs_agree_with_an_independent_program() -> None:
    """Water in 6-31+G(2df,p), with f functions, as computed once with PySCF 2.15."""
    orbitals, pairs = use("molecular_orbitals"), use("dodging_pairs")
    x, z = exact("1.43"), exact("1.11")
    water = orbitals.Molecule([(O, (0, 0, 0)), (H, (x, 0, z)), (H, (-x, 0, z))], wide=True)
    assert water.integrals.count == 45
    assert abs(water.energy - exact("-76.0344339")) < exact("1e-6")
    assert abs(pairs.gain(water) - exact("-0.2534654")) < exact("1e-6")


def test_a_flat_molecule_has_the_same_energy_when_it_is_turned() -> None:
    """Standing in a plane, some functions never mix, and are skipped. Turned, none are."""
    orbitals = use("molecular_orbitals")
    ends = [(0, 0), (15, 10), (-15, 10)]  # x and z, in tenths
    flat = [(exact(x) / 10, exact(0), exact(z) / 10) for x, z in ends]
    tilted = [
        (exact(12 * x - 9 * z) / 250, exact(3 * x + 4 * z) / 50, exact(16 * x - 12 * z) / 250)
        for x, z in ends
    ]
    water = [orbitals.Molecule(list(zip((O, H, H), p, strict=True))) for p in (flat, tilted)]
    assert len(water[0]._sides()) == 2
    assert len(water[1]._sides()) == 1
    assert abs(water[0].energy - water[1].energy) < exact("1e-6")


def test_pairs_explain_what_they_cannot_do() -> None:
    orbitals, pairs = use("molecular_orbitals"), use("dodging_pairs")
    clusters = use("coupled_clusters")
    near, far = (orbitals.in_pairs(H, H, exact(x)) for x in ("1.4", "1.5"))
    with pytest.raises(ChemError, match="electrons that are all in pairs"):
        pairs.gain(orbitals.Molecule([(H, (0, 0, 0))], unpaired=1))
    with pytest.raises(ChemError, match="empty orbitals for them"):
        pairs.gain(near, inner=1)
    with pytest.raises(ChemError, match="with its atoms in the same places"):
        pairs.with_more_orbitals(clusters.Clusters(near), near, far)


def test_pairs_refuse_orbitals_with_no_gap_in_energy() -> None:
    """The estimate divides by the gap. Without one it has no meaning."""
    orbitals, pairs = use("molecular_orbitals"), use("dodging_pairs")
    near = orbitals.in_pairs(H, H, exact("1.4"))
    # In this field every orbital has the same energy.
    flat = SimpleNamespace(
        integrals=near.integrals,
        filled=near.filled,
        protons=near.protons,
        fields=[near.integrals.overlaps] * 2,
    )
    with pytest.raises(ChemError, match="no clear gap in energy"):
        pairs.gain(flat)


def test_nothing_is_worked_out_twice_because_it_was_asked_for_in_two_ways() -> None:
    """A cache takes f(x, True) and f(x, wide=True) for two cases, and works out both.

    So each large molecule was once solved twice. Arguments that can only be given by their place,
    without defaults, leave one way to ask.
    """
    loose = []
    for path in sorted(LIBRARY.rglob("*.totum.py")):
        for found in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
            if not isinstance(found, ast.FunctionDef):
                continue
            marks = " ".join(map(ast.unparse, found.decorator_list))
            given = found.args
            if ("cache" in marks or "remembered" in marks) and (
                given.defaults or given.kwonlyargs or len(given.args) > 1
            ):
                loose.append(f"{path.name}: {found.name}")
    assert not loose


def test_pushes_with_two_places_swapped_need_not_be_written_down() -> None:
    """The quick way gives the number and the bound of the whole table, which is n^2 by n^2."""
    orbitals, variation = use("molecular_orbitals"), use("variation")
    places = [(0, 0, 0), (0, 0, exact("1.8")), (exact("1.7"), 0, exact("-0.5"))]
    molecule = orbitals.Molecule(list(zip((O, H, H), places, strict=True)))
    table, size = molecule.integrals, range(molecule.integrals.count)
    cloud = [(0, 0)] * len(size) ** 2
    for shape in variation.independent(molecule.shapes[0], table.overlaps, table.off):
        more = variation.products(shape, shape)
        cloud = [(x + y, e + f) for (x, e), (y, f) in zip(cloud, more, strict=True)]
    written = [
        [table.pushes[table.pair[i][k]][table.pair[j][m]] for k in size for m in size]
        for i in size
        for j in size
    ]
    [quick] = molecule._swapped_pushes([cloud])
    plain = variation.between(written, cloud, cloud, table.off)
    assert (quick.value, quick.error) == (plain.value, plain.error)


def test_states_are_the_same_if_two_groups_are_solved_together() -> None:
    """Two pairs of functions that never meet, listed in turns. The levels of each are known."""
    variation = use("variation")
    one = variation.ONE
    h = [[0, 0, -one, 0], [0, 5 * one, 0, -2 * one], [-one, 0, 0, 0], [0, -2 * one, 0, 5 * one]]
    s = [[one if i == j else 0 for j in range(4)] for i in range(4)]
    found = variation.states(h, s)
    assert [round(exact(level) / one) for level, _ in found] == [-1, 1, 3, 7]
    assert all(not state[1] and not state[3] for _, state in found[:2])
    assert all(not state[0] and not state[2] for _, state in found[2:])


def test_classical_partition_divides_out_particle_labels() -> None:
    statistical = use("statistical_mechanics")
    assert statistical.indistinguishable_partition(3, 4) == exact("81/24")
    with pytest.raises(ChemError, match=r"`particles` must be a number, not True"):
        statistical.indistinguishable_partition(3, True)
    with pytest.raises(ChemError, match=r"single_particle_partition.*must be a number"):
        statistical.indistinguishable_partition(True, 4)
    with pytest.raises(ChemError, match="positive dimensionless single-particle partition sum"):
        statistical.indistinguishable_partition(quantity("3 J"), 4)


def test_sommerfeld_law_refuses_temperatures_outside_the_degenerate_range() -> None:
    gas = use("electron_gas")
    energy = quantity("1 eV")
    electrons = quantity("1 mol")
    hot = quantity("1000 K")
    with pytest.raises(ChemError, match="at most one hundredth"):
        gas.sommerfeld_heat_capacity(quantity("0 J/K"), electrons, energy, hot)


def test_lennard_jones_virial_coefficient_has_molar_units_and_cubic_length_scaling() -> None:
    virial = use("virial_coefficients")
    temperature, depth = quantity("300 K"), quantity("1e-21 J")
    radius = quantity("3e-10 m")
    small = virial.lennard_jones_second_virial(temperature, radius, depth)
    large = virial.lennard_jones_second_virial(temperature, 2 * radius, depth)
    assert small.dimension == quantity("1 m^3/mol").dimension
    assert small.least > 0
    assert large.value == 8 * small.value
    assert large.error == 8 * small.error
    assert not virial.lennard_jones_virial_bounds(
        temperature, radius, depth, quantity("3.1 cm^3/mol"), quantity("4 cm^3/mol")
    )


def test_lennard_jones_virial_bounds_refuse_nonpositive_temperature() -> None:
    virial = use("virial_coefficients")
    with pytest.raises(ChemError, match="temperature, minimum separation, and well depth"):
        virial.lennard_jones_virial_bounds(
            quantity("0 K"),
            quantity("3e-10 m"),
            quantity("1e-21 J"),
            quantity("-1 m^3/mol"),
            quantity("1 m^3/mol"),
        )


def test_free_field_symmetry_laws_replay_and_enforce_their_ranges(tmp_path: Path) -> None:
    symmetries = use("symmetries")
    assert symmetries.goldstone_modes(1, 2, 3) == 0
    assert symmetries.goldstone_modes(1000, 2, 3) == 999
    with pytest.raises(ChemError, match="dimension must be a positive integer"):
        symmetries.goldstone_modes(0, 2, 3)
    with pytest.raises(ChemError, match="stiffness and vacuum radius must be positive"):
        symmetries.goldstone_modes(4, 2, 0)
    assert symmetries.radial_quartic_line(2, 3, 1, 5, 2, 648)
    assert symmetries.free_mode_energy_gap(4, -1, -1, 4)
    assert symmetries.free_mode_energy_gap(4, 1, 1, 4)
    assert symmetries.free_mode_energy_gap(4, 1, -1, -4)
    assert symmetries.free_mode_energy_gap(4, -1, 1, -4)
    with pytest.raises(ChemError, match="does not cover this case"):
        symmetries.free_mode_energy_gap(0, 1, 1, 0)

    path = LIBRARY / "particles" / "symmetries.totum.py"
    proofs = tmp_path / "free-field-proofs.json"
    assert main(["--no-sorry", "--proofs", str(proofs), str(path)]) == 0
    data = json.loads(proofs.read_text(encoding="utf-8"))
    derived = {item["name"] for item in data["laws"] if item["proof"]}
    assert {
        "scalar_phase_current",
        "scalar_phase_current_conservation",
        "dirac_phase_current",
        "radial_quartic_line",
        "free_mode_energy_gap",
        "free_scalar_cpt",
        "free_dirac_cpt",
    } <= derived
    assert "the_goldstone_kernel_has_one_direction_per_tangent_coordinate" in {
        item["name"] for item in data["theorems"]
    }
    assert not certificates.check(data).problems
