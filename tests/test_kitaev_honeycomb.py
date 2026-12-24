"""Kitaev's honeycomb when one coupling is the only one."""

from totum import use


def test_a_honeycomb_of_one_bond_kind_is_gapped() -> None:
    chains = use("spin_chains")
    assert chains.honeycomb_phase(False, 0, 0, 1)
    assert chains.honeycomb_band_square(0, 0, (0, 0, 1)) == 4
