"""The screened Coulomb line and the fitted sodium series."""

import pytest

from totum import ChemError, exact, quantity, use


def test_moseley_uses_one_screening_charge_and_the_two_coulomb_levels() -> None:
    spectra = use("atomic_spectra")
    hydrogen = use("hydrogen")
    scale = quantity("13 eV")
    assert spectra.moseley_k_alpha.standing == "derived"
    assert hydrogen.coulomb_level(2, 2, scale, quantity("-13 eV"))
    assert not hydrogen.coulomb_level.applies(0, 2, scale, quantity("-13 eV"))
    with pytest.raises(ChemError, match="principal number"):
        hydrogen.coulomb_energy(0, 2, scale)
    with pytest.raises(ChemError, match="Rydberg energy must be positive"):
        hydrogen.coulomb_energy(2, 2, -scale)
    assert spectra.moseley_k_alpha(5, scale, quantity("156 eV"))
    assert not spectra.moseley_k_alpha(5, scale, quantity("155 eV"))
    assert not spectra.moseley_k_alpha.applies(1, scale, quantity("0 eV"))
    assert abs(spectra.k_alpha_energy(26) - quantity("6377.669 eV")) < quantity("0.001 eV")
    with pytest.raises(ChemError, match="atomic number of at least 2"):
        spectra.k_alpha_energy(exact("5/2"))


def test_sodium_quantum_defect_is_empirical_and_bounded_to_the_s_series() -> None:
    spectra = use("atomic_spectra")
    assert spectra.sodium_quantum_defect.standing == "empirical"
    assert spectra.sodium_s_defect > exact("1.34")
    assert spectra.sodium_s_defect < exact("1.36")
    assert spectra.sodium_s_wavenumber(8) < spectra.sodium_s_wavenumber(12)
    assert spectra.sodium_quantum_defect(12, spectra.sodium_s_wavenumber(12))
    assert not spectra.sodium_quantum_defect.applies(7, quantity("0 cm^-1"))
    with pytest.raises(ChemError, match="integer n from 8 to 12"):
        spectra.sodium_s_wavenumber(13)


def test_the_other_lyman_alpha_line_keeps_its_strength_and_glass_is_refused() -> None:
    """NIST 5.12 gives 1s - 2p (1/2), 2 and 2 states, A = 6.2648e8 per second and f = 0.13880 at
    121.5673644608 nm. Both are printed to 5 digits: half a last digit of f is 5e-6, and half a
    last digit of A moves the computed f by 1.1e-6."""
    lasers = use("lasers")
    rate, wavelength = quantity("6.2648e8 s^-1"), quantity("121.5673644608 nm")
    found = lasers.line_strength(rate, wavelength, 2, 2)
    assert abs(found - exact("0.13880")) < exact("0.0000061")
    law = lasers.a_line_absorbs_as_strongly_as_it_glows
    assert law.applies(found, rate, wavelength, 2, 2, 1)
    assert not law.applies(found, rate, wavelength, 2, 2, exact("3/2"))
    with pytest.raises(ChemError, match="whole and positive"):
        lasers.line_strength(rate, wavelength, 2, 0)
