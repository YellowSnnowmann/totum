"""The Rydberg series and the King plot at their edges."""

from totum import exact, use


def test_a_series_without_a_defect_and_a_straight_king_plot() -> None:
    spectra = use("atomic_spectra")
    assert spectra.rydberg_level(exact(0), exact(4), 2, 0) == -1
    assert spectra.defect_of(exact(-1), exact(0), exact(4), 3) == 1
    points = [(exact(n), 2 * exact(n) + 1, exact(1)) for n in (1, 2, 5)]
    assert spectra.king_nonlinearity(points) == 0
