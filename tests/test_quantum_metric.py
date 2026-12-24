"""The quantum metric of a state that does not change along a setting."""

from totum import exact, turn, use


def test_a_setting_that_only_turns_the_phase_has_no_length() -> None:
    phase = use("geometric_phase")
    state = {"up": turn(0)}
    along = {"up": turn(exact("1/4"))}
    assert phase.geometric_tensor(state, along, along)[0] == 0
