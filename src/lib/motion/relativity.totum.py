"""Energy and momentum at any speed, without gravity (Einstein)."""

_c = use("constants").speed_of_light
_mechanics = use("mechanics")
_spacetime = use("spacetime")


def energy(mass_, speed):
    """The total energy of a moving body, including its rest energy."""
    return _spacetime.gamma(speed) * mass_ * _c**2


def momentum(mass_, speed):
    """The momentum of a body at any speed below light's."""
    return _spacetime.gamma(speed) * mass_ * speed


def kinetic_energy(mass_, speed):
    """The energy of motion alone."""
    return (_spacetime.gamma(speed) - 1) * mass_ * _c**2


def momentum_from_kinetic_energy(mass_, kinetic):
    """The momentum of a body that was given this much energy of motion."""
    return sqrt(kinetic**2 + 2 * kinetic * mass_ * _c**2) / _c


@law(
    always=(
        "A free body's energy, momentum, and rest mass obey the exact mass-shell identity in "
        "special relativity."
    ),
    source="OpenStax University Physics Volume 3, §5.9, Relativistic Energy, Eq. 5.11",
)
def energy_momentum(total_energy, momentum_, mass_):
    """Energy squared is momentum and mass, each in units of energy, squared and added.

    It also covers light, which has momentum but no mass.
    """
    return agrees(total_energy**2, (momentum_ * _c) ** 2 + (mass_ * _c**2) ** 2)


def doppler(frequency, receding_speed):
    """The frequency seen from a source moving straight away. Use a negative speed if nearing."""
    ratio = receding_speed / _c
    return frequency * sqrt((1 - ratio) / (1 + ratio))


_beta, _gamma = unknown("beta"), unknown("gamma")
_observed, _emitted = unknown("observed", "Hz"), unknown("emitted", "Hz")
_observed_direction, _emitted_direction = unknown("cos_observed"), unknown("cos_emitted")
_wave = (_beta, _gamma, _observed, _emitted, _observed_direction, _emitted_direction)
_wave_case = [
    _beta == 3 / 5,
    _gamma == 5 / 4,
    _observed == quantity("4 Hz"),
    _emitted == quantity("5 Hz"),
    _observed_direction == 0,
    _emitted_direction == -3 / 5,
]
_BOOST_SOURCE = "Oxford special relativity, MT 2020 set 2, Doppler effect and aberration"
# https://www-thphys.physics.ox.ac.uk/people/AndreiStarinets/TUTORIALS/SR-MT-2020/sr_set_2_twin_paradox.pdf


def _boost_range(beta, gamma, observed, emitted, cos_observed, cos_emitted):
    """The boost is subluminal with its positive Lorentz factor, positive frequencies,
    and cosines in [-1, 1].
    """
    return (
        *_spacetime.boost_range(beta, gamma),
        observed > 0,
        emitted > 0,
        cos_observed >= -1,
        cos_observed <= 1,
        cos_emitted >= -1,
        cos_emitted <= 1,
    )


@law(when=_boost_range, over=_wave, source=_BOOST_SOURCE, example=_wave_case)
def boosted_light_frequency(beta, gamma, observed, emitted, cos_observed, cos_emitted):
    """The time component of the wavevector transforms from observer to source frame."""
    return emitted == gamma * observed * (1 - beta * cos_observed)


@law(when=_boost_range, over=_wave, source=_BOOST_SOURCE, example=_wave_case)
def boosted_light_direction(beta, gamma, observed, emitted, cos_observed, cos_emitted):
    """The wavevector component along the boost gives frequency times the source-frame cosine."""
    return emitted * cos_emitted == gamma * observed * (cos_observed - beta)


@law(
    when=_boost_range,
    over=_wave,
    from_=[boosted_light_frequency, boosted_light_direction],
    example=_wave_case,
)
def light_aberration(beta, gamma, observed, emitted, cos_observed, cos_emitted):
    """The common frequency scale cancels from the ratio of the boosted components."""
    return cos_emitted * (1 - beta * cos_observed) == cos_observed - beta


def _transverse_range(beta, gamma, observed, emitted, cos_observed, cos_emitted):
    """The ray is perpendicular to a subluminal boost in the observer frame."""
    return (
        *_boost_range(beta, gamma, observed, emitted, cos_observed, cos_emitted),
        cos_observed == 0,
    )


@law(
    when=_transverse_range,
    over=_wave,
    from_=[boosted_light_frequency],
    example=_wave_case,
)
def transverse_doppler(beta, gamma, observed, emitted, cos_observed, cos_emitted):
    """For perpendicular observation the source-frame frequency exceeds it by the Lorentz factor."""
    return emitted == gamma * observed


@theorem
def a_perpendicular_observation_exhibits_aberration_and_time_dilation():
    """A boost at three fifths of light speed gives a factor of five quarters."""
    gamma = _spacetime.gamma(_c * 3 / 5)
    case = (3 / 5, gamma, quantity("4 Hz"), quantity("5 Hz"), 0, -3 / 5)
    invalid = (1, *case[1:])
    laws = [boosted_light_frequency, boosted_light_direction, light_aberration, transverse_doppler]
    return all(item(*case) and not item.applies(*invalid) for item in laws)


_beta_x, _stretch_x = unknown("beta_x"), unknown("stretch_x")
_beta_y, _stretch_y = unknown("beta_y"), unknown("stretch_y")
_xx, _yy, _yx = unknown("xx"), unknown("yy"), unknown("yx")
_ct_after_x = unknown("ct_after_x")
_orthogonal_boosts = (_beta_x, _stretch_x, _beta_y, _stretch_y, _xx, _yy, _yx)


def _orthogonal_boost_range(beta_x, stretch_x, beta_y, stretch_y, xx, yy, yx):
    """Both boosts are subluminal with their positive Lorentz factors,
    and the spatial trace is positive.
    """
    return (
        *_spacetime.boost_range(beta_x, stretch_x),
        *_spacetime.boost_range(beta_y, stretch_y),
        xx + yy > 0,
    )


@law(
    when=_orthogonal_boost_range,
    over=_orthogonal_boosts,
    context=(_ct_after_x,),
    from_=[
        (_spacetime.lorentz_boost_component, (_beta_x, _stretch_x, 0, 1, _xx)),
        (_spacetime.lorentz_boost_component, (_beta_x, _stretch_x, 1, 0, _ct_after_x)),
        (_spacetime.lorentz_boost_component, (_beta_y, _stretch_y, 0, 1, _yy)),
        (_spacetime.lorentz_boost_component, (_beta_y, _stretch_y, _ct_after_x, 0, _yx)),
    ],
    example=[
        _beta_x == 3 / 5,
        _stretch_x == 5 / 4,
        _beta_y == 5 / 13,
        _stretch_y == 13 / 12,
        _xx == 5 / 4,
        _yy == 13 / 12,
        _yx == 5 / 16,
        _ct_after_x == -3 / 4,
    ],
)
def thomas_precession(beta_x, stretch_x, beta_y, stretch_y, xx, yy, yx):
    """An x boost followed by a y boost leaves a Thomas-Wigner rotation.

    The boosts act on coordinates, first along x and then along the intermediate y
    axis, with signed speeds in units of c. Factor their composition into a pure
    boost followed by a spatial rotation. For its spatial block, the diagonal
    entries are xx and yy, the lower off-diagonal entry is yx, and the upper one
    is zero. In the proof the first column starts from the unit x vector, and the
    second from the unit y vector.

    The spatial block of the pure boost is symmetric with positive trace. Left
    multiplication by the rotation multiplies its trace by cos(angle) and gives
    a lower-minus-upper off-diagonal difference of that same pure-boost trace
    times sin(angle). Thus yx / (xx + yy) is the tangent of the rotation angle,
    with positive cosine. Its value is the product of both signed speeds and
    both Lorentz factors divided by the sum of the factors.
    """
    return yx * (stretch_x + stretch_y) == (xx + yy) * stretch_y * stretch_x * beta_y * beta_x


@theorem
def perpendicular_boosts_leave_a_rotation():
    """The tangent is 15/112 for boosts of 3/5 and 5/13 of light speed."""
    case = (3 / 5, 5 / 4, 5 / 13, 13 / 12, 5 / 4, 13 / 12, 5 / 16)
    return thomas_precession(*case) and not thomas_precession.applies(1, *case[1:])


def _weigh_a_box_of_light(energy_, length, push):
    """Push a box with a pulse of light bouncing in it, and see how hard it resists.

    The box is two mirrors, `length` apart, that speed up together at the rate `push`. It is at
    rest halfway through. The pulse is followed from mirror to mirror and back. Nothing here says
    what light weighs. It only moves at c, carries energy / c of momentum, and changes its energy
    by the Doppler shift when a moving mirror throws it back.
    """
    # The time light takes to cross the box once.
    half = length / _c

    def meet(since, near, far, way):
        """When light that left one mirror at `since` reaches the other."""
        # It must cover c (t - since) = way * (far + push t^2 / 2 - near).
        a, b, c = way * push / 2, -_c, _c * since + way * (far - near)
        return 2 * c / (-b + sqrt(b**2 - 4 * a * c))

    def bounce(carried, speed):
        """The energy of light after a mirror, which recedes from it at this speed, returns it."""
        return doppler(doppler(carried, speed), speed)

    # Up: the pulse leaves the floor one crossing before the box is at rest. The
    # top mirror, then moving with the box at push times the time, throws it
    # back.
    up = meet(-half, push * half**2 / 2, length, 1)
    after_top = bounce(energy_, push * up)

    # Down: the floor, which moves towards the pulse, throws it back up with
    # more energy.
    down = meet(up, length + push * up**2 / 2, 0 * length, -1)
    after_floor = bounce(after_top, -push * down)

    # In all, the mirrors give the light this much momentum, and the push must
    # make it up.
    # Each bounce turns the momentum around, so a mirror takes what came and what left.
    given = (after_top + after_floor) / _c - (energy_ + after_top) / _c

    # Over the time of the round trip that is a force, and a force per push is a
    # mass.
    return given / (down + half) / push


def _gentle_push(energy_, length, push):
    """The box picks up less than a millionth of light speed while light crosses it."""
    return push * length * 1_000_000 < _c**2


@reduction(
    of=_weigh_a_box_of_light,
    when=_gentle_push,
    # A joule in a metre at about Earth's gravity; about a gram's worth of
    # energy in a kilometre; an electronvolt, the energy of one electron through
    # a volt, in a nanometre, pushed hard.
    tried=[
        (quantity("1 J"), quantity("1 m"), quantity("9.8 m s^-2")),
        (quantity("90 TJ"), quantity("1 km"), quantity("1 m s^-2")),
        (quantity("1 eV"), quantity("1 nm"), quantity("1e15 m s^-2")),
    ],
    within=exact("1e-6"),
)
def mass_of_trapped_energy(energy_, length, push):
    """Energy held inside a body resists a push like a mass of energy / c^2: E = m c^2.

    Neither the size of the body nor the strength of the push matters.
    """
    return energy_ / _c**2


# A kilogram, and three fifths of light speed, where gamma is exactly 5/4.
_kilogram = quantity("1 kg")
_fast = _c * exact("3/5")


@theorem
def energy_and_momentum_fit_together():
    """At three fifths of light speed, energy and momentum still fit E^2 = (p
    c)^2 + (m c^2)^2.
    """
    return energy_momentum(energy(_kilogram, _fast), momentum(_kilogram, _fast), _kilogram)


@theorem
def a_kilogram_of_light_is_a_kilogram():
    """The mass that its light gives a box is the mass that `mechanics` gives that energy."""
    held = _mechanics.rest_energy(_kilogram)
    return mass_of_trapped_energy(held, quantity("1 m"), quantity("1 m s^-2")) == _kilogram


@theorem
def a_violent_push_shakes_the_light_too_much():
    """Its energy then changes by so much on each trip that no single energy describes it."""
    case = quantity("1 J"), quantity("1 m"), quantity("1e15 m s^-2")
    return not mass_of_trapped_energy.applies(*case) and (
        mass_of_trapped_energy.gap(*case) > exact("0.001")
    )


@theorem
def light_carries_momentum():
    """A joule of light carries a joule over c of momentum, though it has no
    mass.
    """
    return energy_momentum(quantity("1 J"), quantity("1 J") / _c, quantity("0 kg"))


@theorem
def at_low_speed_this_agrees_with_newton():
    """The limit in which the `mechanics` program holds: here, one kilometre per second."""
    speed = quantity("1 km/s")
    newton, einstein = _mechanics.kinetic_energy(_kilogram, speed), kinetic_energy(_kilogram, speed)
    return abs(einstein - newton) < newton * exact("1e-10")


@theorem
def first_order_energy_is_newtons_kinetic_energy():
    """At zero squared-speed scale, the total energy has coefficient m v² / 2.

    The scale eps multiplies v² in the Lorentz factor. At eps = 0 the factor's
    square root has argument one for every finite speed parameter. This is an
    exact coefficient in the expansion about rest.
    """
    eps, mass_, speed = unknown("eps"), unknown("m", "kg"), unknown("v", "m/s")
    radicand = 1 - eps * (speed / _c) ** 2
    with given(radicand > 0):
        total = mass_ * _c**2 / sqrt(radicand)
    return show(first_order(total, eps) == mass_ * speed**2 / 2)


@theorem
def at_high_speed_newton_falls_short():
    """At three fifths of light speed, the true energy of motion is over 1.38
    times Newton's.
    """
    newton = _kilogram * _fast**2 / 2
    return kinetic_energy(_kilogram, _fast) > newton * exact("1.38")


@theorem
def a_source_moving_away_looks_redder():
    """Light from a source receding at three fifths of light speed arrives at
    half its frequency.

    Redder light has a lower frequency.
    """
    return doppler(quantity("100 Hz"), _fast) == quantity("50 Hz")


@theorem
def momentum_follows_from_kinetic_energy():
    """Momentum worked out from the energy of motion is the momentum worked out
    from the speed.
    """
    return agrees(
        momentum_from_kinetic_energy(_kilogram, kinetic_energy(_kilogram, _fast)),
        momentum(_kilogram, _fast),
    )


_particles = use("particles")
_electron_rest_energy = _particles.electron.mass * _c**2
_thomson = use("constants").thomson_cross_section_codata
_DWEK = (
    "Dwek and Krennrich, The extragalactic background light and the gamma-ray opacity of the"
    " universe, Astropart. Phys. 43, 112 (2013), equations (5), (7) and (8), arXiv:1209.4661,"
    " doi:10.1016/j.astropartphys.2012.09.003"
)
_URRY = (
    "Urry and Padovani, Unified schemes for radio-loud active galactic nuclei, Publ. Astron. Soc."
    " Pac. 107, 803 (1995), equations (A1), (B5) and (1) of section 4.1, arXiv:astro-ph/9506063,"
    " doi:10.1086/133630"
)


def pair_threshold_energy(gamma_energy, cos_angle):
    """The least energy a background photon needs to make an electron and a positron when it meets
    a gamma ray of this energy at this angle between their paths.
    """
    if not gamma_energy > 0 * gamma_energy:
        raise ChemError(f"the gamma-ray energy must be above zero: it is {gamma_energy}")
    if not -1 <= cos_angle < 1:
        raise ChemError(
            f"two photons must not chase each other, so the cosine between them lies in [-1, 1), "
            f"not {cos_angle}"
        )
    return 2 * _electron_rest_energy**2 / (gamma_energy * (1 - cos_angle))


def pair_speed_squared(gamma_energy, background_energy, cos_angle):
    """The squared speed, as a fraction of light speed, that each member of the pair carries in the
    frame where the two photons meet head on.
    """
    if not background_energy > 0 * background_energy:
        raise ChemError(
            f"the background-photon energy must be above zero: it is {background_energy}"
        )
    return 1 - pair_threshold_energy(gamma_energy, cos_angle) / background_energy


def _above_the_pair_threshold(speed_squared, gamma_energy, background_energy, cos_angle):
    """The two photons bring more than twice the squared electron rest energy to their meeting, and
    they do not chase each other.

    Two photons travelling the same way carry no invariant mass however energetic they are, so a
    cosine of one is refused at every energy, not merely at low ones.
    """
    return (
        gamma_energy > 0 * gamma_energy
        and background_energy > 0 * background_energy
        and -1 <= cos_angle < 1
        and gamma_energy * background_energy * (1 - cos_angle) > 2 * _electron_rest_energy**2
    )


@law(when=_above_the_pair_threshold, source=_DWEK)
def light_that_makes_a_pair_leaves_its_members_rest_energy_behind(
    speed_squared, gamma_energy, background_energy, cos_angle
):
    """What the new pair does not carry away as motion is the rest energy of its two members.

    Equation (7) takes the speed from the threshold of equation (5); putting it back recovers the
    invariant the two photons brought, so this holds wherever a pair can be made at all.
    """
    return agrees(
        (1 - speed_squared) * gamma_energy * background_energy * (1 - cos_angle),
        2 * _electron_rest_energy**2,
    )


def doppler_factor(beta, gamma, cos_angle):
    """The factor by which bulk motion blueshifts a source's light and hurries its changes."""
    if not gamma > 0:
        raise ChemError(f"the Lorentz factor must be above zero: it is {gamma}")
    if not -1 <= cos_angle <= 1:
        raise ChemError(f"the cosine of the viewing angle lies in [-1, 1]: it is {cos_angle}")
    if not 0 <= beta < 1:
        raise ChemError(f"the bulk speed must be a fraction of light speed below one: it is {beta}")
    return 1 / (gamma * (1 - beta * cos_angle))


def radiative_compactness(luminosity, radius):
    """How thick a source of this luminosity and size is to its own gamma rays."""
    if not radius > 0 * radius:
        raise ChemError(f"the radius must be above zero: it is {radius}")
    if not luminosity > 0 * luminosity:
        raise ChemError(f"the luminosity must be above zero: it is {luminosity}")
    return luminosity * _thomson / (radius * _electron_rest_energy * _c)


def variability_size_limit(beta, gamma, cos_angle, observed_interval):
    """The largest region that can brighten as one within an observed flare of this length.

    Light crosses the region in no longer than the flare lasts in the source's own frame, and that
    frame's clock runs slow by the Doppler factor, which is how the factor enters a size.
    """
    if not observed_interval > 0 * observed_interval:
        raise ChemError(f"the flare must last longer than no time: it is {observed_interval}")
    return _c * doppler_factor(beta, gamma, cos_angle) * observed_interval


def _a_beamed_blob(observed_flux, emitted_flux, beta, gamma, cos_angle):
    """A discrete blob moves below light speed with the matching Lorentz factor, radiating the same
    in every direction in its own frame, and is seen at a real angle.

    A smooth continuous jet is a different case, not this one: Lorentz contraction of the emitting
    volume takes one power off the exponent, which the source gives as three in place of four.
    """
    return (
        all(_spacetime.boost_range(beta, gamma))
        and -1 <= cos_angle <= 1
        and emitted_flux > 0 * emitted_flux
        and observed_flux > 0 * observed_flux
    )


@law(when=_a_beamed_blob, source=_URRY)
def a_moving_blob_brightens_as_the_fourth_power_of_its_doppler_factor(
    observed_flux, emitted_flux, beta, gamma, cos_angle
):
    """Taken across the whole band, a blob's flux is its rest-frame flux times the Doppler factor
    raised to the fourth, by equation (B5).

    Three powers come from the solid angle and the arrival rate, and the fourth from the photon
    energies, which is why the broadband exponent needs no spectral index.
    """
    return agrees(observed_flux, doppler_factor(beta, gamma, cos_angle) ** 4 * emitted_flux)


def _a_flaring_blob(compactness, luminosity, interval, beta, gamma, cos_angle):
    """A blob that brightens below light speed, with a flare of some length and a luminosity, seen
    at a real angle.

    The same continuous jet is refused here as for the flux, since this bound inherits that one's
    fourth power.
    """
    return (
        all(_spacetime.boost_range(beta, gamma))
        and -1 <= cos_angle <= 1
        and luminosity > 0 * luminosity
        and interval > 0 * interval
        and compactness > 0
    )


@law(when=_a_flaring_blob, source=_URRY)
def beaming_thins_a_flare_as_the_fifth_power_of_its_doppler_factor(
    compactness, luminosity, interval, beta, gamma, cos_angle
):
    """A flare's own compactness is its apparent one cut by the Doppler factor to the fifth, which
    is equation (1) of section 4.1.

    Four powers come from the luminosity and the fifth from the size, because the region may be as
    large as light crosses in the source-frame flare, which is the observed flare stretched by the
    same factor.
    """
    factor = doppler_factor(beta, gamma, cos_angle)
    return agrees(
        compactness,
        luminosity * _thomson / (factor**5 * interval * _electron_rest_energy * _c**2),
    )


@theorem
def a_tera_electronvolt_gamma_ray_pairs_on_an_infrared_photon_but_not_on_a_radio_one():
    """A head-on electronvolt photon is above the pair threshold for a gamma ray of a teraelectron
    volt, and a milli-electronvolt one is far below it.

    The threshold energy for the gamma ray is the squared electron rest energy divided by its own,
    which the pair-making case clears by nearly a factor of four.
    """
    gamma_energy, head_on = quantity("1 TeV"), -1
    background = quantity("1 eV")
    threshold = pair_threshold_energy(gamma_energy, head_on)
    speed_squared = pair_speed_squared(gamma_energy, background, head_on)
    case = (speed_squared, gamma_energy, background, head_on)
    chasing = (speed_squared, gamma_energy, background, 1)
    law_ = light_that_makes_a_pair_leaves_its_members_rest_energy_behind
    return (
        threshold < background
        and not pair_speed_squared(gamma_energy, quantity("1 meV"), head_on) > 0
        and law_(*case)
        and law_.applies(*case)
        and not law_.applies(*chasing)
    )


@theorem
def the_printed_peak_speed_and_the_printed_peak_energy_do_not_quite_meet():
    """At the peak speed the source prints, seven tenths of light speed, the threshold relation puts
    a head-on pair at 1.02 teraelectronvolt-electronvolts, not the 1.07 of equation (8).

    The two printed statements are each other's only check here, and they disagree by about four
    parts in a hundred. Maximising the cross-section of equation (6) numerically outside this
    program puts its peak at a speed of 0.7013, which backs the printed seven tenths and so leaves
    the constant of equation (8) as the rounded one. The theorem records the gap rather than
    splitting it, since neither value is this program's to choose.
    """
    peak_speed_squared = exact("49/100")
    unit = quantity("1 TeV") * quantity("1 eV")
    implied = 2 * _electron_rest_energy**2 / (1 - peak_speed_squared) / unit
    printed = exact("107/100")
    return (
        exact("1023/1000") < implied < exact("1025/1000")
        and not agrees(implied, printed)
        and printed > implied * exact("104/100")
    )


@theorem
def a_blob_seen_head_on_at_three_fifths_of_light_speed_halves_its_own_flare():
    """At three fifths of light speed, approached head on, the Doppler factor is one half, so the
    blob looks a sixteenth as bright and its flare thirty-two times less compact.

    The two routes to that compactness are held against each other: the law's fifth power, and the
    definition applied to the blob's own luminosity and to the largest region its flare allows.
    Taking the size as the flare divided by the Doppler factor, as section 4.1's prose has it
    rather than its equation (1), would give a third power here instead of a fifth.
    """
    beta, stretch, head_on = exact("3/5"), exact("5/4"), -1
    factor = doppler_factor(beta, stretch, head_on)
    luminosity, interval = quantity("1e40 W"), quantity("1 s")
    emitted, observed = quantity("1 W/m^2"), quantity("1 W/m^2") / 16
    own_size = variability_size_limit(beta, stretch, head_on, interval)
    own_luminosity = luminosity / factor**4
    by_definition = radiative_compactness(own_luminosity, own_size)
    by_law = luminosity * _thomson / (factor**5 * interval * _electron_rest_energy * _c**2)
    flux = (observed, emitted, beta, stretch, head_on)
    flare = (by_definition, luminosity, interval, beta, stretch, head_on)
    luminal = (by_definition, luminosity, interval, 1, stretch, head_on)
    brighten = a_moving_blob_brightens_as_the_fourth_power_of_its_doppler_factor
    thin = beaming_thins_a_flare_as_the_fifth_power_of_its_doppler_factor
    return (
        factor == exact("1/2")
        and own_size == _c * quantity("1 s") / 2
        and agrees(by_definition, by_law)
        and brighten(*flux)
        and brighten.applies(*flux)
        and not brighten.applies(*(observed, emitted, 1, stretch, head_on))
        and thin(*flare)
        and thin.applies(*flare)
        and not thin.applies(*luminal)
    )
