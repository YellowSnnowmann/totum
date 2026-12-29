"""How a cool star's turning sets the activity of its magnetic field.

A star with an outer convective zone makes its field by a dynamo, and the faster it turns for the
time its convection takes to turn over, the more it makes. That ratio is the Rossby number,
Ro = P / tau_c. Noyes, Hartmann, Baliunas, Duncan and Vaughan (Astrophys. J. 279, 763, 1984,
doi:10.1086/161945) found that the light of calcium H and K from a star's chromosphere, as a share
R'_HK of all its light, is close to one function of Ro for every star of type F to K on the main
sequence, once tau_c is the turnover time near the bottom of the convective zone.

`turnover_time` is their fit to it, equation 4, from the colour B - V. `rossby_number` is
P / tau_c. `activity_follows_the_rossby_number` is their fit, equation 3, log(P / tau_c) =
0.324 - 0.400 y - 0.283 y^2 - 1.325 y^3 with y = log(1e5 R'_HK), which the stars follow to 0.08 in
log(P / tau_c) (section IV c). Activity rises steeply as Ro falls, then more and more slowly: the
paper names a saturation of the field or of the H and K light as possible causes, but gives no
level at which it stops.

All of it is a fit to 41 stars of B - V from 0.44 to 1.38, with few redder than 1.0.
"""

_NOYES = (
    "Noyes, Hartmann, Baliunas, Duncan and Vaughan, Rotation, convection, and magnetic activity "
    "in lower main-sequence stars, Astrophys. J. 279, 763 (1984), doi:10.1086/161945, equation "
    "3: log(P / tau_c) = 0.324 - 0.400 y - 0.283 y^2 - 1.325 y^3, y = log(1e5 R'_HK), with "
    "tau_c from equation 4"
)

_TEN = log(10)


def _plain(**values):
    """Refuse a value that is not a plain number."""
    for name, x in values.items():
        fine = isinstance(x, int | type(exact(1))) and not isinstance(x, bool)
        fine = fine or (isinstance(x, Quantity) and x.dimension == pi.dimension)
        if not fine:
            raise ChemError(f"the {name} must be a plain number: it is {x!r}")


def _period(period):
    """Refuse a period that is not a time above zero."""
    if not (isinstance(period, Quantity) and period.dimension == quantity("1 s").dimension):
        raise ChemError(f"the period must be a time: it is {period!r}")
    if not period > 0 * period:
        raise ChemError(f"the period must be above zero, not {period}")


def turnover_time(colour):
    """tau_c from B - V, equation 4: log tau_c = 1.362 - 0.166 x + 0.025 x^2 - 5.323 x^3 for
    x = 1 - (B - V) above zero, and 1.362 - 0.14 x below, in days."""
    _plain(colour=colour)
    x = 1 - colour
    if x > 0:
        power = exact("1.362") - exact("0.166") * x + exact("0.025") * x**2 - exact("5.323") * x**3
    else:
        power = exact("1.362") - exact("0.14") * x
    return quantity("1 day") * exp(power * _TEN)


def rossby_number(period, colour):
    """Ro = P / tau_c: the turning period over the turnover time of the convection."""
    _period(period)
    return period / turnover_time(colour)


def _log_rossby(activity):
    """Equation 3: log(P / tau_c) from R'_HK."""
    y = log(100000 * activity) / _TEN
    return exact("0.324") - exact("0.400") * y - exact("0.283") * y**2 - exact("1.325") * y**3


def _reaches(x, low, high):
    """Whether x could lie from low to high. At an end its bound and the end's overlap, and no
    comparison can say on which side it lies, so a value whose bound reaches the span is in it."""
    x, low, high = (quantity("1") * v for v in (x, low, high))
    return low.least <= x.most and x.least <= high.most


def _fitted(activity, colour):
    """True when the star is among those the fit was made from, its ends included."""
    _plain(activity=activity, colour=colour)
    return _reaches(colour, exact("0.4"), exact("1.4")) and _reaches(
        activity, exp(exact("-5.2") * _TEN), exp(exact("-4.2") * _TEN)
    )


def period_from_activity(activity, colour):
    """The turning period that equations 3 and 4 give a star from its R'_HK and its B - V, as
    the paper uses them to predict periods (section IV c)."""
    if not _fitted(activity, colour):
        raise ChemError(
            "the fit is for B - V from 0.4 to 1.4 and log R'_HK from -5.2 to -4.2, "
            f"not {colour} and {activity}"
        )
    return turnover_time(colour) * exp(_log_rossby(activity) * _TEN)


def _activity_range(activity, period, colour):
    """B - V is from 0.4 to 1.4, R'_HK is from 10^-5.2 to 10^-4.2, the span of the stars the fit
    was made from, and the period is above zero. A value whose bound reaches an end of a span is
    in it."""
    _period(period)
    return _fitted(activity, colour)


@law(when=_activity_range, source=_NOYES)
def activity_follows_the_rossby_number(activity, period, colour):
    """A cool star's chromospheric H and K light, as a share R'_HK of all its light, is set by its
    Rossby number P / tau_c: log(P / tau_c) = 0.324 - 0.400 y - 0.283 y^2 - 1.325 y^3, with
    y = log(1e5 R'_HK).

    `activity` is R'_HK, `period` P the star's turning period, and `colour` its B - V, from which
    tau_c follows. Approximate: a fit to 41 stars on the main sequence, which scatter about it by
    0.08 in log(P / tau_c), a factor of 1.2 in the period.
    """
    scatter = exact("0.08") * _TEN
    return abs(log(rossby_number(period, colour)) - _log_rossby(activity) * _TEN) <= scatter


@theorem
def the_sun_turns_in_about_25_days_as_its_activity_says():
    """The Sun has B - V = 0.66 and log R'_HK = -4.937 (table 1 of the paper). Equations 3 and 4
    give a period of 24.9 days, the 24.8 days of table 1, and it is seen to turn in 25.4 days."""
    sun = exp(exact("-4.937") * _TEN)
    period = period_from_activity(sun, exact("0.66"))
    return quantity("24.5 day") < period < quantity("25.2 day") and (
        activity_follows_the_rossby_number(sun, quantity("25.4 day"), exact("0.66"))
    )


@theorem
def sixty_one_ursae_majoris_turns_faster_and_is_more_active():
    """61 UMa (HD 101501) has B - V = 0.72 and log R'_HK = -4.548 (table 1): the fit gives 14.6
    days, the 14.5 of table 1, against the 17.1 days that it is seen to turn in, within the 0.08
    scatter of the fit. Its Rossby number, 1.1, is below the Sun's, 2.0."""
    star = exp(exact("-4.548") * _TEN)
    period = period_from_activity(star, exact("0.72"))
    sun = rossby_number(quantity("25.4 day"), exact("0.66"))
    own = rossby_number(quantity("17.1 day"), exact("0.72"))
    return (
        quantity("14.3 day") < period < quantity("14.8 day")
        and activity_follows_the_rossby_number(star, quantity("17.1 day"), exact("0.72"))
        and own < sun
    )


@theorem
def activity_grows_ever_more_slowly_as_the_rossby_number_falls():
    """In the quietest stars, raising R'_HK by 0.2 dex, from 10^-5.2 to 10^-5, takes the Rossby
    number down by 0.08 dex; in the most active, from 10^-4.4 to 10^-4.2, it takes 0.55 dex. The
    rise flattens about seven times over: "the rate of increase is large for large Rossby number
    and becomes less for small Rossby number" (section IV a)."""

    def level(power):
        return exp(power * _TEN)

    quiet = _log_rossby(level(exact("-5.2"))) - _log_rossby(level(-5))
    active = _log_rossby(level(exact("-4.4"))) - _log_rossby(level(exact("-4.2")))
    return (
        exact("0.07") < quiet < exact("0.09")
        and exact("0.54") < active < exact("0.56")
        and active > 6 * quiet
    )


@theorem
def the_fit_holds_only_for_the_stars_it_was_made_from():
    """A case on each side of the range: the Sun is inside it, and so are the ends, 10^-5.2 and
    10^-4.2; a star bluer than B - V = 0.4, or more active than 10^-4.2, is not."""
    sun = exp(exact("-4.937") * _TEN)
    loud = exp(exact("-3.5") * _TEN)
    day = quantity("25.4 day")
    return (
        activity_follows_the_rossby_number.applies(sun, day, exact("0.66"))
        and all(
            activity_follows_the_rossby_number.applies(exp(end * _TEN), day, exact("0.66"))
            for end in (exact("-5.2"), exact("-4.2"))
        )
        and not activity_follows_the_rossby_number.applies(sun, day, exact("0.3"))
        and not activity_follows_the_rossby_number.applies(loud, day, exact("0.66"))
    )
