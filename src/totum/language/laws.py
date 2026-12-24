"""The word that states a rule of nature: `law`, with its range and its `Law` record."""

from collections.abc import Callable, Sequence
from dataclasses import dataclass
from typing import overload

from totum.certificates.names import _LONGEST_NAME, _TOO_LONG
from totum.checking.evidence import (
    note,
)
from totum.checking.library_inputs import boolean_number, check_case
from totum.errors import ChemError
from totum.laws.derivations import LawDeclaration, declare
from totum.prover import (
    Claim,
    Guard,
    Unknown,
    show,
)


@dataclass(frozen=True)
class Law:
    """A rule of nature, stated as a test or a comparison of unknowns.

    `when` takes the same case and says whether it is inside the law's range.
    `always` records why no narrower range is stated; it is not part of the proof.
    """

    name: str
    statement: str
    test: Callable[..., object]
    when: Callable[..., object] | None = None
    standing: str | None = None
    source: str = ""
    declaration: LawDeclaration | None = None
    always: str | None = None

    def applies(self, *case: object) -> bool:
        """Whether a concrete case is inside the range of this law."""
        if boolean_number(self.test, case) is not None:
            return False
        if self.declaration is not None:
            return self.declaration.applies(case)
        return in_range(self.name, self.when, case)

    def __call__(self, *case: object) -> bool | Claim:
        """Test a concrete case or state a comparison on unknowns inside the law's range."""
        check_case(self.test, case)
        symbolic = any(isinstance(argument, Unknown) for argument in case)
        if symbolic:
            if self.declaration is not None:
                return self.declaration.bind(case, self._prove_range)
            return self._apply_to_unknowns(case)
        with Guard() as range_check:  # Outside the range it is refused, and picks no formula.
            inside = range_check.passed(self.applies(*case))
        if not inside:
            raise self._outside_range()
        note(law=True)
        if self.declaration is not None:
            return self.declaration.evaluate(case)
        return _yes_or_no(self.name, self.test(*case))

    def _apply_to_unknowns(self, case: tuple[object, ...]) -> bool | Claim:
        if self.when is not None:
            with Guard() as range_check:
                inside = self.when(*case)
                if isinstance(inside, Claim):
                    self._prove_range(inside)
                    range_check.passed(True)
                elif not range_check.passed(_yes_or_no(self.name, inside)):
                    raise self._outside_range()
        answer = self.test(*case)
        if isinstance(answer, Claim):
            return answer
        return _yes_or_no(self.name, answer)

    def _prove_range(self, condition: Claim) -> None:
        try:
            show(condition)
        except ChemError as error:
            raise ChemError(f"the range of law '{self.name}' is not proved: {error}") from error

    def _outside_range(self) -> ChemError:
        reason = " ".join((self.when.__doc__ or "").split())
        return ChemError(f"law '{self.name}' does not cover this case; it holds when: {reason}")


def in_range(name: str, when: Callable[..., object] | None, case: tuple[object, ...]) -> bool:
    """Whether a case is inside a range, which is everything if there is none."""
    return when is None or _yes_or_no(name, when(*case))


def _yes_or_no(name: str, answer: object) -> bool:
    if not isinstance(answer, bool):
        raise ChemError(f"'{name}' must return True or False, not {answer!r}")
    return answer


@overload
def law(test: Callable[..., object], /) -> Law:
    """Used bare, `@law` turns a test function into a `Law` with no range."""


@overload
def law(
    *,
    when: Callable[..., object] | None = None,
    over: Sequence[object] = (),
    source: str | None = None,
    fitted_on: str | None = None,
    from_: Sequence[object] = (),
    example: Sequence[object] = (),
    always: str | None = None,
    context: Sequence[object] = (),
    assuming: Callable[..., object] | None = None,
    agreement: bool = False,
) -> Callable[[Callable[..., object]], Law]:
    """Declare a law with its range and any provenance or premises."""


def law(
    test: Callable[..., object] | None = None,
    /,
    *,
    when: Callable[..., object] | None = None,
    over: Sequence[object] = (),
    source: str | None = None,
    fitted_on: str | None = None,
    from_: Sequence[object] = (),
    example: Sequence[object] = (),
    always: str | None = None,
    context: Sequence[object] = (),
    assuming: Callable[..., object] | None = None,
    agreement: bool = False,
) -> Law | Callable[[Callable[..., object]], Law]:
    """State a law of nature. Its docstring says what it claims and when it applies.

    Totum takes a law as given: defining one does not show that nature obeys it.

        @law
        def charge_is_conserved(r):
            "A reaction neither creates nor destroys net charge."
            return charge(r.reactants) == charge(r.products)

    If the range of a law can be computed, give it as `@law(when=...)`: a function that takes
    the same case, with a docstring that names the range. Cases outside it are then errors.
    If a law holds everywhere, `@law(always=...)` gives the reason there is no narrower range.
    The reason does not prove the law; it makes the scope of the claim explicit.
    """
    if when is not None and always is not None:
        raise ChemError("a law cannot have both a range and an everywhere reason")
    if always is not None and (not isinstance(always, str) or not always.strip()):
        raise ChemError("the everywhere reason for a law must be nonempty text")

    def declared(test: Callable[..., object]) -> Law:
        statement = (test.__doc__ or "").strip()
        name = test.__name__
        if len(name) > _LONGEST_NAME:
            raise ChemError(_TOO_LONG)
        if not statement:
            raise ChemError(f"law '{name}' needs a docstring saying what it claims")
        if when is not None and not (when.__doc__ or "").strip():
            raise ChemError(f"the range of law '{name}' needs a docstring naming it")
        markings = (source is not None, fitted_on is not None, bool(from_))
        if (context or assuming is not None) and not from_:
            raise ChemError(f"only a derived law can declare proof context for '{name}'")
        if not any(markings) and not over and not example and not agreement:
            return Law(name, statement, test, when, always=always)
        if sum(markings) != 1:
            raise ChemError(f"law '{name}' needs one of source=, fitted_on=, or from_=")
        if not over and (from_ or example or agreement):
            raise ChemError(f"law '{name}' needs over= to declare its comparison")
        standing = "derived" if from_ else "core" if source is not None else "empirical"
        citation = source if source is not None else fitted_on
        if standing != "derived" and (not isinstance(citation, str) or not citation.strip()):
            raise ChemError(f"law '{name}' needs a source or a reference to its fitted data")
        declaration = (
            declare(
                test,
                when,
                over,
                from_,
                example,
                context=context,
                assuming=assuming,
                agreement=agreement,
            )
            if over
            else None
        )
        return Law(
            name, statement, test, when, standing, citation or "", declaration, always=always
        )

    return declared if test is None else declared(test)
