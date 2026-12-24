"""Reaction network certificates: the matrix, what it conserves, and its deficiency.

`check_network_certificate` rebuilds a formal network's stoichiometric matrix, a conservation
basis, the deficiency, and reversibility, with its own row reduction. Each operation of the row
reduction on two numbers, and each complex that a search for what a reaction reaches visits, is
charged to the current budget before it is done (ADR 129).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Mapping, Sequence
from fractions import Fraction
from math import gcd

from .core import Json, _ask, _only
from .rational import _total
from .work import (
    _TERM,
    _divide_numbers,
    _multiply_numbers,
    _spend,
    _subtract_numbers,
    bounded_by_size,
)


def _network_rank(rows: Sequence[Sequence[Fraction]]) -> int:
    """Find a matrix rank with exact row reduction, without using the network solver."""
    matrix = [list(row) for row in rows]
    if not matrix:
        return 0
    rank = 0
    for column in range(len(matrix[0])):
        _spend(_TERM * (len(matrix) - rank))
        pivot = next((row for row in range(rank, len(matrix)) if matrix[row][column]), None)
        if pivot is None:
            continue
        matrix[rank], matrix[pivot] = matrix[pivot], matrix[rank]
        divisor = matrix[rank][column]
        matrix[rank] = [_divide_numbers(value, divisor) for value in matrix[rank]]
        for row in range(len(matrix)):
            if row == rank:
                continue
            factor = matrix[row][column]
            matrix[row] = [
                _subtract_numbers(value, _multiply_numbers(factor, pivot_value))
                for value, pivot_value in zip(matrix[row], matrix[rank], strict=True)
            ]
        rank += 1
        if rank == len(matrix):
            break
    return rank


@bounded_by_size
def check_network_certificate(data: Json) -> None:
    """Rebuild a formal network's matrix, conservation basis, deficiency, and reversibility.

    The payload contains only species names and reactant/product complexes, plus the answers that
    `networks.py` returned. This checker derives the stoichiometric matrix and graph from those
    complexes, then verifies each answer with exact arithmetic and graph traversal.
    """
    _ask(type(data) is dict, "a network certificate is not written as its fields")
    fields: tuple[str, ...] = (
        "species",
        "reactions",
        "stoichiometry",
        "conservation",
        "deficiency",
        "weakly_reversible",
    )
    ambient = data.get("ambient_species", [])
    if "ambient_species" in data:
        _ask(type(ambient) is list and bool(ambient), "give the declared ambient species")
        fields = (*fields, "ambient_species")
    _only(
        data,
        fields,
        "a network certificate has a field that is not read",
    )
    _ask(set(data) == set(fields), "a network certificate is missing a field")
    species = data["species"]
    _ask(
        type(species) is list
        and bool(species)
        and all(type(name) is str and name.strip() for name in species)
        and len(set(species)) == len(species),
        "network species are not distinct names",
    )
    reactions = data["reactions"]
    _ask(
        type(reactions) is list and (bool(reactions) or bool(ambient)),
        "a network certificate has no reactions",
    )
    complexes: set[tuple[int, ...]] = set()
    checked: list[tuple[tuple[int, ...], tuple[int, ...]]] = []
    for pair in reactions:
        _ask(
            type(pair) is list and len(pair) == 2, "a certified reaction is not a pair of complexes"
        )
        sides = []
        for side in pair:
            _ask(
                type(side) is list
                and len(side) == len(species)
                and all(type(coefficient) is int and coefficient >= 0 for coefficient in side),
                "a certified complex has invalid coefficients",
            )
            sides.append(tuple(side))
        left, right = sides
        _ask(left != right, "a certified reaction does not change its complex")
        checked.append((left, right))
        complexes.update((left, right))
    _ask(
        ambient
        == [
            name
            for index, name in enumerate(species)
            if not any(left[index] or right[index] for left, right in checked)
        ],
        "a certified species does not occur in any complex or is incorrectly declared ambient",
    )

    matrix = [[right[row] - left[row] for left, right in checked] for row in range(len(species))]
    written_matrix = data["stoichiometry"]
    _ask(
        type(written_matrix) is list
        and len(written_matrix) == len(matrix)
        and all(
            type(row) is list
            and len(row) == len(checked)
            and all(type(value) is int for value in row)
            for row in written_matrix
        )
        and written_matrix == matrix,
        "the stoichiometric matrix does not follow from the formal complexes",
    )
    rank = _network_rank([[Fraction(value) for value in row] for row in matrix])

    links: dict[tuple[int, ...], set[tuple[int, ...]]] = {}
    edges: dict[tuple[int, ...], set[tuple[int, ...]]] = {}
    for left, right in checked:
        links.setdefault(left, set()).add(right)
        links.setdefault(right, set()).add(left)
        edges.setdefault(left, set()).add(right)

    def reachable(
        graph: Mapping[tuple[int, ...], set[tuple[int, ...]]], start: tuple[int, ...]
    ) -> set[tuple[int, ...]]:
        found = {start}
        waiting = [start]
        while waiting:
            _spend(_TERM)
            for neighbor in graph.get(waiting.pop(), set()) - found:
                found.add(neighbor)
                waiting.append(neighbor)
        return found

    components = 0
    unseen = set(links)
    while unseen:
        one = next(iter(unseen))
        unseen.difference_update(reachable(links, one))
        components += 1
    deficiency = len(complexes) - components - rank
    _ask(
        type(data["deficiency"]) is int and data["deficiency"] == deficiency,
        "network deficiency does not follow from its complexes and stoichiometry",
    )
    weakly_reversible = all(left in reachable(edges, right) for left, right in checked)
    _ask(
        type(data["weakly_reversible"]) is bool and data["weakly_reversible"] == weakly_reversible,
        "network weak reversibility does not follow from its directed reactions",
    )

    forms = data["conservation"]
    _ask(type(forms) is list, "network conservation forms are not a list")
    vectors: list[list[Fraction]] = []
    for form in forms:
        _ask(type(form) is list and len(form) == len(species), "a conservation form has wrong size")
        vector = []
        for pair in form:
            _ask(
                type(pair) is list
                and len(pair) == 2
                and type(pair[0]) is int
                and type(pair[1]) is int
                and pair[1] > 0
                and gcd(abs(pair[0]), pair[1]) == 1,
                "a conservation coefficient is not a reduced exact fraction",
            )
            vector.append(Fraction(pair[0], pair[1]))
        _ask(
            all(
                _total(
                    _multiply_numbers(weight, change)
                    for weight, change in zip(vector, column, strict=True)
                )
                == 0
                for column in zip(*matrix, strict=True)
            ),
            "a returned conservation form changes in a reaction",
        )
        vectors.append(vector)
    _ask(
        len(vectors) == len(species) - rank and _network_rank(vectors) == len(vectors),
        "returned conservation forms do not span the complete left kernel",
    )
