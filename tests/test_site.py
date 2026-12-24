"""The part of the website that is Python: how it checks a program in the browser."""

import json
import re
import subprocess
import sys
from collections.abc import Callable
from dataclasses import fields
from pathlib import Path
from runpy import run_path
from typing import Any

import pytest

from totum.checking.evidence import Evidence

MARKS = [
    field.name
    for field in fields(Evidence)
    if field.name
    not in (
        "claim",
        "paths",
        "unknowns",
        "fixed_unknowns",
        "outside_modules",
        "sources",
        "contexts",
        # The side a question was answered by: what was shown, not something the claim rests on.
        "answers",
        # The rates of derivatives in the start: what was worked out, not what it rests on.
        "derivatives",
    )
]
DRIVER = Path(__file__).parent.parent / "site/src/lib/driver.py"


@pytest.fixture
def check_program(monkeypatch: pytest.MonkeyPatch) -> Callable[[str], dict[str, Any]]:
    monkeypatch.syspath_prepend("")  # So that the path which the driver adds is taken away again.
    check = run_path(str(DRIVER))["check_program"]
    return lambda source: json.loads(check("from totum import *\n" + source))


def test_reports_what_holds_and_what_was_printed(
    check_program: Callable[[str], dict[str, Any]],
) -> None:
    found = check_program(
        "assert mass(water) == exact('18.015')\n"
        "@theorem\ndef it_weighs_something():\n"
        "    '''At least a little.'''\n"
        "    return measured('1.0(1) g', source('test-site-scale', 'A scale')) > quantity('0 g')\n"
        "@main\ndef show():\n    print(water)\n"
    )
    assert found["problems"] == []
    assert found["output"] == "H2O\n"
    assert found["claims"] == [
        {"kind": "assert", "name": "mass(water) == exact('18.015')", "about": "", "rests": []},
        {
            "kind": "theorem",
            "name": "it_weighs_something",
            "about": "At least a little.",
            "rests": ["measured"],
            "sources": ["A scale"],
        },
    ]


def test_reports_every_false_claim_with_its_line_and_does_not_start_main(
    check_program: Callable[[str], dict[str, Any]],
) -> None:
    found = check_program(
        "assert 1 == 2\nassert 2 == 3\n@main\ndef show():\n    print('started')\n"
    )
    assert found["problems"] == [
        {"line": 2, "message": "this is false: 1 == 2"},
        {"line": 3, "message": "this is false: 2 == 3"},
    ]
    assert found["output"] == ""


def test_reports_measurement_contexts(
    check_program: Callable[[str], dict[str, Any]],
) -> None:
    found = check_program(
        "source('test-site-scale', 'A scale')\n"
        "reading = measured('1.0(1) m', 'test-site-scale', temperature=quantity('293 K'), "
        "ph=7, organism='Escherichia coli')\n"
        "@theorem\ndef it_is_positive():\n    return reading > quantity('0 m')\n"
    )
    assert found["claims"][0]["contexts"] == ["temperature 293 K, pH 7, organism Escherichia coli"]


def test_a_program_that_exits_is_a_problem_and_not_the_end(
    check_program: Callable[[str], dict[str, Any]],
) -> None:
    assert check_program("raise SystemExit(3)\n")["problems"] == [
        {"line": 1, "message": "SystemExit: 3"}
    ]
    assert check_program("assert 1 == 1\n")["problems"] == []


@pytest.mark.parametrize("mark", MARKS)
def test_says_everything_a_claim_rests_on(
    mark: str, check_program: Callable[[str], dict[str, Any]]
) -> None:
    """A mark that the website left out would make a claim look firmer than it is."""
    special = {
        "sorry": "sorry('later')",
        "assumed": "with given(unknown('x') > 0): pass",
        "limits": "x, w, e = unknown('x'), unknown('w'), unknown('e', above=0)\n"
        "    settles(x, [(x, 0)], at=w, within=e, never_below=0, throughout=[x >= 0])",
    }
    relies = special.get(mark, f"note({mark}=True)")
    found = check_program(
        "from totum.checking.evidence import note\n"
        f"@theorem\ndef it_holds():\n    {relies}\n    return True\n"
    )
    # What settles is always said to do so among what is assumed, too.
    also = ["assumed"] if mark == "limits" else []
    assert found["claims"][0]["rests"] == [*also, mark]
    words = (DRIVER.parent.parent / "components/outcome.tsx").read_text(encoding="utf-8")
    assert re.search(rf'^  {mark}: "[a-z ]+",$', words, re.M), f"say in words what '{mark}' is"


def test_says_on_how_many_paths_a_claim_was_shown(
    check_program: Callable[[str], dict[str, Any]],
) -> None:
    found = check_program(
        "x = unknown('x')\n"
        "@theorem\ndef a_size():\n"
        "    if x > 0:\n        return show(abs(x) == x)\n    return show(abs(x) == -x)\n"
        "assert x**2 >= 0\n"
    )
    assert found["problems"] == []
    assert [claim.get("paths") for claim in found["claims"]] == [None, 2]
    assert [claim["rests"] for claim in found["claims"]] == [[], []]
    page = (DRIVER.parent.parent / "components/outcome.tsx").read_text(encoding="utf-8")
    assert "shown on each of {paths} paths" in page


def test_the_browser_checker_reports_unknown_roles_and_meanings(
    check_program: Callable[[str], dict[str, Any]],
) -> None:
    found = check_program(
        'state = unknown("amount", role="state", description="changing amount")\n'
        'parameter = unknown("total", role="parameter", description="initial amount")\n'
        'constant = unknown("k", role="constant", description="measured rate")\n'
        'tolerance = unknown("epsilon", role="tolerance", description="allowed error")\n'
        'derived = unknown("twice total", role="derived", description="double the total", '
        "definition=2 * parameter)\n"
        "@theorem\ndef nonnegative():\n"
        '    unused = unknown("unused", description="unused amount")\n'
        "    return show(state**2 + parameter**2 + constant**2 + tolerance**2 + derived**2 >= 0)\n"
    )

    assert found["problems"] == []
    unknowns = found["claims"][0]["unknowns"]
    assert {
        one["name"]: (
            one["role"],
            one["description"],
            one["fixed"],
            one["unused"],
        )
        for one in unknowns
    } == {
        "amount": ("state", "changing amount", False, False),
        "total": ("parameter", "initial amount", False, False),
        "k": ("constant", "measured rate", False, False),
        "epsilon": ("tolerance", "allowed error", False, False),
        "twice total": ("derived", "double the total", False, False),
        "unused": ("parameter", "unused amount", False, True),
    }
    outcome = (DRIVER.parent.parent / "components/outcome.tsx").read_text(encoding="utf-8")
    assert "UNKNOWN_ROLES.map" in outcome
    assert re.search(r"fixed by a given equation; consider\s+deriving it", outcome)
    assert "unused in the claim" in outcome


def test_the_browser_checker_marks_unknowns_fixed_by_given_equations(
    check_program: Callable[[str], dict[str, Any]],
) -> None:
    found = check_program(
        'x = unknown("x", role="state", description="position")\n'
        "@theorem\ndef positive_when_fixed():\n"
        "    with given(x == 2):\n"
        "        return show(x > 0)\n"
    )

    assert found["claims"][0]["unknowns"] == [
        {
            "name": "x",
            "role": "state",
            "description": "position",
            "fixed": True,
            "unused": False,
        }
    ]


def test_playground_reports_the_checked_hopf_classification(
    check_program: Callable[[str], dict[str, Any]],
) -> None:
    result = check_program(
        """
x, y, mu = unknown("x"), unknown("y"), unknown("mu")

@theorem
def bifurcation():
    return hopf_at(
        [-y + mu*x - x**3, x], [x, y], mu, [0, 0, 0],
        kind="supercritical", crossing="increasing",
    )
"""
    )
    assert not result["problems"]
    [claim] = result["claims"]
    [proved] = claim["proved"]
    assert "supercritical Hopf bifurcation at (x, y, mu) = (0, 0, 0)" in proved
    assert "trace crosses zero in the increasing direction" in proved


def test_reports_outside_modules_by_name(check_program: Callable[[str], dict[str, Any]]) -> None:
    found = check_program("import random\n@theorem\ndef it_holds():\n    return True\n")
    assert found["problems"] == []
    [claim] = found["claims"]
    assert claim["outside_modules"] == ["random"]


def test_a_gap_is_reported_even_if_its_theorem_was_replaced(
    check_program: Callable[[str], dict[str, Any]],
) -> None:
    """The page once said that the claim holds, as it looked only at the claims that are left."""
    found = check_program(
        "@theorem\ndef same():\n    return sorry('later')\n"
        "@theorem\ndef same():\n    return 1 == 1\n"
    )
    assert found["unproved"] == [{"line": 4, "claim": "theorem 'same'", "why": "later", "file": ""}]
    page = (DRIVER.parent.parent / "components/outcome.tsx").read_text(encoding="utf-8")
    assert "unproved.map" in page
    assert check_program("assert 1 == 1\n")["unproved"] == []


def test_a_gap_in_another_program_says_which(
    check_program: Callable[[str], dict[str, Any]], tmp_path: Path
) -> None:
    other = tmp_path / "plan.totum.py"
    other.write_text("from totum import *\n\n@theorem\ndef step():\n    return sorry('later')\n")
    found = check_program(
        f"plan = use({str(other.with_name('plan'))!r})\n"
        "@theorem\ndef whole():\n    return plan.step()\n"
    )
    assert [(gap["file"], gap["line"]) for gap in found["unproved"]] == [("plan.totum.py", 5)]


def test_the_front_page_repeats_what_the_checker_says() -> None:
    scenes = Path(__file__).parent.parent / "site/scripts/scenes.py"
    answers = scenes.parent.parent / "src/lib/scenes/answers.json"
    assert answers.read_text(encoding="utf-8") == run_path(str(scenes))["text"](), (
        "run `uv run python site/scripts/scenes.py`"
    )


def test_every_link_to_the_site_leads_where_it_is_built_for() -> None:
    """A rename of the repository once moved the site, but not where its pages look for files."""
    root = Path(__file__).parent.parent
    home = json.loads((root / "site/package.json").read_text(encoding="utf-8")).get("homepage")
    assert home, "site/package.json must say in 'homepage' where the site is"
    for name in ("README.md", "pyproject.toml", "site/src/pages/agents.tsx"):
        text = (root / name).read_text(encoding="utf-8")
        links = re.findall(r"https://tinyhumansai\.github\.io/[\w-]*/?", text)
        assert links, f"{name} no longer links to the site"
        assert set(links) == {home}, name
    for name in ("site/vite.config.ts", "site/scripts/prerender.mjs"):
        text = (root / name).read_text(encoding="utf-8")
        assert "homepage" in text, f"{name} must read the address from site/package.json"
        assert "github.io" not in text, name


def test_the_short_guide_for_agents_repeats_what_the_documents_say() -> None:
    root = Path(__file__).parent.parent
    made = run_path(str(root / "site/scripts/llms.py"))
    assert (root / "llms.txt").read_text(encoding="utf-8") == made["short"](), (
        "run `uv run python site/scripts/llms.py`"
    )


def test_the_full_guide_is_made_when_needed_and_never_kept_in_the_repository() -> None:
    root = Path(__file__).parent.parent
    assert "src/totum/llms-full.txt" in (root / ".gitignore").read_text(encoding="utf-8")
    tracked = subprocess.run(
        ["git", "ls-files", "src/totum/llms-full.txt"],
        cwd=root,
        capture_output=True,
        text=True,
        check=False,
    )
    assert tracked.stdout == ""
    printed = subprocess.run(
        [sys.executable, str(root / "site/scripts/llms.py"), "full"],
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    assert printed == run_path(str(root / "site/scripts/llms.py"))["full"]()


def test_every_link_of_the_short_guide_leads_to_a_file_and_the_site_copies_both() -> None:
    root = Path(__file__).parent.parent
    text = (root / "llms.txt").read_text(encoding="utf-8")
    assert text.startswith("# Totum\n\n> ")
    raw = re.findall(r"\]\(https://raw\.githubusercontent\.com/[\w-]+/[\w-]+/main/([^)]+)\)", text)
    assert len(raw) > 10
    assert [path for path in raw if not (root / path).is_file()] == []
    prerender = (root / "site/scripts/prerender.mjs").read_text(encoding="utf-8")
    assert "llms.txt" in prerender
    assert "llms-full.txt" in prerender


def test_the_full_guide_has_the_core_documents_and_the_library_laws() -> None:
    full = run_path(str(Path(__file__).parent.parent / "site/scripts/llms.py"))["full"]()
    for needle in (
        "# The command",
        "# The language",
        "# Values",
        "### acids",
        "- law `water_ionizes`",
    ):
        assert needle in full
    assert not full.startswith("---")


def test_the_agent_guide_indexes_unknowns_beside_the_theorem_that_declares_or_uses_them(
    tmp_path: Path,
) -> None:
    root = Path(__file__).parent.parent
    made = run_path(str(root / "site/scripts/llms.py"))
    layer = tmp_path / "src/lib/example"
    layer.mkdir(parents=True)
    (layer / "README.md").write_text("# Example\n\nAn example layer.\n", encoding="utf-8")
    (layer / "roles.totum.py").write_text(
        """
raise RuntimeError("The guide must only read the source.")

shared = unknown("x", description="the shared input")

@theorem
def with_roles():
    doubled = unknown(
        "twice x",
        role="derived",
        description="twice   the shared input",
        definition=2 * shared,
    )
    gravity = measured_unknown("G", gravitational)
    margin = unknown("margin", role="tolerance", description="the allowed error")
    return show(doubled + margin > gravity)

@theorem
def shadows_the_shared_unknown():
    shared = 2
    return shared > 1

@theorem
def declarations_that_require_execution():
    def helper():
        return unknown("nested", description="belongs to the helper")
    dynamic = unknown("dynamic", description=make_description())
    return True

@theorem
def shadows_the_constructor():
    def unknown(name, description):
        return description
    return bool(unknown("fake", description="not an unknown"))

if condition:
    shared = 1

@theorem
def uses_a_reassigned_name():
    return shared == 1
""",
        encoding="utf-8",
    )
    library = made["library"]
    library.__globals__["ROOT"] = tmp_path

    assert library().split("### roles\n", 1)[1].strip().splitlines() == [
        "- theorem `with_roles`",
        "  - parameter `x`: the shared input",
        "  - derived `twice x`: twice the shared input",
        "  - constant `G`: measured constant",
        "  - tolerance `margin`: the allowed error",
        "- theorems: shadows_the_shared_unknown, declarations_that_require_execution, "
        "shadows_the_constructor, uses_a_reassigned_name",
    ]


def test_reports_why_a_network_cannot_make_a_species(
    check_program: Callable[[str], dict[str, Any]],
) -> None:
    found = check_program(
        """
model = network([({"feed": 1}, {"product": 1})])

@theorem
def no_product_without_feed():
    return cannot_make(model, medium("empty", []), "product")
"""
    )
    assert found["problems"] == []
    assert found["claims"][0]["proved"] == [
        "species: 'feed', 'product'\n"
        "reaction 1: 'feed' -> 'product'\n"
        "'product' is not weakly producible from no nutrients "
        "by conservation of a weighted pool of 'feed', 'product'"
    ]


def test_the_browser_checker_shows_both_bounds_of_a_blocked_flux(
    check_program: Callable[[str], dict[str, Any]],
) -> None:
    found = check_program(
        'model = network([({"A": 1}, {"B": 1})])\n'
        "@theorem\ndef no_flow():\n    return blocked(model, 0)\n"
    )
    assert found["problems"] == []
    [claim] = found["claims"]
    network = (
        "species: 'A', 'B'\n"
        "reaction 1: 'A' -> 'B', runs forward\n"
        "in medium 'Closed', nothing is exchanged\n"
    )
    assert claim["proved"] == [
        f"{network}in medium 'Closed', the steady-state maximum of (1) * reaction 1 is 0 mol/s",
        f"{network}in medium 'Closed', the steady-state maximum of (-1) * reaction 1 is 0 mol/s",
    ]


def test_the_browser_checker_shows_the_knockout_premises_and_result(
    check_program: Callable[[str], dict[str, Any]],
) -> None:
    found = check_program(
        """
rate = quantity("1 mol/s")
feed = medium("feed", [exchange("A", taken_up=rate), exchange("B", given_off=rate)])
model = network([({"A": 1}, {"B": 1})], gene_rules={0: (("a",),)}, objective={0: 1})

@theorem
def a_supports_the_objective():
    return essential(model, feed, "a")
"""
    )
    assert found["problems"] == []
    [claim] = found["claims"]
    [proof] = claim["proved"]
    assert "reaction 1 requires ('a')" in proof
    assert "deleting 'a' removes ordinary reactions: 1" in proof
    assert (
        "the intact objective attains 1 mol/s and the knockout objective attains 0 mol/s" in proof
    )
