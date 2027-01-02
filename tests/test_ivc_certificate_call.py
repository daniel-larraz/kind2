"""IVCs are generated, and the invariants are printed, for the properties of a
called node that an invariant generator proves.

The generators assume the invariant that a node has by construction, its
equations over one state, and do not add it to the certificate. If the call is
in a branch of a `when` expression, the caller does not imply it in the state
that the node keeps while it does not run. Certification already added it to
the certificate, but the other uses of the certificate did not, and could not
prove the properties again (#1971).
"""

import json

import pytest

from conftest import common_args, kind2_bin, run_kind2
from test_invgen_certificate_call import (
    counter,
    initial,
    inner,
    input_dependent,
    local,
    nested,
    restart,
    when,
)

# The properties only depend on `z` and `x`
irrelevant = """
node sub(a: bool) returns (x, u: int);
var z, w, v: int;
let
  z = 5 -> if pre z = 5 then 1 else if pre z < 3 then pre z else -7;
  x = z;
  w = 3 -> pre w + 2;
  v = w * 2;
  u = v + 1;
  check "P1" x > 0;
  check "P2" true -> x < 3;
  check "P3" x < 3 or x = 5;
tel

node main(a: bool) returns (y, t: int);
let
  y, t = when a then sub(a) else (5, 5);
tel
"""


def run(tmp_path, model, options):
    """The JSON objects of a run in which all the properties are valid, and
    that reports no error"""
    path = tmp_path / "model.luce"
    path.write_text(model)
    args = [arg for pair in common_args.items() for arg in pair]
    args += ["--output_dir", str(tmp_path / "out")]
    proc = run_kind2([kind2_bin, "-json", *args, *options, str(path)])
    objs = json.loads(proc.stdout)
    answers = [
        obj["answer"]["value"]
        for obj in objs
        if obj.get("objectType") == "property"
    ]
    assert answers and set(answers) == {"valid"}, proc.stdout
    errors = [
        obj["value"]
        for obj in objs
        if obj.get("objectType") == "log"
        and (
            obj["level"] in ["error", "fatal"]
            or "Could not minimize" in obj["value"]
        )
    ]
    assert errors == [], proc.stdout
    return objs


@pytest.mark.parametrize("option", ["--ivc", "--print_invs"])
@pytest.mark.parametrize("engine", ["INVGEN", "INVGENOS"])
@pytest.mark.parametrize(
    "call", [when, restart, nested], ids=["when", "restart", "nested"]
)
@pytest.mark.parametrize(
    "sub",
    [counter, initial, local, inner, input_dependent],
    ids=["counter", "initial", "local", "inner", "input"],
)
def test_certificate_of_call(tmp_path, sub, call, engine, option):
    objs = run(tmp_path, sub + call, ["--enable", engine, option, "true"])
    if option == "--ivc":
        cores = [obj for obj in objs if obj.get("objectType") == "modelElementSet"]
        assert len(cores) == 1, objs


# The same, without a local variable that the front end inlines
irrelevant_no_inlined = irrelevant.replace("z, w, v: int", "z, w: int").replace(
    "  v = w * 2;\n  u = v + 1;\n", "  u = w + 1;\n"
)


@pytest.mark.parametrize(
    "options",
    [
        ["--ivc_approximate", "false"],
        ["--ivc_must_set", "true"],
        ["--ivc_all", "true"],
    ],
    ids=["minimal", "must_set", "all"],
)
@pytest.mark.parametrize("engine", ["INVGEN", "INVGENOS"])
@pytest.mark.parametrize(
    "model", [irrelevant, irrelevant_no_inlined], ids=["inlined", "no_inlined"]
)
def test_irrelevant_equations(tmp_path, model, engine, options):
    """The equations of the called node are only in the IVC if needed, and the
    analyses of the systems without some of them terminate"""
    objs = run(
        tmp_path,
        model,
        ["--enable", engine, "--enable", "BMC", "--enable", "IND"]
        + ["--ivc", "true", *options],
    )
    cores = [obj for obj in objs if obj.get("objectType") == "modelElementSet"]
    # The MUST set is reported in addition to the IVC
    classes = ["must", "ivc"] if "--ivc_must_set" in options else ["ivc"]
    assert [core["class"] for core in cores] == classes, objs
    for core in cores:
        names = {
            element["name"]
            for node in core["nodes"]
            for element in node["elements"]
        }
        assert names == {"z", "x"}, core


@pytest.mark.parametrize(
    "model", [irrelevant, irrelevant_no_inlined], ids=["inlined", "no_inlined"]
)
def test_printed_invariants_are_split(tmp_path, model):
    """Each equation of the called node is in an invariant of its own"""
    path = tmp_path / "model.luce"
    path.write_text(model)
    args = [arg for pair in common_args.items() for arg in pair]
    args += ["--output_dir", str(tmp_path / "out")]
    args += ["--enable", "INVGENOS", "--print_invs", "true"]
    proc = run_kind2([kind2_bin, *args, str(path)])
    # Lines end with "\r\n" on Windows
    out = proc.stdout.decode().replace("\r\n", "\n")
    assert "Minimization result" in out, out
    invs = out.split("Minimization result", 1)[1].split("\n\n")
    # The equations of `x` and `u`
    x_eq = [inv for inv in invs if "sub[0].x = sub[0].z" in inv]
    u_eq = [inv for inv in invs if "sub[0].u = (" in inv]
    assert x_eq, out
    assert not any(inv in u_eq for inv in x_eq), out
