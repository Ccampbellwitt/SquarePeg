from square_peg.__main__ import main


def test_cli_squares(capsys):
    assert main(["squares", "0,0", "4,0", "2,3"]) == 0
    assert capsys.readouterr().out.startswith("3 inscribed squares")


def test_cli_winding(capsys):
    assert main(["winding", "1/1000", "0,0", "2,0", "1999/1000,1/1000"]) == 0
    assert "winding=2" in capsys.readouterr().out


def test_cli_verify(capsys):
    assert main(["verify"]) == 0
    assert "FAIL" not in capsys.readouterr().out
