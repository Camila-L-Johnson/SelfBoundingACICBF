.PHONY: all verify lean shield diagnostics z3 parity test bench figures paper clean

PYTHON ?= python3

all: verify

verify: shield diagnostics parity test

lean:
	cd lean4 && lake build
	cd lean4 && lake env lean -DwarningAsError=true SelfBoundingACICBF/AxiomCheck.lean

shield:
	$(PYTHON) shield/reference_shield.py
	$(PYTHON) -O shield/reference_shield.py

diagnostics:
	$(PYTHON) diagnostics/run_diagnostics.py --no-write
	$(PYTHON) -O diagnostics/run_diagnostics.py --no-write

z3:
	$(PYTHON) diagnostics/z3_smt_crosscheck.py --no-write
	$(PYTHON) -O diagnostics/z3_smt_crosscheck.py --no-write

parity:
	$(PYTHON) scripts/check_paper_parity.py
	$(PYTHON) -O scripts/check_paper_parity.py

test:
	$(PYTHON) -B -m unittest discover -s tests -p "test_*.py" -v
	$(PYTHON) -B -O -m unittest discover -s tests -p "test_*.py" -v

bench:
	$(PYTHON) scripts/benchmark_evaluation.py --no-write

figures:
	$(PYTHON) -O scripts/generate_figures.py

paper:
	mkdir -p build/pdf1
	latexmk -pdf -r paper/.latexmkrc -outdir=build/pdf1 paper/main.tex

clean:
	rm -rf build __pycache__ */__pycache__
