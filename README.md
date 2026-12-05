# Orthogonal Spectral Fan-Out Costs $k(L-1)$ States: A Global Memory Law Beyond Pairwise Routing

- **Canonical AIRR.SCIENCE record (v2):** https://airr.science/papers/ARR-2026-1WXCVX96S68GA9VK/
- **Author:** Lluis Eriksson, Independent Researcher, Östersund, Sweden (`editor@airr.science`)
- **Release tag:** `v1.0.1` (MIT License)

## Summary

This repository contains the complete v2 manuscript (`paper.tex`, `references.bib`, `paper.pdf`), standalone zero-Mathlib Lean 4.36.0 formalization (`lean/OrthogonalFanoutMemoryV2.lean`, `lean/AuditAxioms.lean`), AST-audited zero-float exact SymPy verifier (`src/python/verify_zero_float.py`), deterministic numerical synthesis & perturbation campaign (`src/python/numerical_audit_and_figures.py`), vector PDF figures (`figures/`), frozen JSON verification artifacts (`data/`), and `pytest` suite (`tests/`).

## Reproducing All Checks

```bash
# 1. Standalone zero-Mathlib Lean 4.36.0 formalization & axiom audit
cd lean
lean -DwarningAsError=true -o OrthogonalFanoutMemoryV2.olean OrthogonalFanoutMemoryV2.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
cd ..

# 2. AST zero-float audit & exact SymPy verification
python src/python/ast_zero_float_audit.py src/python/verify_zero_float.py
python src/python/verify_zero_float.py

# 3. Full pytest verification suite (zero warnings)
pytest -v -W error tests/test_orthogonal_fanout_v2.py
```
