# Independent Clean-Machine Replication Guide (`REPLICATION.md`)

## Prerequisites
- `elan` with pinned Lean 4 toolchain `leanprover/lean4:v4.36.0` (automatically selected via `lean-toolchain`; **ZERO Mathlib download required**).
- Python 3.9+ (standard library only, zero pip packages required).

## Full Reproduction Commands

```bash
# 1. Build all 7 frontier pillars, Palomar Challenge/Solution, and VerifyAxioms (strict warningAsError)
lake build SevenPillars Challenge Solution VerifyAxioms

# 2. Verify #print axioms strictly within [propext, Classical.choice, Quot.sound]
lake env lean VerifyAxioms.lean

# 3. Independent fresh kernel replay via leanchecker
lake env leanchecker --fresh SevenPillars
lake env leanchecker --fresh Solution

# 4. Run zero-float, zero-ast.Div exact Python oracle + Lean hygiene audit + live kernel tamper test
python3 scripts/verify_seven_pillars.py
```

All four commands must terminate with exit code `0` and zero warnings.
