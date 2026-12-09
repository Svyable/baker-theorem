# Baker's theorem in Lean

**Definition Zero attack DZ-2** (Dec 9, 2026) — the formalisation-leverage #1
item in Alpöge's 41 statements: Baker's theorem on linear forms in logarithms
(Matveev form). Roth needs no open math at all (Baker + textbook reduction),
and Baker V3-explicit is the only route to Erdős #850 nonexistence.

## Status (Dec 9, 2026)

| Item | Status |
|---|---|
| Height-API inventory + decision | Done — `BAKER.md` §1–2 |
| Baker spec (`BakerTheorem/BakerSpec.lean`) | Exact statement, sorry-marked (7 sorries by design) |
| Vanishing-case algebra (`BakerTheorem/LambdaAlgebra.lean`) | Written, verification pending: `exp Λ = σ(∏αᵢ^{bᵢ})`; `Λ = 0 → ∏ = 1`; `∏ = 1 → Λ ∈ 2πiℤ`; `n = 1`: `Λ = 0 ↔ α = 1` — first local run timed out on cell contention (see `BAKER.md` §5a); CI adjudicates |
| Full Baker proof | Multi-stage programme (auxiliary function, zero estimate, extrapolation, S-unit assembly) — specs first, per T5 discipline |

**Height-API decision (the blocker T5 named):** the statement uses Mathlib's
`NumberField.absLogHeight₁` (absolute logarithmic height — definition exists,
zero API lemmas); proofs use `Height.logHeight₁` in a fixed number field
(full API already proved); the bridge `absLogHeight₁ x = logHeight₁ x / [K:ℚ]`
is pinned as interface spec S-ABS-1. Logarithm is `Complex.log` (principal
branch). Constant is existential and uniform (`C : ℕ → ℕ → ℝ`, depending only
on `n, D`). The explicit Matveev constant is NOT pinned (exponent ambiguity
between secondary sources — see `BAKER.md` §4, follow-up F1).

## Layout

```
BakerTheorem.lean            # root: imports the proved file only
BakerTheorem/
  LambdaAlgebra.lean         # written lemmas (0 sorry in source; verification pending)
  BakerSpec.lean             # exact specs (7 sorries by design)
BAKER.md                     # inventory + decision + status + follow-ups
```

The local DZ workspace keeps the same files under `Specs/` + `Proofs/` with a
combined single-import check (`checks/run-combined.sh`, direct `lean` +
`LEAN_PATH` — the T5 pattern, for the loaded cell).

## Build

```sh
lake exe cache get
lake build
lake env lean BakerTheorem/BakerSpec.lean   # spec elaborates (7 sorries by design)
```

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib rev
`065356127b1dc0016f66b7283ce0ce2c4055aa55`.

## Publication gate

Full, unconditional, end-to-end Lean proofs only (Svyable/formal-conjectures
PR #15). This repo is a research scaffold: the spec sorries are by design and
nothing here is a submission. No Palomar submission, no upstream PR, no external
message without Sven's explicit approval.
