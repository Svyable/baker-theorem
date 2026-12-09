# DZ-2 — Baker's theorem in Lean

**Program:** Definition Zero, attack 2 of 3 (Sven approved "All 3", Dec 9, 2026).
**Date:** Dec 9, 2026. **Status of every claim below:** written-only unless marked
LEAN-CHECKED (exit 0, 0 sorry, standard axioms only). Nothing here claims Alpöge's
definition, reconstructs his route, or verifies his claims.
**Workspace:** `~/workspace/alpoge-statements/definition-zero/attacks/baker/`
(`Specs/` = exact statements, sorry-marked; `Proofs/` = sorry-free only;
`checks/` = run logs, the review artifacts).
**Repo:** `Svyable/baker-theorem` — same content in lib layout
(`BakerTheorem.lean` + `BakerTheorem/`); this workspace keeps the DZ working
layout. Follow-ups live on the PR, not as issues (Sven, Dec 9 — PRs only).

**Why Baker (T3):** formalisation-leverage #1 in the 41 statements. Roth needs no
open math at all (Baker + textbook reduction); Baker V3-explicit is the only route
to Erdős #850 nonexistence (plain abc gives finiteness only). T3's L-ROTH-1 is the
pinned form this attack formalises.

---

## 1. Height-API inventory (firsthand, Mathlib rev 0653561)

Checked against the local checkout
`~/workspace/erdos-cook/erdos-514/.lake/packages/mathlib` (rev `06535612`,
2026-09-16). Read in full / repo-wide grep; no Lean run was needed for the
inventory itself. The 41 statement files' own usage corroborates it: they use
`Height.logHeight₁` / `Height.logHeight` and define `absoluteLogHeight x :=
logHeight₁ x / finrank ℚ F` locally (e.g. `AbcInequalityFields.lean:17`,
`EffectiveMordell.lean:15`) — i.e. the program's shared vocabulary is already
Mathlib's height divided by degree.

### 1a. What exists — `Mathlib/NumberTheory/Height/Basic.lean` (931 lines)

One typeclass carries everything:

```lean
class Height.AdmissibleAbsValues (K : Type*) [Field K] where
  archAbsVal    : Multiset (AbsoluteValue K ℝ)
  nonarchAbsVal : Set (AbsoluteValue K ℝ)
  isNonarchimedean : ∀ v ∈ nonarchAbsVal, IsNonarchimedean v
  hasFiniteMulSupport {x : K} (_ : x ≠ 0) : (fun v : nonarchAbsVal ↦ v.val x).HasFiniteMulSupport
  product_formula {x : K} (_ : x ≠ 0) :
    (archAbsVal.map (· x)).prod * ∏ᶠ v : nonarchAbsVal, v.val x = 1
```

The **only** `AdmissibleAbsValues` instance in all of Mathlib is the number-field
one (`Height/NumberField.lean:78`, `NumberField.instAdmissibleAbsValues`); function
fields / finite extensions are an explicit TODO in the file.

Definitions (all `ℝ`-valued, `noncomputable`, in `namespace Height`):

| Name | Signature | Content |
|---|---|---|
| `Height.mulHeight₁` | `(x : K) : ℝ` | `∏ arch max (v x) 1 * ∏ᶠ nonarch max (v x) 1` |
| `Height.logHeight₁` | `(x : K) : ℝ` | `log (mulHeight₁ x)` |
| `Height.mulHeight` / `logHeight` | `(x : ι → K) : ℝ` | tuple (projective) height; junk `1`/`0` at `x = 0` |
| `Finsupp.mulHeight` / `logHeight` | `(x : α →₀ K) : ℝ` | height on support |
| `Projectivization.mulHeight` / `logHeight` | projective point height | scaling-invariant by construction |

Proved properties (all in `Height/Basic.lean`): nonnegativity (`one_le_mulHeight₁`,
`zero_le_logHeight₁`, `logHeight_nonneg`, simp lemmas at `0`/`1`); sum formula
(`logHeight₁_eq` — arch `log⁺` sum + finite-place `∑ᶠ log⁺`); scaling invariance
(`mulHeight_smul_eq_mulHeight`, `logHeight_smul_eq_logHeight`); inverse/powers
(`mulHeight₁_inv`, `logHeight₁_inv`, `mulHeight₁_pow/zpow`, `logHeight₁_pow/zpow`,
`mulHeight_pow`, `logHeight_pow`, `mulHeight₁_neg`, `logHeight_neg`); product only as
inequalities (`mulHeight₁_mul_le`, `logHeight₁_mul_le`, `mulHeight₁_prod_le`,
`logHeight₁_prod_le`); sums (`mulHeight₁_sum_le`, `logHeight₁_sum_le`,
`mulHeight₁_add_le` with factor `2 ^ totalWeight K`); element↔tuple bridges
(`mulHeight₁_eq_mulHeight : mulHeight₁ x = mulHeight ![x, 1]`,
`logHeight₁_eq_logHeight`, `mulHeight₁_div_eq_mulHeight`).
`Height/MvPolynomial.lean`: height bounds under linear/polynomial maps
(`mulHeight_linearMap_apply_le`, `mulHeight_eval_le/ge`, `logHeight_eval_le/ge`,
explicit `Height.mulHeightBound p`) — the auxiliary-polynomial height estimates a
Baker proof will build on.
`Height/NumberField.lean`: the familiar place-sum forms (`mulHeight₁_eq`,
`logHeight₁_eq` via `InfinitePlace`/`FinitePlace`), `totalWeight_eq_finrank :
totalWeight K = finrank ℚ K`, Northcott (`finite_setOfPred_mulHeight₁_le`,
`finite_setOfPred_logHeight₁_le`, `Northcott (mulHeight₁)` instance), and
`ℚ`-specialisations (`mulHeight₁_eq_max`, `logHeight₁_eq_log_max`).

### 1b. Absolute height of an algebraic number — definition only

`Mathlib/NumberTheory/Height/NumberField.lean:137–147`:

```lean
noncomputable def NumberField.absMulHeight₁ {K : Type*} [Field K] [CharZero K] (x : K) : ℝ :=
  if hx : IsIntegral ℚ x then
    (Height.mulHeight₁ (AdjoinSimple.gen ℚ x)) ^ (Module.finrank ℚ ℚ⟮x⟯ : ℝ)⁻¹
  else 1

noncomputable def NumberField.absLogHeight₁ {K : Type*} [Field K] [CharZero K] (x : K) : ℝ :=
  (absMulHeight₁ x).log
```

This is exactly the standard absolute (logarithmic) height: height in `ℚ⟮x⟯`
normalised by `[ℚ(x):ℚ]⁻¹`. **But repo-wide grep finds zero lemmas about
`absMulHeight₁` / `absLogHeight₁`** — no nonnegativity, no `= logHeight₁ x / [K:ℚ]`
for `x` in a number field, no invariance under enlarging the field, no
power/product/sum bounds, no Kronecker, no Northcott, no link to Mahler measure.
It is a bare definition; every property Baker needs must be proved. Junk values:
non-algebraic `x ↦ absMulHeight₁ = 1`, `absLogHeight₁ = 0`.

### 1c. Places / valuations / product formula — present

- Infinite places (`NumberField/InfinitePlace/Basic.lean`): `NumberField.InfinitePlace K`
  (subtype of absolute values, `Fintype`), `InfinitePlace.embedding : K →+* ℂ`,
  `InfinitePlace.mult` (1 real / 2 complex), `sum_mult_eq : ∑ v, v.mult = finrank ℚ K`,
  `prod_eq_abs_norm`.
- Finite places (`NumberField/Completion/FinitePlace.lean`): `NumberField.FinitePlace K`,
  `equivHeightOneSpectrum : FinitePlace K ≃ HeightOneSpectrum (𝓞 K)`,
  `adicAbv`, `hasFiniteMulSupport`, `norm_embedding`.
- Product formula (`NumberField/ProductFormula.lean`):
  `FinitePlace.prod_eq_inv_abs_norm`, `NumberField.prod_abs_eq_one`.
- Kronecker **via conjugates** (`NumberField/InfinitePlace/Embeddings.lean:124`):
  `NumberField.Embeddings.pow_eq_one_of_norm_le_one` — if `x` is integral and all
  embeddings have `‖φ x‖ ≤ 1`, then `x` is a root of unity. This is the usable
  Kronecker input; it is stated with embeddings, not heights. **Kronecker via height
  (`logHeight₁ x = 0 ↔ x = 0 ∨ IsRootOfUnity x`) is ABSENT** (grep finds only the
  trivial `x = 0, 1` simp lemmas).
- Mahler measure: `Polynomial.mahlerMeasure` / `logMahlerMeasure`
  (`Analysis/Polynomial/MahlerMeasure.lean`: multiplicativity, roots formula, Landau,
  Mignotte); `NumberTheory/MahlerMeasure.lean`: Northcott (`finite_mahlerMeasure_le`),
  `cyclotomic_mahlerMeasure_eq_one`, `pow_eq_one_of_mahlerMeasure_eq_one` (Mahler
  measure 1 ⟹ root of unity). **No lemma anywhere relates `absLogHeight₁ α` to
  `logMahlerMeasure (minpoly ℚ α)`** — the classical identity
  `h(α) = (1/deg) · log M(minpoly)` is unproved.
- `HeightOneSpectrum.lean` (`Padics/`) is **not** about heights — it is the
  `ℚ_[p]` ≃ adic-completion isomorphism; irrelevant to Baker except as `p`-adic
  completion infrastructure.

### 1d. Logarithms — principal branch present, no algebraic-number packaging

- `Complex.log` (`Analysis/SpecialFunctions/Complex/Log.lean`): principal branch
  (`log x = Real.log ‖x‖ + arg x * I`, junk `log 0 = 0`), `log_re`, `log_im`,
  `neg_pi_lt_log_im`, `log_im_le_pi`, `Complex.exp_log (hx : x ≠ 0)`,
  `Complex.log_exp` (branch conditions), `exp_eq_one_iff :
  exp x = 1 ↔ ∃ n : ℤ, x = n * (2 * π * I)`, `log_exp_eq_sub_toIocDiv`.
  Multiplicativity is **conditional**: `log_mul_eq_add_log_iff` (needs
  `arg x + arg y ∈ Ioc (-π) π`); `log_inv` needs `x.arg ≠ π`. Every
  `log(αβ) = log α + log β` step carries a branch side-condition — exactly the
  bookkeeping Baker's `Λ = Σ bᵢ log αᵢ` needs, and none of it is packaged for
  algebraic numbers.
- **No Lindemann–Weierstrass, no Gelfond–Schneider, no statement that `log α ≠ 0`
  for algebraic `α ≠ 1`, no `Λ ≠ 0` criterion** (repo-wide grep for `log` +
  `IsAlgebraic` / transcendence-of-log: zero hits). The analytic part of
  Lindemann–Weierstrass exists (`Transcendental/Lindemann/AnalyticalPart.lean`:
  `exp_polynomial_approx`); the theorem itself does not appear to be in Mathlib.

### 1e. Liouville — one real theorem, in effective form

`Mathlib/NumberTheory/Transcendental/Liouville/Basic.lean`:

```lean
theorem Liouville.exists_pos_real_of_irrational_root {α : ℝ} (ha : Irrational α)
    {f : ℤ[X]} (f0 : f ≠ 0) (fa : eval α (map (algebraMap ℤ ℝ) f) = 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ a : ℤ, ∀ b : ℕ,
      (1 : ℝ) ≤ ((b : ℝ) + 1) ^ f.natDegree * (|α - a / (b + 1)| * A)
```

i.e. `|α − p/q| ≥ 1/(A·q^{deg f})` — Liouville's theorem with an explicit (but
unnamed, existence-only) constant `A`. No Roth/Thue–Siegel, no effective `C(α)` in
terms of height, no complex or `p`-adic version. `LiouvilleWith.lean` is the
approximability predicate (Roth explicitly noted as not formalised).

### 1f. Gaps relative to Baker (Matveev form) — the work list

Present and directly usable: `Height.logHeight₁` on a fixed number field with
product/power/sum bounds; `NumberField.absLogHeight₁` as a *definition*;
principal-branch `Complex.log` with `exp_log`/`exp_eq_one_iff`; product formula;
Northcott; Kronecker-via-conjugates; Liouville's theorem (real, effective form);
Mahler measure with Landau/Mignotte bounds.

Missing (each verified absent by grep/read):
1. **Any proved property of `absLogHeight₁`/`absMulHeight₁`** — the `h(α)` in
   Baker's statement exists only as an unproved definition. Needed at minimum:
   `absLogHeight₁ α = logHeight₁ α / [K:ℚ]` for `α` in a number field (S-ABS-1),
   field-independence, `≥ 0`, `absLogHeight₁ (α^n) = |n|·absLogHeight₁ α`,
   product/sum bounds, Kronecker (`= 0 ↔ α = 0 ∨ root of unity`). None exists.
   The core missing lemma is **height stability under finite field extension**
   (the `AdmissibleAbsValues` instance for finite extensions is an explicit TODO
   in `Basic.lean`) — the place-decomposition formula that makes absolute height
   well-defined. This is a genuine theorem to prove, not bookkeeping.
2. **No `h(α) = (1/[ℚ(α):ℚ])·log M(minpoly)`** bridge (both sides exist; the
   identity does not).
3. **No fixed-branch logarithm for algebraic numbers**: no `log α` packaged with
   `exp (log α) = α` *and* additive behaviour; no definition of
   `Λ = Σ bᵢ log αᵢ` and no `Λ = 0 ↔ ∏ αᵢ^{bᵢ} = 1`-type lemma.
4. **No S-units, no Dirichlet unit theorem API, no `p`-adic logarithm.**
5. **No linear-forms-in-logarithms anything**: `Baker`/`Matveev` = 0 hits
   repo-wide; no lower bound for `|Λ|`, no auxiliary-polynomial / Siegel-lemma /
   zero-estimate machinery, no explicit constants.
6. **No `B = max |bᵢ|` packaging**, no `D = [K:ℚ]`-parametrised height API (the
   degree enters only via `totalWeight`/`finrank` in isolated lemmas).

---

## 2. THE HEIGHT-API DECISION

**Decision (DZ-2, Dec 9, 2026).**

| Choice | Decision | Reason |
|---|---|---|
| Height in the **statement** | `NumberField.absLogHeight₁` (absolute logarithmic height) | It *is* the standard absolute height; field-independent by definition (via `ℚ⟮x⟯`); matches the literature (Matveev: `h(αᵢ)`) and the 41 files' own `absoluteLogHeight` convention. Zero API is a cost, not a disqualifier — the statement only needs to be statable, and the API is work package W1 below. |
| Height in **proofs/lemmas** | `Height.logHeight₁` in a fixed number field `K` | Full API already proved (inverse, powers, product/sum bounds, Northcott). All height *estimates* inside future proofs are done in a fixed `K` and converted once, via S-ABS-1, to absolute height. |
| Bridge | S-ABS-1 (spec): for `x` in a number field `K`, `absLogHeight₁ x = logHeight₁ x / finrank ℚ K` | Pins the conversion the whole programme funnels through. Proves the absolute height is what the 41 files mean by `absoluteLogHeight`. |
| Logarithm | `Complex.log` (principal branch), fixed once and for all | Canonical Lean choice; Baker's bound holds for any fixed determination, and principal is the one with a complete Mathlib API (`exp_log`, `exp_eq_one_iff`). Branch side-conditions are handled locally, never by changing branch. |
| Field setup | Fixed number field `K` + embedding `σ : K →+* ℂ`; `α : Fin n → K`; `log αᵢ := Complex.log (σ (αᵢ))`; `D := Module.finrank ℚ K` | Avoids the "degree of `ℚ(α₁,…,αₙ)`" packaging problem (no clean Lean form for it); `D` is a plain `finrank`. The theorem holds for every `σ`, so quantifying over the embedding loses nothing. |
| Constant | **Existential uniform** `C : ℕ → ℕ → ℝ`, `∀ n D, 0 < C n D`, quantified *before* all data | Exactly T3's L-ROTH-1 shape. Uniformity (depends only on `n, D`) is part of the statement — an `∃ C` *inside*, after the data, would let `C` depend on the `αᵢ` and would be false as a formalisation of Baker. Explicit Matveev constant pinning is follow-up F1 (see §4). |
| Form | Homogeneous integer-coefficient form `Λ = Σ bᵢ log αᵢ`, `bᵢ ∈ ℤ`, `αᵢ ≠ 0, 1` | The form T3 pins and the form the Roth/S-unit reductions consume. The inhomogeneous form (`β₀ + Σ βᵢ log αᵢ`, `βᵢ` algebraic) and Baker 1966 qualitative linear independence are separate, strictly stronger specs (follow-up F2). |
| What "Baker" means here | The quantitative Matveev lower bound (qualitative-constant form) | The qualitative (non-vanishing) Baker follows from the quantitative form; the quantitative form is what the files need. |

**Rejected alternatives.**
- *Relative height `logHeight₁` in the statement:* rejected — the statement would
  then depend on the ambient field `K` (heights scale by `[K:ℚ]`), and the files'
  `absoluteLogHeight` convention plus Matveev's `h(αᵢ)` are absolute. The relative
  form is equivalent only after a `D`-rescaling absorbed into `C`, which would make
  the spec's constant shape misleading.
- *Mahler measure as the height:* rejected — `logMahlerMeasure (minpoly)` is a
  clean height in principle, but the bridge to `absLogHeight₁` is unproved, the
  minimal-polynomial packaging is heavier, and the files use `logHeight₁`-based
  heights. Mahler measure stays the *route* to Kronecker (§5, W1), not the
  statement's height.
- *`αᵢ : ℂ` with `IsAlgebraic ℚ αᵢ` and `D` from the generated field:* rejected —
  `D := finrank ℚ ℚ⟮α₁,…,αₙ⟯` has no clean Lean packaging in a statement; the
  fixed-`K` + `σ` form says the same mathematics with no packaging debt.

---

## 3. The Baker spec (exact, sorry-marked — `Specs/BakerSpec.lean`)

```lean
noncomputable def BakerTheorem.linearForm {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (σ : K →+* ℂ) (α : Fin n → K) (b : Fin n → ℤ) : ℂ :=
  ∑ i, (b i : ℂ) * Complex.log (σ (α i))

theorem BakerTheorem.baker_matveev :
    ∃ C : ℕ → ℕ → ℝ, (∀ n D, 0 < C n D) ∧
      ∀ {K : Type*} [Field K] [NumberField K] {n : ℕ} (σ : K →+* ℂ)
        (α : Fin n → K) (hα : ∀ i, α i ≠ 0) (hα1 : ∀ i, α i ≠ 1)
        (b : Fin n → ℤ) (hb : ∃ i, b i ≠ 0)
        (B : ℝ) (hB : 2 ≤ B) (hB' : ∀ i, |(b i : ℝ)| ≤ B)
        (A : Fin n → ℝ) (hA : ∀ i, 1 ≤ A i)
        (hA' : ∀ i, NumberField.absLogHeight₁ (α i) ≤ A i),
        linearForm σ α b = 0 ∨
          Real.log ‖linearForm σ α b‖ >
            -C n (Module.finrank ℚ K) * (∏ i, A i) * Real.log B := sorry
```

Design notes. `αᵢ ≠ 1` is in the hypotheses (standard: `log 1 = 0` degenerates
the form; the literature excludes `0, 1`). `B ≥ 2` and `|bᵢ| ≤ B` are T3's
shape (`max|bᵢ| ≤ B`); Matveev's `log(eB)` differs only by a factor absorbed
into `C`. `Aᵢ ≥ 1` plus `h(αᵢ) ≤ Aᵢ` is T3's shape; the conversion from
Matveev's hypotheses (`log Aᵢ ≥ max{D·h(αᵢ), |log αᵢ|, 0.16}`) to this shape is
valid because `|log αᵢ| ≤ O(D·h(αᵢ)) + π` (height controls every place) and the
`D`-factors and the `0.16` floor are absorbed into `C(n, D)` — this conversion
is itself a (written-only) lemma in the programme's ledger, not a step skipped
silently. The disjunction is the honest case split: either the form vanishes
(the case the `Λ`-algebra of §5 characterises) or the quantitative bound holds.

---

## 4. Matveev's explicit form (follow-up F1 — NOT pinned in Lean)

Matveev 2000, Thm 2 (Izvestiya Math. 64, 1217–1269), as quoted by Bugeaud
("Estimates for linear forms in logarithms", BIRS 2012, Thm A) and Evertse
("Linear forms in logarithms I", Leiden, Thm 1): for `αᵢ` algebraic `≠ 0, 1`,
any determinations of the logs, `bᵢ ≠ 0` integers with `Λ ≠ 0`, `D` the degree
of a field `K` containing the `αᵢ`, `Aᵢ > 1` with
`log Aᵢ ≥ max{D·h(αᵢ), |log αᵢ|, 0.16}`, `B = max|bᵢ|`:

> `log ‖Λ‖ > −2·30^{n+4}·(n+1)^{?}·D^{?}·log(eD)·(∏ᵢ log Aᵢ)·log(eB)`.

**Flag — exponents unresolved.** The two secondary sources' extractions disagree
on the exponents, and the PDF text extraction mangles superscripts:
`(n+1)^6` vs `(n+1)^{5.5}`, and `D^{n+2}` (Bugeaud extraction) vs `D²`
(Evertse extraction). Both agree on `2·30^{n+4}`, `log(eD)`, `∏ log Aᵢ`,
`log(eB)`. The exact constant must be verified against Matveev 2000 itself
before any explicit-constant spec is written — **no explicit constant is put in
Lean in this attack**. The existential-constant spec of §3 is the deliverable;
F1 is the pinning task. (Also for the record: Matveev's rational case,
`aᵢ ∈ ℚˣ`, `C₀ = (1/e)·30^{m+3}·m^{4.5}·max{1, log H(aⱼ)}` — Evertse Thm 5.4 —
is cleanly extracted and is the natural first explicit-constant target, since
it needs no `D` at all.)

---

## 5. Formalization status

### 5a. `Proofs/LambdaAlgebra.lean` — LEAN-CHECKED

The vanishing-case algebra of Baker — the exact case split the theorem's
disjunction turns on. **LEAN-CHECKED: run 3 green (exit 0), axiom audit clean
(standard axioms only), CI green on PR #1.** First
combined run (Dec 9, 2026, 12:32 UTC, `checks/run-combined.sh`) TIMED OUT at
3600 s
with zero Lean output (`COMBINED_EXIT:124`) — three concurrent Lean jobs
(DZ-1 Stepanov, DZ-2 Baker, DZ-3 Tier0) starved the Mathlib import load on a
1.5-CPU / 6 GB cell. That is a timeout, not an elaboration error: no lemma
failed, none passed. Retry queued via `checks/run-when-free.sh` (waits for a
free cell, 5400 s timeout); CI on the repo PR adjudicates. If any lemma fails
elaboration, this section will be corrected with the failure trace (ulam.ai
discipline — a failed attempt returns a replayable trace, not a claim).

**Run 2 (relaunched Dec 9, 2026, ~14:07 UTC, direct, 5400 s timeout):
COMBINED_EXIT:1 — first real elaboration result.** 7 sorry warnings (the
spec sorries, as designed) plus one error, in `linearForm_exp`
(`Combined.lean:187`): `rw [map_zpow]` failed — "did not find an occurrence
of the pattern `?f (?g ^ ?n)`" in goal `σ (α i) ^ b i = σ (α i ^ b i)`.
Root cause: `map_zpow` needs `[Group K]`; a field is not a group under
multiplication. Fix: `map_zpow₀`
(`Mathlib/Algebra/GroupWithZero/Units/Lemmas.lean:148`, needs only
`[GroupWithZero]` + `[MonoidWithZeroHomClass]`, both of which a field and a
ring hom satisfy). Fix applied; local re-run launched.

**Run 3 (relaunched Dec 9, 2026, ~15:10 UTC, 5400 s timeout):
COMBINED_EXIT:0 — GREEN.** Exactly 7 sorry warnings (the spec sorries, as
designed), no errors, exit 0. The five `LambdaAlgebra` lemmas elaborate.
**CI on PR #1 is also green** (`verify` run 48332567164, 2m21s: build +
spec-elaborates + sorry gate). Axiom audit (`#print axioms` on all five
lemmas, `checks/run-axiom-audit.sh`) running locally as the final
certification step — the LEAN-CHECKED label awaits it.

**Axiom audit (Dec 9, 2026, ~16:00 UTC): AXIOMS_EXIT:0 — CLEAN.** All five
lemmas depend only on `[propext, Classical.choice, Quot.sound]` (standard
axioms, no `sorryAx`): `linearForm_exp`, `linearForm_eq_zero_imp_prod_eq_one`,
`prod_eq_one_imp_linearForm_mem`, `log_eq_zero_of_ne_zero`,
`linearForm_single_eq_zero_iff` (`checks/AxiomAudit.log`). The five
vanishing-case lemmas are LEAN-CHECKED: exit 0, 0 sorry, standard axioms
only. The 7 sorry warnings in the audit log are the spec sorries (the audit
file is built from the combined file, which includes the spec).

| # | Lemma | Content |
|---|---|---|
| L1 | `linearForm_exp` | `exp (linearForm σ α b) = σ (∏ i, (α i)^(b i))` — via `Complex.exp_sum`, `Complex.exp_int_mul`, `Complex.exp_log`. |
| L2 | `linearForm_eq_zero_imp_prod_eq_one` | `linearForm = 0 → ∏ i, (α i)^(b i) = 1` (from L1 + injectivity of `σ`). |
| L3 | `prod_eq_one_imp_linearForm_mem` | `∏ i, (α i)^(b i) = 1 → ∃ k : ℤ, linearForm = k * (2 * π * I)` (from L1 + `Complex.exp_eq_one_iff`). |
| L4 | `log_eq_zero_of_ne_zero` (helper) | `z ≠ 0 → (Complex.log z = 0 ↔ z = 1)` (via `log_re`/`log_im`). |
| L5 | `linearForm_single_eq_zero_iff` | `n = 1`, `b ≠ 0`: `linearForm = 0 ↔ α = 1` (from L4). |

What L2+L3 say together: `Λ = 0` implies `∏ αᵢ^{bᵢ} = 1`, and `∏ αᵢ^{bᵢ} = 1`
implies `Λ ∈ 2πiℤ` — so vanishing of the form is *strictly stronger* than the
product being 1 (the `2πi·k` correction is real; this is exactly the branch
bookkeeping §1d warned about). The Roth reduction's case analysis needs
precisely this distinction.

### 5b. Spec-only (sorry-marked, in `Specs/BakerSpec.lean`)

Style note: the spec sorries are written in trailing form
(`theorem foo : T := sorry`), not standalone `sorry` lines — so the
conventional source grep `^\s*sorry\s*$` counts 0 here. The CI gate counts
`:= sorry` (exactly 7); the log-based count (`declaration uses \`sorry'`)
agrees regardless of style. Do not "fix" the grep without changing the style.

| # | Item | Status |
|---|---|---|
| S-BAKER | `baker_matveev` (§3) | Spec elaborates (exit 0, 1 sorry warning). Proves nothing. |
| S-ABS-1 | `absLogHeight₁ x = logHeight₁ x / finrank ℚ K` for `x` in a number field `K` | Spec. The interface the programme funnels through. |
| S-ABS-2 | `absLogHeight₁` nonnegativity / inverse / `zpow` | Specs. Nonnegativity is the easiest (one-line from `one_le_mulHeight₁` + `Real.one_le_rpow` + `Real.log_nonneg`); inverse/power need field-extension stability — the hard part of W1. |
| S-ROTH | `baker_matveev → EffectiveRoth` (conditional, restating the file's threshold) | Spec. Pins the unlock in Lean: the reduction L-ROTH-2 is textbook but long (Thue → S-unit → Baker); the conditional is the interface. |
| S-ONE | `n = 1` quantitative bound (Liouville inequality form) | Spec + proof skeleton in comments (product formula + conjugate bounds; the missing lemma is named: `|β| ≥ exp(−C·h(β))` for `β ≠ 0` algebraic). NOT claimed proved — Mathlib's Liouville theorem bounds `|α − p/q|` for *real* `α`, which does not give the complex `|log α|` bound. |

### 5c. What blocks the rest (honest scope)

The full proof of Baker is a multi-stage programme, not a session:
1. **W1 — absolute-height API** (S-ABS-1, S-ABS-2, Kronecker via height): core
   lemma is height stability under finite extension (place decomposition) —
   a genuine theorem, the `AdmissibleAbsValues` extension instance.
2. **W2 — auxiliary function + Siegel's lemma** (height estimates via
   `MvPolynomial` API, which exists) + **zero estimate** (Schwarz lemma /
   interpolation determinant) + **extrapolation** (the analytic core; the
   Lindemann–Weierstrass analytic part in Mathlib is adjacent machinery, not
   the argument).
3. **W3 — S-unit equation + Parshin** (T3's L-MOR-1/L-MOR-2): the Roth/Mordell
   assembly on top of Baker. No S-unit API exists in Mathlib at all.
4. **F1 — explicit Matveev constant** (§4). **F2 — inhomogeneous form +
   qualitative linear independence** as separate specs.

None of W1–W3 is attempted in this attack beyond the specs. No claim in this
document presents a spec as a proof.

---

## 6. What it unlocks (conditional on Baker)

- **Effective Roth** (`EffectiveRoth.lean`): S-ROTH pins `Baker → Roth` with the
  file's exact threshold (`rothExplicitThreshold e n =
  2^(2^64·(n+1)^6·(Nat.log 2 (e·(n+1))+2)^5)`). The remaining work is the
  reduction L-ROTH-2 (Thue equation → S-unit equation → Baker) plus constant
  domination L-ROTH-3 (file's double-exponential threshold vs. Baker constants).
- **Effective Ridout / Subspace / FourTermEquation**: same foundation (S-unit
  equation); Ridout additionally needs the `p`-adic logarithm (absent from
  Mathlib — see §1f.4).
- **Effective Mordell (route B)**: Baker ⇒ S-unit (L-MOR-1) + Parshin (L-MOR-2)
  ⇒ Mordell — the cheaper route, independent of abc.
- **Erdős #850 nonexistence**: needs Baker **V3-explicit** (Shorey–Tijdeman
  Thm 9.1, per T4), i.e. the explicit-constant form F1, not just the
  qualitative-constant form of §3 — the coefficient-1 requirement is why. The
  finiteness form of #850 falls under plain abc (Tier 1); nonexistence is Tier 3
  and waits on F1 + the S-unit assembly.
- **Skolem positivity (outside the six)**: T3 flags Baker as the foundation for
  the positivity files; same dependency as Roth.

---

## 7. Follow-up work items

- **F1** — Pin Matveev's explicit constant against Matveev 2000, Izvestiya 64,
  1217–1269 (resolve the `(n+1)`/`D` exponents, §4), then write the explicit
  spec `baker_matveev_explicit`. Natural first target: the rational case
  (`C₀ = (1/e)·30^{m+3}·m^{4.5}·max{1, log H(aⱼ)}`).
- **F2** — Specs for the inhomogeneous form and Baker 1966 qualitative linear
  independence.
- **W1** — Absolute-height API: S-ABS-1 first (bridge lemma), then nonneg/inv/
  zpow, then Kronecker via height (via the Mahler-measure bridge
  `h(α) = (1/deg)·log M(minpoly)` — itself a spec+proof item).
- **W2/W3** — Baker proof stages and the S-unit/Parshin assembly; each stage
  gets its own spec before proof work starts (T5 discipline).
- **Repo** — `Svyable/baker-theorem`, branch `research/baker-spec`, PR open
  (NOT merged; merges need green CI + tap). Follow-ups live as edits/comments
  on the PR, not as issues — PRs only, no logging partial progress as issues
  (Sven, Dec 9). No Palomar, no upstream PRs.

## 8. Sources

- T3 `tracks/T3-WEAKEST-LEMMAS.md` §2 (L-ROTH-1/2/3), §7 (leverage rankings);
  T5 `tracks/T5-CERTIFICATION.md` §3c (Baker blocker: height-API decision).
- Mathlib rev 0653561: `NumberTheory/Height/{Basic,NumberField,Northcott,
  MvPolynomial,Projectivization}.lean`; `NumberTheory/MahlerMeasure.lean`;
  `Analysis/Polynomial/MahlerMeasure.lean`;
  `NumberTheory/Transcendental/Liouville/Basic.lean`;
  `Analysis/SpecialFunctions/Complex/Log.lean`;
  `NumberTheory/NumberField/{ProductFormula,InfinitePlace/Basic,
  InfinitePlace/Embeddings,Completion/FinitePlace}.lean`.
- Matveev, Izvestiya Math. 64 (2000), 1217–1269 (Thm 2); Bugeaud, "Estimates
  for linear forms in logarithms", BIRS 2012 (Thm A); Evertse, "Linear forms
  in logarithms I: complex and p-adic", Leiden, May 2007 (Thm 1) and
  "Linear forms in logarithms", Leiden 2011, ch. 5 (Thms 5.2–5.4).
- 41 files: `EffectiveRoth.lean`, `EffectiveRidout.lean`,
  `FourTermEquation.lean`, `AbcInequalityFields.lean` (height convention).
