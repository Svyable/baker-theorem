/-
# SPEC — Baker's theorem on linear forms in logarithms (Matveev form)

**Status:** SPEC ONLY — precise statements, no proofs. Every `sorry` below is an
honest TODO marker. This file elaborating (exit 0) establishes only that the
statements are well-formed and statable. It proves NOTHING.

**Source:** T3's L-ROTH-1 (`tracks/T3-WEAKEST-LEMMAS.md` §2.3) and the height-API
decision in `BAKER.md` §2. The height is Mathlib's
`NumberField.absLogHeight₁` (absolute logarithmic height); the logarithm is
`Complex.log` (principal branch, fixed once and for all); the field setup is a
fixed number field `K` with an embedding `σ : K →+* ℂ`; the constant is
existential and uniform (`C : ℕ → ℕ → ℝ`, quantified before all data — it may
depend only on `n` and `D = finrank ℚ K`).

**What counts as "Baker" here:** the quantitative Matveev lower bound in
qualitative-constant form. The explicit Matveev constant is NOT pinned here
(see `BAKER.md` §4 — the `(n+1)`/`D` exponents are unresolved between
secondary sources; pinning them is follow-up F1).
-/
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false

namespace BakerTheorem

/-!
### The linear form
-/

/-- The linear form in logarithms `Λ = Σ bᵢ log (σ αᵢ)`, principal branch. -/
noncomputable def linearForm {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (σ : K →+* ℂ) (α : Fin n → K) (b : Fin n → ℤ) : ℂ :=
  ∑ i, (b i : ℂ) * Complex.log (σ (α i))

/-!
### S-BAKER — Baker's theorem (Matveev, qualitative-constant form)
-/

/-- Baker's theorem, as a `Prop`: there is a uniform positive constant
`C (n, D)` such that for every number field `K` of degree `D`, every embedding,
every tuple of non-zero, non-one algebraic numbers `αᵢ` with heights `≤ Aᵢ`,
and every non-zero integer tuple `bᵢ` bounded by `B ≥ 2`, either the linear
form vanishes or `log ‖Λ‖ > -C(n,D) · ∏ Aᵢ · log B`. -/
def bakerStatement : Prop :=
  ∃ C : ℕ → ℕ → ℝ, (∀ n D, 0 < C n D) ∧
    ∀ {K : Type*} [Field K] [NumberField K] {n : ℕ} (σ : K →+* ℂ)
      (α : Fin n → K) (hα : ∀ i, α i ≠ 0) (hα1 : ∀ i, α i ≠ 1)
      (b : Fin n → ℤ) (hb : ∃ i, b i ≠ 0)
      (B : ℝ) (hB : 2 ≤ B) (hB' : ∀ i, |(b i : ℝ)| ≤ B)
      (A : Fin n → ℝ) (hA : ∀ i, 1 ≤ A i)
      (hA' : ∀ i, NumberField.absLogHeight₁ (α i) ≤ A i),
      linearForm σ α b = 0 ∨
        Real.log ‖linearForm σ α b‖ >
          -C n (Module.finrank ℚ K) * (∏ i, A i) * Real.log B

/-- Baker's theorem (Matveev form). SPEC ONLY. -/
theorem baker_matveev : bakerStatement := sorry

/-!
### S-ABS — absolute-height API interface

The properties of `NumberField.absLogHeight₁` that Baker's statement needs.
All are currently SPEC ONLY (sorry). The core missing lemma is height stability
under finite field extension (place decomposition) — a genuine theorem, the
`AdmissibleAbsValues` extension instance. See `BAKER.md` §1f, §5c.
-/

/-- Bridge: absolute height is the relative height divided by the degree.
This is the conversion the whole programme funnels through, and it is what the
41 files mean by `absoluteLogHeight`. -/
theorem absLogHeight_eq_logHeight_div {K : Type*} [Field K] [NumberField K] (x : K) :
    NumberField.absLogHeight₁ x = Height.logHeight₁ x / (Module.finrank ℚ K : ℝ) := sorry

/-- Absolute height is non-negative. (Easiest of the three: one line from
`Height.one_le_mulHeight₁` + `Real.one_le_rpow` + `Real.log_nonneg` once the
definition is unfolded.) -/
theorem absLogHeight_nonneg {K : Type*} [Field K] [CharZero K] (x : K) :
    0 ≤ NumberField.absLogHeight₁ x := sorry

/-- Absolute height is invariant under inversion. Needs field-extension
stability (`ℚ⟮x⁻¹⟯ = ℚ⟮x⟯` as fields, heights compared across them). -/
theorem absLogHeight_inv {K : Type*} [Field K] [CharZero K] (x : K) :
    NumberField.absLogHeight₁ x⁻¹ = NumberField.absLogHeight₁ x := sorry

/-- Absolute height of a power. Needs field-extension stability
(`ℚ⟮xⁿ⟯ ⊆ ℚ⟮x⟯`). -/
theorem absLogHeight_zpow {K : Type*} [Field K] [CharZero K] (x : K) (n : ℤ) :
    NumberField.absLogHeight₁ (x ^ n) = n.natAbs * NumberField.absLogHeight₁ x := sorry

/-!
### S-ROTH — the unlock, pinned as a conditional

Baker implies effective Roth (T3's L-ROTH-2 reduction: Thue equation →
S-unit equation → Baker, plus constant domination L-ROTH-3). The reduction is
textbook but long; this conditional is the interface. The Roth statement is
copied verbatim from `~/workspace/alpoge-statements/statements_only/EffectiveRoth.lean`.
-/

/-- The file's explicit threshold (copied verbatim from `EffectiveRoth.lean`). -/
noncomputable def rothExplicitThreshold (e n : ℕ) : ℕ :=
  2 ^ (2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5)

/-- Effective Roth, as stated in `EffectiveRoth.lean` (copied verbatim). -/
def rothStatement : Prop := ∀ (n : ℕ) (f : Polynomial ℤ) (hf : 2 ≤ f.natDegree)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) (α : ℝ) (hα : Polynomial.aeval α f = 0)
    (x y : ℤ) (hy : 0 < y)
    (hC : rothExplicitThreshold f.natDegree n * (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤
      Real.log y),
    (y : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) < |α - x / y|

/-- Baker implies effective Roth. SPEC ONLY — the reduction is the work. -/
theorem baker_implies_roth (hbaker : bakerStatement) : rothStatement := sorry

/-!
### S-ONE — the `n = 1` case (quantitative)

Proof skeleton (written-only): the missing lemma is the Liouville inequality
`|β| ≥ exp(−C·h(β))` for `β ≠ 0` algebraic, via the product formula plus
conjugate bounds. Mathlib's Liouville theorem
(`Liouville.exists_pos_real_of_irrational_root`) bounds `|α − p/q|` for *real*
`α` and does not give the complex `|log α|` bound — that is the gap. The
vanishing case (`Λ = 0 ↔ α = 1`) is written as `linearForm_single_eq_zero_iff`
in `BakerTheorem/LambdaAlgebra.lean` (verification pending, see `BAKER.md` §5a).
-/
theorem baker_one_log :
    ∃ C : ℕ → ℝ, (∀ D, 0 < C D) ∧
      ∀ {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ) (α : K)
        (hα : α ≠ 0) (hα1 : α ≠ 1) (b : ℤ) (hb : b ≠ 0),
        (b : ℂ) * Complex.log (σ α) = 0 ∨
          Real.log ‖(b : ℂ) * Complex.log (σ α)‖ >
            -C (Module.finrank ℚ K) * (1 + NumberField.absLogHeight₁ α) *
              Real.log (max 2 |(b : ℝ)|) := sorry

end BakerTheorem
