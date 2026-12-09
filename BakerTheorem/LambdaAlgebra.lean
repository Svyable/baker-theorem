/-
# PROOFS — the vanishing-case algebra of Baker's linear form

**Status:** WRITTEN-ONLY — five lemmas written, verification pending. First
combined run (Dec 9, 2026, 12:32 UTC) TIMED OUT at 3600 s with zero Lean
output (`COMBINED_EXIT:124` — three concurrent Lean jobs starved the Mathlib
import load on a 1.5-CPU / 6 GB cell; a timeout, not an elaboration error).
CI on this PR adjudicates. Nothing here counts as proved until
a run shows exit 0, 0 sorry, standard axioms only.
on: `Λ = 0` implies `∏ αᵢ^{bᵢ} = 1`, and `∏ αᵢ^{bᵢ} = 1` implies
`Λ ∈ 2πiℤ` — so vanishing of the form is *strictly stronger* than the product
being 1 (the `2πi·k` correction is real branch bookkeeping, not a formality).
The `n = 1` vanishing case is characterised exactly (`Λ = 0 ↔ α = 1`).

Self-contained: statements use the raw sum `∑ i, (b i : ℂ) * Complex.log (σ (α i))`
rather than `BakerSpec.linearForm`, so this file elaborates standalone.
-/
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false

namespace BakerTheorem

/-- `exp Λ = σ (∏ αᵢ^{bᵢ})`: the exponential of the linear form is the
embedded product. Via `Complex.exp_sum`, `Complex.exp_int_mul`,
`Complex.exp_log`. -/
theorem linearForm_exp {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (σ : K →+* ℂ) (α : Fin n → K) (hα : ∀ i, α i ≠ 0) (b : Fin n → ℤ) :
    Complex.exp (∑ i, (b i : ℂ) * Complex.log (σ (α i)))
      = σ (∏ i, (α i) ^ (b i)) := by
  have hσi : ∀ i, σ (α i) ≠ 0 := fun i h => hα i (σ.injective (by rw [h, map_zero]))
  -- exp of a sum is a product of exps; then push σ through the product.
  -- NOTE: forward `map_prod` is essential here. `← map_prod` would rewrite the
  -- LEFT product (∏ i, exp ...) back into `exp (∑ i, ...)` and undo `exp_sum`.
  rw [Complex.exp_sum, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  -- NOTE: `map_zpow₀` (GroupWithZero), NOT `map_zpow`: the latter needs
  -- `[Group K]`, and a field is not a group under multiplication. `map_zpow`
  -- fails here with "pattern not found" (run 2, COMBINED_EXIT:1).
  rw [Complex.exp_int_mul, Complex.exp_log (hσi i), map_zpow₀]

/-- L2: if the linear form vanishes, the product is 1. -/
theorem linearForm_eq_zero_imp_prod_eq_one {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (σ : K →+* ℂ) (α : Fin n → K) (hα : ∀ i, α i ≠ 0) (b : Fin n → ℤ)
    (h : ∑ i, (b i : ℂ) * Complex.log (σ (α i)) = 0) :
    ∏ i, (α i) ^ (b i) = 1 := by
  have hexp := linearForm_exp σ α hα b
  rw [h, Complex.exp_zero] at hexp
  exact σ.injective (by rw [map_one]; exact hexp.symm)

/-- L3: if the product is 1, the linear form is an integer multiple of `2πi`.
Via `Complex.exp_eq_one_iff`. -/
theorem prod_eq_one_imp_linearForm_mem {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (σ : K →+* ℂ) (α : Fin n → K) (hα : ∀ i, α i ≠ 0) (b : Fin n → ℤ)
    (h : ∏ i, (α i) ^ (b i) = 1) :
    ∃ k : ℤ, (∑ i, (b i : ℂ) * Complex.log (σ (α i))) = k * (2 * Real.pi * Complex.I) := by
  have hexp := linearForm_exp σ α hα b
  rw [h, map_one] at hexp
  exact Complex.exp_eq_one_iff.mp hexp

/-- L4 (helper): for `z ≠ 0`, `log z = 0 ↔ z = 1` (principal branch).
Via `Complex.log_re` / `Complex.log_im` and the polar form
`Complex.norm_mul_exp_arg_mul_I`. -/
theorem log_eq_zero_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    Complex.log z = 0 ↔ z = 1 := by
  constructor
  · intro h
    have hre : Real.log ‖z‖ = 0 := by
      have h2 := congrArg Complex.re h
      simpa [Complex.log_re] using h2
    have him : Complex.arg z = 0 := by
      have h2 := congrArg Complex.im h
      simpa [Complex.log_im] using h2
    have hnorm : ‖z‖ = 1 := by
      have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      rcases Real.log_eq_zero.mp hre with h0 | h1 | hneg
      · exact absurd h0 (ne_of_gt hpos)
      · exact h1
      · rw [hneg] at hpos
        norm_num at hpos
    have hz_eq : z = ‖z‖ * Complex.exp (Complex.arg z * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I z).symm
    rw [him, hnorm] at hz_eq
    simpa using hz_eq
  · intro h
    rw [h]
    simp

/-- L5: the `n = 1` vanishing case, exactly: for `b ≠ 0`,
`b • log (σ α) = 0 ↔ α = 1`. -/
theorem linearForm_single_eq_zero_iff {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) (α : Fin 1 → K) (hα : α 0 ≠ 0) (b : Fin 1 → ℤ) (hb : b 0 ≠ 0) :
    (∑ i, (b i : ℂ) * Complex.log (σ (α i))) = 0 ↔ α 0 = 1 := by
  rw [Fin.sum_univ_one]
  constructor
  · intro h
    have hb0 : (b 0 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hb
    have hlog : Complex.log (σ (α 0)) = 0 := by
      rcases mul_eq_zero.mp h with h1 | h2
      · exact absurd h1 hb0
      · exact h2
    have hσ0 : σ (α 0) ≠ 0 := fun h0 => hα (σ.injective (by rw [h0, map_zero]))
    have hσ : σ (α 0) = 1 := (log_eq_zero_of_ne_zero hσ0).mp hlog
    exact σ.injective (by rw [hσ, map_one])
  · intro h
    rw [h]
    simp

end BakerTheorem
