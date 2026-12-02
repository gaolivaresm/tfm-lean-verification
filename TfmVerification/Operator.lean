import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

open Matrix BigOperators

namespace TfmVerification

section OperadorBordeEstacion

variable {M N Nf Nb : Type*} [Fintype M] [Fintype N] [Fintype Nf] [Fintype Nb]
  [DecidableEq Nf]

/-- Definición del operador borde-estación Φ = - E * A_ff⁻¹ * A_fb * Π (Ecuación 12). -/
noncomputable def Phi
    (E : Matrix M Nf ℝ)
    (Aff : Matrix Nf Nf ℝ)
    (Afb : Matrix Nf Nb ℝ)
    (Pi : Matrix Nb N ℝ) : Matrix M N ℝ :=
  -(E * Aff⁻¹ * Afb * Pi)

/-- Proposición 4.4 (1): Linealidad del operador respecto del estado de borde g. -/
theorem prop_4_4_linear
    (E : Matrix M Nf ℝ) (Aff : Matrix Nf Nf ℝ)
    (Afb : Matrix Nf Nb ℝ) (Pi : Matrix Nb N ℝ)
    (a b : ℝ) (g₁ g₂ : N → ℝ) :
    (Phi E Aff Afb Pi).mulVec (a • g₁ + b • g₂) =
      a • (Phi E Aff Afb Pi).mulVec g₁ + b • (Phi E Aff Afb Pi).mulVec g₂ := by
  rw [mulVec_add, mulVec_smul, mulVec_smul]

/-- Proposición 4.4 (2): Bajo invertibilidad de A_ff (Supuesto 4.3) y consistencia de
    constantes (A_ff 1 + A_fb 1 = 0), las filas de Φ suman 1 (Φ * 1_N = 1_M). -/
theorem prop_4_4_row_sum
    (E : Matrix M Nf ℝ) (Aff : Matrix Nf Nf ℝ)
    (Afb : Matrix Nf Nb ℝ) (Pi : Matrix Nb N ℝ)
    (h_inv : IsUnit Aff)
    (h_pi : Pi.mulVec (fun _ => 1) = fun _ => 1)
    (h_const : Aff.mulVec (fun _ => 1) + Afb.mulVec (fun _ => 1) = 0)
    (h_E : E.mulVec (fun _ => 1) = fun _ => 1) :
    (Phi E Aff Afb Pi).mulVec (fun _ => 1) = fun _ => 1 := by
  unfold Phi
  have h_afb : Afb.mulVec (fun _ => 1) = -Aff.mulVec (fun _ => 1) :=
    eq_neg_of_add_eq_zero_right h_const
  have hdet : IsUnit Aff.det := (Matrix.isUnit_iff_isUnit_det Aff).mp h_inv
  have hcancel : ∀ v : Nf → ℝ, Aff⁻¹.mulVec (Aff.mulVec v) = v := fun v => by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul Aff hdet, one_mulVec]
  simp only [neg_mulVec, ← mulVec_mulVec, h_pi, h_afb, mulVec_neg, hcancel, neg_neg, h_E]

/-- Lema auxiliar: Producto de matrices no negativas es no negativo. -/
lemma nonneg_mul {α β γ : Type*} [Fintype β]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) :
    ∀ i k, 0 ≤ (A * B) i k := by
  intro i k
  rw [mul_apply]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hB j k)

/-- Proposición 4.5 (parte 1): Si A_ff⁻¹ ≥ 0, A_fb ≤ 0, E ≥ 0 y Π ≥ 0,
    entonces todas las entradas de Φ son no negativas (Φ[j, i] ≥ 0). -/
theorem prop_4_5_nonneg
    (E : Matrix M Nf ℝ) (Aff : Matrix Nf Nf ℝ)
    (Afb : Matrix Nf Nb ℝ) (Pi : Matrix Nb N ℝ)
    (hE_nn : ∀ j p, 0 ≤ E j p)
    (hAff_inv_nn : ∀ p q, 0 ≤ Aff⁻¹ p q)
    (hAfb_np : ∀ p b, Afb p b ≤ 0)
    (hPi_nn : ∀ b i, 0 ≤ Pi b i) :
    ∀ j i, 0 ≤ (Phi E Aff Afb Pi) j i := by
  unfold Phi
  have h_eq : -(E * Aff⁻¹ * Afb * Pi) = E * Aff⁻¹ * (-Afb) * Pi := by
    simp [Matrix.mul_neg, Matrix.neg_mul]
  rw [h_eq]
  have h1 := nonneg_mul E Aff⁻¹ hE_nn hAff_inv_nn
  have h2 := nonneg_mul (E * Aff⁻¹) (-Afb) h1 (fun p b => neg_nonneg.mpr (hAfb_np p b))
  exact nonneg_mul (E * Aff⁻¹ * (-Afb)) Pi h2 hPi_nn

/-- Proposición 4.5 (parte 2): Principio del máximo discreto en las estaciones.
    Si Φ ≥ 0 y sus filas suman 1, toda predicción (Φ g)_j está acotada entre
    g_min y g_max. -/
theorem prop_4_5_bounds
    (Φ : Matrix M N ℝ) (g : N → ℝ) (g_min g_max : ℝ)
    (hΦ_nn : ∀ j i, 0 ≤ Φ j i)
    (hΦ_sum : ∀ j, ∑ i : N, Φ j i = 1)
    (hg_bounds : ∀ i, g_min ≤ g i ∧ g i ≤ g_max) (j : M) :
    g_min ≤ (Φ.mulVec g) j ∧ (Φ.mulVec g) j ≤ g_max := by
  show g_min ≤ ∑ i, Φ j i * g i ∧ ∑ i, Φ j i * g i ≤ g_max
  constructor
  · calc g_min = g_min * 1 := (mul_one g_min).symm
      _ = g_min * ∑ i, Φ j i := by rw [hΦ_sum j]
      _ = ∑ i, Φ j i * g_min := by rw [Finset.mul_sum]; congr 1; ext i; ring
      _ ≤ ∑ i, Φ j i * g i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg_bounds i).1 (hΦ_nn j i)
  · calc ∑ i, Φ j i * g i
      _ ≤ ∑ i, Φ j i * g_max :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg_bounds i).2 (hΦ_nn j i)
      _ = g_max * ∑ i, Φ j i := by rw [Finset.mul_sum]; congr 1; ext i; ring
      _ = g_max * 1 := by rw [hΦ_sum j]
      _ = g_max := mul_one g_max

end OperadorBordeEstacion
end TfmVerification
