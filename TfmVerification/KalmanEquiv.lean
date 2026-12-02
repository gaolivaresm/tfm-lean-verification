import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel

open Matrix

namespace TfmVerification

section EquivalenciaKalmanRTS

variable {N M : Type*} [Fintype N] [Fintype M] [DecidableEq N] [DecidableEq M]

structure TwoStepData (N M : Type*) [Fintype N] [Fintype M] where
  P₀_inv : Matrix N N ℝ
  Q_inv  : Matrix N N ℝ
  R₁_inv : Matrix M M ℝ
  R₂_inv : Matrix M M ℝ
  H₁     : Matrix M N ℝ
  H₂     : Matrix M N ℝ
  y₁     : M → ℝ
  y₂     : M → ℝ

def NormalEquations (d : TwoStepData N M) (g₁ g₂ : N → ℝ) : Prop :=
  let D₁ := d.H₁ᵀ * d.R₁_inv * d.H₁ + d.P₀_inv + d.Q_inv
  let D₂ := d.H₂ᵀ * d.R₂_inv * d.H₂ + d.Q_inv
  let b₁ := (d.H₁ᵀ * d.R₁_inv).mulVec d.y₁
  let b₂ := (d.H₂ᵀ * d.R₂_inv).mulVec d.y₂
  D₁.mulVec g₁ - d.Q_inv.mulVec g₂ = b₁ ∧
  -(d.Q_inv.mulVec g₁) + D₂.mulVec g₂ = b₂

def KalmanRTSEquations (d : TwoStepData N M) (g₁_filt g₁_smooth g₂_smooth : N → ℝ) : Prop :=
  let J₁₁ := d.P₀_inv + d.H₁ᵀ * d.R₁_inv * d.H₁
  let S_schur := J₁₁ + d.Q_inv
  let J₂₁ := d.Q_inv - d.Q_inv * S_schur⁻¹ * d.Q_inv
  let J₂₂ := J₂₁ + d.H₂ᵀ * d.R₂_inv * d.H₂
  let b₁ := (d.H₁ᵀ * d.R₁_inv).mulVec d.y₁
  let b₂ := (d.H₂ᵀ * d.R₂_inv).mulVec d.y₂
  J₁₁.mulVec g₁_filt = b₁ ∧
  J₂₂.mulVec g₂_smooth = J₂₁.mulVec g₁_filt + b₂ ∧
  S_schur.mulVec g₁_smooth = J₁₁.mulVec g₁_filt + d.Q_inv.mulVec g₂_smooth

theorem kalman_rts_eq_normal_equations
    (d : TwoStepData N M)
    (g₁_filt g₁_smooth g₂_smooth : N → ℝ)
    (h_schur_inv : IsUnit (d.P₀_inv + d.H₁ᵀ * d.R₁_inv * d.H₁ + d.Q_inv))
    (h_k : KalmanRTSEquations d g₁_filt g₁_smooth g₂_smooth) :
    NormalEquations d g₁_smooth g₂_smooth := by
  rcases h_k with ⟨h_f1, h_f2, h_rts⟩
  dsimp only [NormalEquations, KalmanRTSEquations] at *
  set J₁₁ := d.P₀_inv + d.H₁ᵀ * d.R₁_inv * d.H₁
  set S_schur := J₁₁ + d.Q_inv
  set b₁ := (d.H₁ᵀ * d.R₁_inv).mulVec d.y₁
  set b₂ := (d.H₂ᵀ * d.R₂_inv).mulVec d.y₂
  constructor
  · have hD₁ : d.H₁ᵀ * d.R₁_inv * d.H₁ + d.P₀_inv + d.Q_inv = S_schur := by
      dsimp only [S_schur, J₁₁]; abel
    rw [hD₁, h_rts, h_f1]
    simp only [add_sub_cancel_right]
  · have hg₁_sol : g₁_smooth = S_schur⁻¹.mulVec (b₁ + d.Q_inv.mulVec g₂_smooth) := by
      calc g₁_smooth
          = (1 : Matrix N N ℝ).mulVec g₁_smooth := (one_mulVec g₁_smooth).symm
        _ = (S_schur⁻¹ * S_schur).mulVec g₁_smooth := by
            rw [Matrix.nonsing_inv_mul S_schur ((Matrix.isUnit_iff_isUnit_det _).mp h_schur_inv)]
        _ = S_schur⁻¹.mulVec (S_schur.mulVec g₁_smooth) := (mulVec_mulVec _ _ _).symm
        _ = S_schur⁻¹.mulVec (b₁ + d.Q_inv.mulVec g₂_smooth) := by rw [h_rts, h_f1]
    have h_pred_term :
        (d.Q_inv - d.Q_inv * S_schur⁻¹ * d.Q_inv).mulVec g₁_filt =
          (d.Q_inv * S_schur⁻¹).mulVec b₁ := by
      have h_id : d.Q_inv - d.Q_inv * S_schur⁻¹ * d.Q_inv =
          d.Q_inv * S_schur⁻¹ * J₁₁ := by
        have hJ : J₁₁ = S_schur - d.Q_inv := by
          dsimp only [S_schur]; abel
        rw [hJ, Matrix.mul_sub, Matrix.mul_assoc d.Q_inv S_schur⁻¹ S_schur,
            Matrix.nonsing_inv_mul S_schur ((Matrix.isUnit_iff_isUnit_det _).mp h_schur_inv), Matrix.mul_one]
      rw [h_id, ← mulVec_mulVec, h_f1]
    rw [h_pred_term] at h_f2
    have key : (d.H₂ᵀ * d.R₂_inv * d.H₂ + d.Q_inv).mulVec g₂_smooth =
        (d.Q_inv - d.Q_inv * S_schur⁻¹ * d.Q_inv + d.H₂ᵀ * d.R₂_inv * d.H₂).mulVec g₂_smooth +
          (d.Q_inv * S_schur⁻¹ * d.Q_inv).mulVec g₂_smooth := by
      rw [← add_mulVec]; congr 1; abel
    rw [key, h_f2, hg₁_sol]
    simp only [mulVec_add, mulVec_mulVec, Matrix.mul_assoc]
    abel

end EquivalenciaKalmanRTS
end TfmVerification
