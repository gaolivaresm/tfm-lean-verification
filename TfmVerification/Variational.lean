import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open BigOperators

namespace TfmVerification

section FuncionalCosto

variable {K N M : ℕ}

/-- Norma euclidiana al cuadrado en ℝ^d. -/
def sqNorm {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (v i) ^ 2

lemma sqNorm_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ sqNorm v :=
  Finset.sum_nonneg fun i _ => sq_nonneg (v i)

lemma sqNorm_eq_zero_iff {d : ℕ} (v : Fin d → ℝ) : sqNorm v = 0 ↔ v = 0 := by
  unfold sqNorm
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i))]
  constructor
  · intro h; ext i; exact sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
  · intro h i _; rw [h]; simp

/-- Funcional de costo J(g_{1:K}) (Ecuación 13):
    desajuste con lecturas + regularización de Tikhonov H¹ temporal + prior inicial. -/
def costFunctional
    (H : Fin (K + 1) → (Fin N → ℝ) → (Fin M → ℝ))
    (y : Fin (K + 1) → (Fin M → ℝ))
    (obsMask : Fin (K + 1) → Prop) [DecidablePred obsMask]
    (α β : ℝ)
    (g : Fin (K + 1) → (Fin N → ℝ)) : ℝ :=
  (∑ k : Fin (K + 1), if obsMask k then sqNorm (y k - H k (g k)) else 0) +
  α * (∑ k : Fin K, sqNorm (g k.succ - g k.castSucc)) +
  β * sqNorm (g 0)

/-- Forma cuadrática asociada al Hessiano H de la Ecuación (19):
    ⟨z, H z⟩ = ∑ ‖H_k z_k‖² + α ∑ ‖z_{k+1} - z_k‖² + β ‖z_0‖². -/
def hessianQuadForm
    (H : Fin (K + 1) → (Fin N → ℝ) → (Fin M → ℝ))
    (obsMask : Fin (K + 1) → Prop) [DecidablePred obsMask]
    (α β : ℝ)
    (z : Fin (K + 1) → (Fin N → ℝ)) : ℝ :=
  (∑ k : Fin (K + 1), if obsMask k then sqNorm (H k (z k)) else 0) +
  α * (∑ k : Fin K, sqNorm (z k.succ - z k.castSucc)) +
  β * sqNorm (z 0)

/-- Teorema (Sección 5.1 y Apéndice A.1): Para α > 0 y β > 0, la forma cuadrática
    del Hessiano tridiagonal por bloques es estrictamente definida positiva (H ≻ 0),
    incluso si los tramos no son observables (H_k = 0). Esto garantiza unicidad del mínimo. -/
theorem hessian_pos_def
    (H : Fin (K + 1) → (Fin N → ℝ) → (Fin M → ℝ))
    (obsMask : Fin (K + 1) → Prop) [DecidablePred obsMask]
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (z : Fin (K + 1) → (Fin N → ℝ)) :
    0 ≤ hessianQuadForm H obsMask α β z ∧
    (hessianQuadForm H obsMask α β z = 0 → z = 0) := by
  unfold hessianQuadForm
  set T₁ := ∑ k : Fin (K + 1), if obsMask k then sqNorm (H k (z k)) else 0
  set T₂ := ∑ k : Fin K, sqNorm (z k.succ - z k.castSucc)
  set T₃ := sqNorm (z 0)
  have hT₁ : 0 ≤ T₁ := Finset.sum_nonneg fun k _ => by split_ifs <;> simp [sqNorm_nonneg]
  have hT₂ : 0 ≤ T₂ := Finset.sum_nonneg fun k _ => sqNorm_nonneg _
  have hT₃ : 0 ≤ T₃ := sqNorm_nonneg _
  constructor
  · linarith [mul_nonneg (le_of_lt hα) hT₂, mul_nonneg (le_of_lt hβ) hT₃]
  · intro h_zero
    have h_αT₂_nn : 0 ≤ α * T₂ := mul_nonneg (le_of_lt hα) hT₂
    have h_βT₃_nn : 0 ≤ β * T₃ := mul_nonneg (le_of_lt hβ) hT₃
    have h_βT₃_zero : β * T₃ = 0 := by linarith
    have h_αT₂_zero : α * T₂ = 0 := by linarith
    have hT₃_zero : T₃ = 0 := (mul_eq_zero.mp h_βT₃_zero).resolve_left (ne_of_gt hβ)
    have hT₂_zero : T₂ = 0 := (mul_eq_zero.mp h_αT₂_zero).resolve_left (ne_of_gt hα)
    have hz₀ : z 0 = 0 := (sqNorm_eq_zero_iff (z 0)).mp hT₃_zero
    have h_diff : ∀ k : Fin K, z k.succ = z k.castSucc := by
      intro k
      have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sqNorm_nonneg _)).mp hT₂_zero
        k (Finset.mem_univ k)
      exact sub_eq_zero.mp ((sqNorm_eq_zero_iff _).mp hk)
    ext k idx
    obtain ⟨val, hlt⟩ := k
    induction val with
    | zero => exact congrFun hz₀ idx
    | succ m ih =>
      have hm_lt : m < K := Nat.lt_of_succ_lt_succ hlt
      have heq := h_diff ⟨m, hm_lt⟩
      have h_prev : z ⟨m, Nat.lt_succ_of_lt hm_lt⟩ idx = 0 := ih (Nat.lt_succ_of_lt hm_lt)
      exact (congrFun heq idx).trans h_prev

end FuncionalCosto
end TfmVerification
