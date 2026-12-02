import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace TfmVerification

section VerosimilitudNIS

/-- Log-verosimilitud negativa de las innovaciones como función de la escala c > 0
    (Apéndice A.2, Ecuación 20): -2 log L(c) = M_tot * log c + D_tot / c + cte,
    donde M_tot = ∑ m_k y D_tot = ∑ d_kᵀ S̃_k⁻¹ d_k. -/
noncomputable def negTwoLogLik (M_tot D_tot cte : ℝ) (c : ℝ) : ℝ :=
  M_tot * Real.log c + D_tot / c + cte

/-- Derivada de -2 log L(c) respecto de c > 0. -/
lemma hasDerivAt_negTwoLogLik (M_tot D_tot cte c : ℝ) (hc : c ≠ 0) :
    HasDerivAt (negTwoLogLik M_tot D_tot cte) (M_tot / c - D_tot / c ^ 2) c := by
  unfold negTwoLogLik
  have h1 : HasDerivAt (fun x => M_tot * Real.log x) (M_tot * c⁻¹) c :=
    (Real.hasDerivAt_log hc).const_mul M_tot
  have h2 : HasDerivAt (fun x => D_tot / x) (-D_tot / c ^ 2) c := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hc).const_mul D_tot
  have h3 := (h1.add h2).add_const cte
  convert h3 using 1
  ring

/-- Teorema (Apéndice A.2): En el punto estacionario c > 0 de la verosimilitud
    (-2 log L)'(c) = 0, se cumple exactamente la identidad del NIS:
    D_tot / c = M_tot  (es decir, ∑ d_kᵀ S_k⁻¹ d_k = ∑ m_k, o NIS / m̄ = 1). -/
theorem mle_scale_iff_nis_one
    (M_tot D_tot c : ℝ) (hc : 0 < c) :
    M_tot / c - D_tot / c ^ 2 = 0 ↔ D_tot / c = M_tot := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hc2_ne : c ^ 2 ≠ 0 := pow_ne_zero 2 hc_ne
  constructor
  · intro h
    have h1 : M_tot / c = D_tot / c ^ 2 := sub_eq_zero.mp h
    field_simp [hc_ne, hc2_ne] at h1 ⊢
    linarith
  · intro h
    field_simp [hc_ne, hc2_ne] at h ⊢
    linarith

end VerosimilitudNIS
end TfmVerification
