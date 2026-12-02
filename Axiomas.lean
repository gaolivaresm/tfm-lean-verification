-- Chequeo de axiomas: `lake env lean Axiomas.lean`. Cada teorema debe depender sólo de
-- propext, Classical.choice y Quot.sound (sin sorryAx ni axiomas propios).
import TfmVerification
open TfmVerification
#print axioms prop_4_4_linear
#print axioms prop_4_4_row_sum
#print axioms prop_4_5_nonneg
#print axioms prop_4_5_bounds
#print axioms hessian_pos_def
#print axioms hasDerivAt_negTwoLogLik
#print axioms mle_scale_iff_nis_one
#print axioms kalman_rts_eq_normal_equations
